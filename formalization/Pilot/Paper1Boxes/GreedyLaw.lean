import Pilot.Paper1Boxes.GreedyRounds
import Mathlib.Probability.BorelCantelli

/-! The auxiliary iid label at each site is an infinite sequence of fair bits.
The finite-dimensional distribution on time and space proves termination. -/
open MeasureTheory ProbabilityTheory Finset Filter Paper1Full.Resampling
open scoped Classical ENNReal
noncomputable section
namespace Paper1.Boxes.Greedy
set_option maxHeartbeats 1200000
variable {d : ℕ}

def fair : Measure Bool := (2:ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance fair_prob : IsProbabilityMeasure fair := by
  constructor
  simp only [fair,Measure.smul_apply,smul_eq_mul,Measure.add_apply,measure_univ]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem bit_prob (b : Bool) : fair {b} = (2:ℝ≥0∞)⁻¹ := by
  cases b <;> simp [fair]

def tapeLaw (d : ℕ) := iid (iid fair ℕ) (Grid d)

instance tape_prob (d : ℕ) : IsProbabilityMeasure (tapeLaw d) := by
  unfold tapeLaw iid
  infer_instance

def ball (x : Grid d) (R : Finset (Grid d)) := R.image (x + ·)

def events (x : Grid d) (R : Finset (Grid d)) (n : ℕ) := {w : Tape d | offer R w n x}

theorem event_meas (x : Grid d) (R : Finset (Grid d)) (n : ℕ) :
    MeasurableSet (events x R n) := offer_meas _ _ _

theorem event_law (x : Grid d) {R : Finset (Grid d)} (h0 : 0 ∈ R) (s : Finset ℕ) :
    tapeLaw d (⋂ n ∈ s, events x R n) =
      ((2:ℝ≥0∞)⁻¹ ^ (ball x R).card)^s.card := by
  let code (y : Grid d) : Bool := decide (y=x)
  let A (y : Grid d) := Set.pi (s : Set ℕ) (fun _ => {code y})
  have hA (y : Grid d) : MeasurableSet (A y) := by
    apply MeasurableSet.pi (Set.to_countable _)
    exact fun _ _ => measurableSet_singleton _
  have he : (⋂ n ∈ s, events x R n) = Set.pi (ball x R : Set (Grid d)) A := by
    ext w
    simp only [Set.mem_iInter,events,Set.mem_setOf_eq,Set.mem_pi,mem_coe,A,Set.mem_singleton_iff]
    constructor
    · intro h y hy n hn
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      by_cases he : z = 0
      · subst z
        simpa [code] using (h n hn).1
      · simpa [code,he] using (h n hn).2 z hz he
    · intro h n hn
      constructor
      · have hx : x ∈ ball x R := by simpa only [ball,add_zero] using mem_image_of_mem (x+·) h0
        simpa [code] using h x hx n hn
      · intro z hz he
        simpa [code,he] using h (x+z) (mem_image_of_mem _ hz) n hn
  have hv (y : Grid d) : iid fair ℕ (A y) = ((2:ℝ≥0∞)⁻¹)^s.card := by
    unfold A iid
    rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
    simp [bit_prob]
  rw [he,tapeLaw,iid,Measure.infinitePi_pi _ (fun y _ => hA y)]
  simp_rw [hv,prod_const,← pow_mul,Nat.mul_comm s.card]

theorem one_offer (x : Grid d) {R : Finset (Grid d)} (h0 : 0 ∈ R) (n : ℕ) :
    tapeLaw d (events x R n) = (2:ℝ≥0∞)⁻¹ ^ (ball x R).card := by
  simpa using event_law x h0 {n}

theorem independent_offers (x : Grid d) {R : Finset (Grid d)} (h0 : 0 ∈ R) :
    iIndepSet (events x R) (tapeLaw d) := by
  rw [iIndepSet_iff_meas_biInter (event_meas x R)]
  intro s
  rw [event_law x h0]
  simp_rw [one_offer x h0,prod_const]

theorem offers_ae {R : Finset (Grid d)} (h0 : 0 ∈ R) :
    ∀ᵐ w ∂tapeLaw d, ∀ x, ∃ n, offer R w n x := by
  rw [ae_all_iff]
  intro x
  have hh : (∑' n, tapeLaw d (events x R n)) = ∞ := by
    simp_rw [one_offer x h0]
    apply ENNReal.tsum_const_eq_top_of_ne_zero
    exact pow_ne_zero _ (by simp)
  have he := measure_limsup_eq_one (event_meas x R) (independent_offers x h0) hh
  have hs : limsup (events x R) atTop ⊆ ⋃ n, events x R n := by
    intro w hw
    obtain ⟨n,hn⟩ := (mem_limsup_iff_frequently_mem.mp hw).exists
    exact Set.mem_iUnion.mpr ⟨n,hn⟩
  have hu : (⋃ n, events x R n) ∈ ae (tapeLaw d) := by
    rw [mem_ae_iff_prob_eq_one (MeasurableSet.iUnion (event_meas x R))]
    exact le_antisymm prob_le_one (he.symm.trans_le (measure_mono hs))
  filter_upwards [hu] with w hw
  exact Set.mem_iUnion.mp hw

/-- Almost surely maximal centers, with a finite coding set at every site.
The comparison against a different input tape is unrestricted. -/
theorem maximal_finitary {R : Finset (Grid d)} (h0 : 0 ∈ R) (hs : ∀ z ∈ R, -z ∈ R) :
    ∀ᵐ w ∂tapeLaw d, (∀ x y, centers R w x → centers R w y → y-x ∈ R → x = y) ∧
      (∀ x, ∃ z ∈ R, centers R w (x+z)) ∧
      ∀ x, ∃ s : Finset (Grid d), ∀ w' : Tape d, (∀ y ∈ s, w y = w' y) →
        (centers R w x ↔ centers R w' x) := by
  filter_upwards [offers_ae h0] with w hw
  refine ⟨fun _ _ => separated hs w,?_,?_⟩
  · intro x
    obtain ⟨n,hn⟩ := hw x
    obtain ⟨z,hz,hx⟩ := covered h0 hn
    exact ⟨z,hz,n+1,hx⟩
  · intro x
    obtain ⟨n,hn⟩ := hw x
    exact local_centers h0 hs hn

#print axioms fair
#print axioms fair_prob
#print axioms bit_prob
#print axioms tapeLaw
#print axioms tape_prob
#print axioms ball
#print axioms events
#print axioms event_meas
#print axioms event_law
#print axioms one_offer
#print axioms independent_offers
#print axioms offers_ae
#print axioms maximal_finitary
end Paper1.Boxes.Greedy
end
