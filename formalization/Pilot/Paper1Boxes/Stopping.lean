import Pilot.Paper1Boxes.FiniteRead
import Pilot.Paper1Boxes.IndependentLayers
import Pilot.Paper1Full.RiskSummability

/-! Replace an almost surely finitely determined bit by an equal version with
measurable local stopping certificates. A finite observation certifies a bit
when almost every independent completion gives that bit. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.RiskSummability
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Stopping
set_option maxHeartbeats 1600000
variable {d : ℕ} {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
  (Y : (Grid d → A) → Bool)

def patch (r : ℕ) (p : (Grid d → A) × (Grid d → A)) (i : Grid d) :=
  if i ∈ box d r then p.1 i else p.2 i

theorem patch_law (r : ℕ) : MeasurePreserving (patch r)
    ((iid μ (Grid d)).prod (iid μ (Grid d))) (iid μ (Grid d)) := by
  have he : patch (A:=A) (d:=d) r = first ∘ refresh (box d r) ∘ Layers.join ∘ Prod.swap := by
    funext p i
    by_cases h : i ∈ box d r <;> simp [patch,first,refresh,flipAt,Layers.join,h]
  rw [he]
  exact (first_law μ d).comp ((refresh_law μ _).comp ((Layers.join_law μ μ _).comp
    ⟨measurable_swap,Measure.prod_swap⟩))

def cert (r : ℕ) (b : Bool) (x : Grid d → A) := ∀ᵐ t ∂iid μ (Grid d), Y (patch r (x,t)) = b

theorem cert_meas (hy : Measurable Y) (r : ℕ) (b : Bool) :
    MeasurableSet {x | cert μ Y r b x} := by
  let s := {p | ¬Y (patch r p) = b}
  have hs : MeasurableSet s := ((hy.comp (patch_law μ r).measurable) (measurableSet_singleton b)).compl
  have hm : Measurable (fun x => iid μ (Grid d) (Prod.mk x ⁻¹' s)) := measurable_measure_prodMk_left hs
  have he : {x | cert μ Y r b x} = (fun x => iid μ (Grid d) (Prod.mk x ⁻¹' s)) ⁻¹' {0} := by
    ext x
    exact ae_iff
  rw [he]
  exact hm (measurableSet_singleton _)

theorem cert_local (r : ℕ) (b : Bool) {x y : Grid d → A}
    (he : ∀ i ∈ box d r, x i = y i) : cert μ Y r b x ↔ cert μ Y r b y := by
  have hh (t : Grid d → A) : patch r (x,t) = patch r (y,t) := by
    funext i
    by_cases hi : i ∈ box d r
    · simp [patch,hi,he i hi]
    · simp [patch,hi]
  simp only [cert,hh]

theorem sound (hy : Measurable Y) (r : ℕ) (b : Bool) :
    ∀ᵐ x ∂iid μ (Grid d), cert μ Y r b x → Y x = b := by
  let s := {x | ¬ (cert μ Y r b x → Y x = b)}
  have hs : MeasurableSet s := by
    have he : s = {x | cert μ Y r b x} ∩ (Y ⁻¹' {b})ᶜ := by ext; simp [s]
    rw [he]
    exact (cert_meas μ Y hy r b).inter (hy (measurableSet_singleton _)).compl
  have hp := patch_law (d:=d) μ r
  rw [ae_iff]
  change iid μ (Grid d) s = 0
  rw [← hp.measure_preimage hs.nullMeasurableSet]
  have ha : ∀ᵐ p ∂(iid μ (Grid d)).prod (iid μ (Grid d)),
      cert μ Y r b (patch r p) → Y (patch r p) = b := by
    have hmm : MeasurableSet {x | cert μ Y r b x → Y x = b} := by
      simpa only [s,Set.compl_setOf,not_not] using hs.compl
    apply (Measure.ae_prod_iff_ae_ae (hp.measurable hmm)).mpr
    refine Filter.Eventually.of_forall fun x => ?_
    have he (y : Grid d → A) : cert μ Y r b (patch r (x,y)) ↔ cert μ Y r b x :=
      cert_local μ Y r b (fun i hi => by simp [patch,hi])
    by_cases h : cert μ Y r b x
    · unfold cert at h
      exact Filter.Eventually.mono h (fun y hval _ => hval)
    · exact Filter.Eventually.of_forall fun y hy' => (h ((he y).mp hy')).elim
  exact ae_iff.mp ha

def hit (r : ℕ) (b : Bool) (x : Grid d → A) :=
  cert μ Y r b x ∧ ∀ k < r, ∀ c, ¬ cert μ Y k c x

theorem hit_meas (hy : Measurable Y) (r : ℕ) (b : Bool) :
    MeasurableSet {x | hit μ Y r b x} := by
  have he : {x | hit μ Y r b x} = {x | cert μ Y r b x} ∩
      ⋂ k : ℕ, ⋂ _ : k < r, ⋂ c, {x | cert μ Y k c x}ᶜ := by ext; simp [hit]
  rw [he]
  exact (cert_meas μ Y hy r b).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter
    fun _ => MeasurableSet.iInter fun c => (cert_meas μ Y hy k c).compl)

theorem hit_local (r : ℕ) (b : Bool) {x y : Grid d → A}
    (he : ∀ i ∈ box d r, x i = y i) (hx : hit μ Y r b x) : hit μ Y r b y := by
  refine ⟨(cert_local μ Y r b he).mp hx.1,?_⟩
  intro k hk c hc
  apply hx.2 k hk c
  refine (cert_local μ Y k c ?_).mpr hc
  intro i hi
  apply he i
  rw [box_mem] at hi ⊢
  intro j
  have := hi j
  omega

theorem unique {x : Grid d → A} {r t : ℕ} {b c : Bool}
    (hx : hit μ Y r b x) (hy : hit μ Y t c x) : r = t ∧ b = c := by
  have he : r = t := le_antisymm (le_of_not_gt fun e => hx.2 t e c hy.1)
    (le_of_not_gt fun e => hy.2 r e b hx.1)
  subst t
  obtain ⟨_,hb,hc⟩ := (Filter.Eventually.and hx.1 hy.1).exists
  exact ⟨rfl,hb.symm.trans hc⟩

theorem finite (hr : Readable (iid μ (Grid d)) Y) :
    ∀ᵐ x ∂iid μ (Grid d), ∃ r b, hit μ Y r b x := by
  filter_upwards [hr.2] with x hx
  obtain ⟨S,hS⟩ := hx
  let n := S.sup (fun i => univ.sup (fun j => (i j).natAbs))
  have hh : ∃ r b, cert μ Y r b x := by
    refine ⟨n,Y x,Filter.Eventually.of_forall (fun t => (hS (patch n (x,t)) ?_).symm)⟩
    intro i hi
    have he : i ∈ box d n := by
      rw [box_mem]
      intro j
      have ha : (i j).natAbs ≤ n := le_trans
        (le_sup (f:=fun j => (i j).natAbs) (mem_univ j))
        (le_sup (f:=fun i => univ.sup (fun j => (i j).natAbs)) hi)
      omega
    simp [patch,he]
  obtain ⟨b,hb⟩ := Nat.find_spec hh
  exact ⟨Nat.find hh,b,hb,fun k hk c hc => Nat.find_min hh hk ⟨c,hc⟩⟩

def version (x : Grid d → A) : Bool := decide (∃ r, hit μ Y r true x)

theorem read_hit {x : Grid d → A} {r : ℕ} {b : Bool} (hx : hit μ Y r b x) : version μ Y x = b := by
  cases b
  · have hn : ¬∃ t, hit μ Y t true x := by
      rintro ⟨t,ht⟩
      exact Bool.false_ne_true (unique μ Y hx ht).2
    simp [version,hn]
  · have hh : ∃ t, hit μ Y t true x := ⟨r,hx⟩
    simp [version,hh]

theorem version_meas (hy : Measurable Y) : Measurable (version μ Y) := by
  have hh : MeasurableSet {x | ∃ r, hit μ Y r true x} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion fun r => hit_meas μ Y hy r true
  apply measurable_to_countable'
  rintro (_|_)
  · simpa [version,Set.preimage,Set.compl_setOf] using hh.compl
  · simpa [version,Set.preimage] using hh

theorem version_eq (hr : Readable (iid μ (Grid d)) Y) : version μ Y =ᵐ[iid μ (Grid d)] Y := by
  have hy : Measurable Y := measurable_to_countable' hr.1
  filter_upwards [finite μ Y hr, ae_all_iff.mpr (fun r => ae_all_iff.mpr (sound μ Y hy r))]
    with x hx h
  obtain ⟨r,b,hb⟩ := hx
  exact (read_hit μ Y hb).trans (h r b hb.1).symm

#print axioms patch
#print axioms cert
#print axioms hit
#print axioms version
#print axioms patch_law
#print axioms cert_meas
#print axioms cert_local
#print axioms sound
#print axioms hit_meas
#print axioms hit_local
#print axioms unique
#print axioms finite
#print axioms read_hit
#print axioms version_meas
#print axioms version_eq
end Paper1.Boxes.Stopping
end
