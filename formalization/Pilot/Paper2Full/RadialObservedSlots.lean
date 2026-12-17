import Pilot.Paper2Full.RadialListedLaw
import Pilot.Paper2Full.RadialCover
import Pilot.Paper2Full.RadialAveraged

/-! The listing of the physical sample uses the same random origin as its
counting measure. The preimage of each closed tail constraint contains the
corresponding event of bounded counts on all integer balls. -/
open Set MeasureTheory Metric Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped Classical ENNReal Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2300000
variable {d : ℕ}

def shiftedSample (p : Space d × Box (Space d)) : Box (Space d) :=
  ⟨p.2.1,fun i => p.2.2 i - p.1⟩

theorem shiftedSample_measurable (d : ℕ) : Measurable (shiftedSample (d:=d)) := by
  let coord := fun (n : ℕ) (x : Box (Space d)) (i : Fin n) =>
    if h : i.val < x.1 then x.2 ⟨i.val,h⟩ else 0
  have hcoord (n : ℕ) (i : Fin n) : Measurable (fun x : Box (Space d) => coord n x i) := by
    apply on_strata
    intro k
    by_cases hi : i.val < k
    · simpa only [coord, dif_pos hi] using
        (measurable_pi_apply (⟨i.val,hi⟩ : Fin k) : Measurable (fun z : Fin k → Space d => z ⟨i.val,hi⟩))
    · simp only [coord,dif_neg hi]
      exact measurable_const
  let V (n : ℕ) (p : Space d × Box (Space d)) : Box (Space d) :=
    ⟨n,fun i => coord n p.2 i - p.1⟩
  have hmk (n : ℕ) : Measurable (fun x : Fin n → Space d => (⟨n,x⟩ : Box (Space d))) := by
    rw [measurable_iff_le_map]
    exact iInf_le (fun k : ℕ => MeasurableSpace.map (fun w : Fin k → Space d =>
      (⟨k,w⟩ : Box (Space d))) inferInstance) n
  have hm (n : ℕ) : Measurable (V n) := (hmk n).comp
    (measurable_pi_lambda _ fun i => ((hcoord n i).comp measurable_snd).sub measurable_fst)
  have hV (p : Space d × Box (Space d)) : V p.2.1 p = shiftedSample p := by
    simp [V,shiftedSample,coord]
  have hk : Measurable (fun x : Box (Space d) => x.1) := on_strata (fun _ => measurable_const)
  intro B hb
  have he : shiftedSample ⁻¹' B = ⋃ n : ℕ,
      (fun p : Space d × Box (Space d) => p.2.1) ⁻¹' {n} ∩ (V n ⁻¹' B) := by
    ext p
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    constructor
    · exact fun hp => ⟨_,rfl,by rw [hV]; exact hp⟩
    · rintro ⟨n,rfl,h⟩
      rw [hV] at h
      exact h
  rw [he]
  exact MeasurableSet.iUnion fun n => ((hk.comp measurable_snd) (measurableSet_singleton n)).inter (hm n hb)

def listedObservation (A : Matrix (Fin d) (Fin d) ℝ) (M : ℕ) (P : Measure (Box (Space d))) :=
  ((uniformOrigin A M).prod P).map (fun p => slots (shiftedSample p))

theorem listed_observation_probability (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {M : ℕ} (hm : 0 < M) (P : Measure (Box (Space d))) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (listedObservation A M P) := by
  haveI := uniformOrigin_probability A ha hm
  exact isProbabilityMeasure_map ((slots_measurable d).comp (shiftedSample_measurable d)).aemeasurable

theorem listed_observation_eq (A : Matrix (Fin d) (Fin d) ℝ) (M : ℕ) (P : Measure (Box (Space d))) :
    (listedObservation A M P).map readListing = observedLaw A M P :=
  list_pushforward _ shiftedSample ((slots_measurable d).comp (shiftedSample_measurable d))

theorem listed_observation_tail (A : Matrix (Fin d) (Fin d) ℝ) (M : ℕ) (P : Measure (Box (Space d)))
    (L : ℕ → ℕ) : listedObservation A M P (safeListings d L)ᶜ ≤
      observedLaw A M P {ξ | ∀ k : ℕ, ξ (closedBall 0 ((k:ℝ)+1)) < (L k:ℝ≥0∞)}ᶜ := by
  have hB : MeasurableSet {ξ : Measure (Space d) | ∀ k : ℕ, ξ (closedBall 0 ((k:ℝ)+1)) < (L k:ℝ≥0∞)} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_lt (Measure.measurable_coe measurableSet_closedBall) measurable_const
  have hlisted : Measurable (fun p : Space d × Box (Space d) => slots (shiftedSample p)) :=
    (slots_measurable d).comp (shiftedSample_measurable d)
  rw [listedObservation,Measure.map_apply hlisted
    (safe_closed d L).measurableSet.compl,observedLaw,Measure.map_apply fromOrigin_measurable hB.compl]
  apply measure_mono
  intro p hp hh
  apply hp
  apply slots_safe
  intro k
  have hc : fromOrigin p.1 p.2 (closedBall 0 ((k:ℝ)+1)) < (L k:ℝ≥0∞) := hh k
  rw [view_count _ _ measurableSet_closedBall] at hc
  exact_mod_cast hc

#print axioms shiftedSample_measurable
#print axioms listed_observation_probability
#print axioms listed_observation_eq
#print axioms listed_observation_tail
end Paper2.Selection
end
