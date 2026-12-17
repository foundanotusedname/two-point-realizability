import Pilot.Paper2Full.RadialPairTest
import Pilot.Paper2Full.RadialObservedSlots

/-! Cylinders for a pair of finite positions in a padded listing. The
pair bound survives the measurable permutation and averaging the origin. -/
open Set MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ
open scoped Classical ENNReal Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2500000
variable {d : ℕ}

def pairEvent (i j : ℕ) (B : Set (Space d × Space d)) : Set (Listings d) :=
  {u | (u i,u j) ∈ Prod.map OnePoint.some OnePoint.some '' B}

theorem pairEvent_open (i j : ℕ) {B : Set (Space d × Space d)} (hb : IsOpen B) :
    IsOpen (pairEvent i j B) := by
  have he := OnePoint.isOpenEmbedding_coe (X:=Space d)
  exact ((he.isOpenMap.prodMap he.isOpenMap) B hb).preimage
    (show Continuous (fun u : Listings d => (u i,u j)) from
      (continuous_apply i).prodMk (continuous_apply j))

theorem pairEvent_indicator {i j : ℕ} (hij : i ≠ j) (B : Set (Space d × Space d))
    (t : Space d) (x : Box (Space d)) :
    (pairEvent i j B).indicator (fun _ => (1:ℝ≥0∞)) (slots (shiftedSample (t,x))) ≤
      ordered 2 x.1 (fun y => B.indicator (fun _ => (1:ℝ≥0∞)) (y 0-t,y 1-t)) x.2 := by
  by_cases h : slots (shiftedSample (t,x)) ∈ pairEvent i j B
  · rw [indicator_of_mem h]
    obtain ⟨⟨a,b⟩,hab,he⟩ := h
    have ha : OnePoint.some a = slots (shiftedSample (t,x)) i := congrArg Prod.fst he
    have hb : OnePoint.some b = slots (shiftedSample (t,x)) j := congrArg Prod.snd he
    simp only [slots,shiftedSample,orderedTuple] at ha hb
    split_ifs at ha with hi
    · split_ifs at hb with hj
      · let σ := radialPerm (fun k => ‖x.2 k-t‖)
        let r := σ ⟨i,hi⟩
        let s := σ ⟨j,hj⟩
        have hrs : r ≠ s := fun h => hij (congrArg Fin.val (σ.injective h))
        have ea : a = x.2 r-t := OnePoint.coe_injective ha
        have eb : b = x.2 s-t := OnePoint.coe_injective hb
        rw [ea,eb] at hab
        refine le_trans ?_ (ordered_pair_term x.2 hrs (fun p => B.indicator
          (fun _ => (1:ℝ≥0∞)) (p.1-t,p.2-t)))
        exact (indicator_of_mem hab (fun _ => (1:ℝ≥0∞))).symm.le
      · exact False.elim (OnePoint.coe_ne_infty b hb)
    · exact False.elim (OnePoint.coe_ne_infty a ha)
  · rw [indicator_of_not_mem h]
    exact zero_le _

theorem pairEvent_probability (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {M : ℕ} (hM : 0 < M) (μ : Measure (Space d)) [IsFiniteMeasure μ] (hμ : μ ≤ volume)
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    [IsProbabilityMeasure (law μ z (fun _ => 1) (repulsion v))]
    {i j : ℕ} (hij : i ≠ j) {B : Set (Space d × Space d)} (hB : IsOpen B) :
    listedObservation A M (law μ z (fun _ => 1) (repulsion v)) (pairEvent i j B) ≤
      z^2 * (volume.prod volume) B := by
  haveI := uniformOrigin_probability A ha hM
  have he := (pairEvent_open i j hB).measurableSet
  have hmap : Measurable (fun p : Space d × Box (Space d) => slots (shiftedSample p)) :=
    (slots_measurable d).comp (shiftedSample_measurable d)
  let f := (pairEvent i j B).indicator (1 : Listings d → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator he
  unfold listedObservation
  rw [← lintegral_indicator_one he]
  change (∫⁻ u, f u ∂((uniformOrigin A M).prod (law μ z (fun _ => 1) (repulsion v))).map (fun p => slots (shiftedSample p))) ≤ _
  rw [lintegral_map hf hmap,
    lintegral_prod (fun p : Space d × Box (Space d) => f (slots (shiftedSample p))) (hf.comp hmap).aemeasurable]
  calc
    _ ≤ ∫⁻ _t, z^2 * (volume.prod volume) B ∂uniformOrigin A M := by
      apply lintegral_mono
      intro t
      refine (lintegral_mono (pairEvent_indicator hij B t)).trans ?_
      have hb : Measurable (B.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hB.measurableSet
      exact (repulsive_pair_test μ hμ hz hv hr t hb).trans_eq
        (congrArg (fun r => z^2 * r) (lintegral_indicator_one hB.measurableSet))
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]

#print axioms pairEvent_open
#print axioms pairEvent_indicator
#print axioms pairEvent_probability
end Paper2.Selection
end
