import Pilot.Paper2Full.RadialShiftReference
import Pilot.Paper2Full.RadialLocalField
import Pilot.Paper2Full.RadialAveraged

/-! Two deterministic estimates before averaging over origins. Missing
insertions can only decrease the counting statistic. For an interior
origin no insertion is lost. A single bound works for every box size. -/
open Set MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2600000
variable {d : ℕ}

def insertionMass (P : Measure (Box (Space d))) (z : ℝ≥0∞) (v : Space d → ℝ)
    (s : Set (Space d)) (H : Measure (Space d) → ℝ≥0∞) (t : Space d) :=
  ∫⁻ a in s, ∫⁻ x, proposal z v H a (fromOrigin t x) ∂P

def countingMass (P : Measure (Box (Space d))) (s : Set (Space d))
    (H : Measure (Space d) → ℝ≥0∞) (t : Space d) :=
  ∫⁻ x, fromOrigin t x s * H (fromOrigin t x) ∂P

theorem proposal_bound (z : ℝ≥0∞) (v : Space d → ℝ) {H : Measure (Space d) → ℝ≥0∞}
    {C : ℝ≥0∞} (hb : ∀ ξ, H ξ ≤ C) (a : Space d) (ξ : Measure (Space d)) :
    proposal z v H a ξ ≤ z * C := by
  have h : rateField v ξ a ≤ 1 := by
    simp only [rateField,field,lintegral_zero]
    exact repulsive_factor_le _
  exact mul_le_mul' (mul_le_of_le_one_right' h) (hb _)

theorem insertionMass_bound (P : Measure (Box (Space d))) [IsProbabilityMeasure P]
    (z : ℝ≥0∞) (v : Space d → ℝ) (s : Set (Space d)) {H : Measure (Space d) → ℝ≥0∞}
    {C : ℝ≥0∞} (hb : ∀ ξ, H ξ ≤ C) (t : Space d) :
    insertionMass P z v s H t ≤ z * C * volume s := by
  rw [insertionMass,← setLIntegral_const]
  apply lintegral_mono
  intro a
  refine (lintegral_mono (fun x => proposal_bound z v hb a (fromOrigin t x))).trans_eq ?_
  rw [lintegral_const,measure_univ,mul_one]

theorem countingMass_le {S : Set (Space d)} (hS : MeasurableSet S)
    [IsFiniteMeasure (volume.restrict S)] {z : ℝ≥0∞} (hz : z ≠ ∞)
    {v : Space d → ℝ} (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    (t : Space d) {s : Set (Space d)} (hs : MeasurableSet s)
    {H : Measure (Space d) → ℝ≥0∞} (hh : Measurable H) :
    let P := law (volume.restrict S) z (fun _ => 1) (repulsion v)
    countingMass P s H t ≤ insertionMass P z v s H t := by
  intro P
  exact (shifted_window_exact hS hz hv hr t hs hh).le.trans
    (lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl)

theorem interior_countingMass {S : Set (Space d)} (hS : MeasurableSet S)
    [IsFiniteMeasure (volume.restrict S)] {z : ℝ≥0∞} (hz : z ≠ ∞)
    {v : Space d → ℝ} (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    (t : Space d) {s : Set (Space d)} (hs : MeasurableSet s)
    {H : Measure (Space d) → ℝ≥0∞} (hh : Measurable H) (hin : ∀ a ∈ s, a+t ∈ S) :
    let P := law (volume.restrict S) z (fun _ => 1) (repulsion v)
    countingMass P s H t = insertionMass P z v s H t := by
  intro P
  have he : s ∩ (fun y => y+t) ⁻¹' S = s := inter_eq_left.mpr (fun a ha => hin a ha)
  simpa only [he,countingMass,insertionMass,P] using shifted_window_exact hS hz hv hr t hs hh

theorem origin_countingMass (A : Matrix (Fin d) (Fin d) ℝ) (M : ℕ)
    (P : Measure (Box (Space d))) [IsProbabilityMeasure P] {s : Set (Space d)} (hs : MeasurableSet s)
    {H : Measure (Space d) → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ ξ, ξ s * H ξ ∂observedLaw A M P) = ∫⁻ t, countingMass P s H t ∂uniformOrigin A M := by
  have hf : Measurable (fun ξ : Measure (Space d) => ξ s * H ξ) := (Measure.measurable_coe hs).mul hh
  have hg : Measurable (fun p : Space d × Box (Space d) => fromOrigin p.1 p.2 s * H (fromOrigin p.1 p.2)) :=
    hf.comp fromOrigin_measurable
  rw [observedLaw,lintegral_map hf fromOrigin_measurable]
  exact lintegral_prod _ hg.aemeasurable

theorem origin_insertionMass (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {M : ℕ} (hM : 0 < M) (P : Measure (Box (Space d))) [IsProbabilityMeasure P]
    (s : Set (Space d)) (z : ℝ≥0∞) {v : Space d → ℝ} (hv : Continuous v)
    {H : Measure (Space d) → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ a in s, ∫⁻ ξ, proposal z v H a ξ ∂observedLaw A M P) =
      ∫⁻ t, insertionMass P z v s H t ∂uniformOrigin A M := by
  haveI := uniformOrigin_probability A ha hM
  let F (p : Space d × (Space d × Box (Space d))) := proposal z v H p.1 (fromOrigin p.2.1 p.2.2)
  have hl (p : Space d × Box (Space d)) : IsLocallyFiniteMeasure (fromOrigin p.1 p.2) :=
    fill_finite (η:=0) inferInstance (fun i => p.2.2 i - p.1)
  have hf : Measurable F := proposal_family_meas fromOrigin_measurable hl z hv hh
  let G (p : (Space d × Space d) × Box (Space d)) := F (p.1.1,p.1.2,p.2)
  have hg : Measurable G := hf.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hu : Measurable (fun p : Space d × Space d => ∫⁻ x, G (p,x) ∂P) :=
    hg.lintegral_prod_right' (ν:=P)
  refine Eq.trans ?_ (lintegral_lintegral_swap (μ:=volume.restrict s) (ν:=uniformOrigin A M)
    (f:=fun a t => ∫⁻ x, G ((a,t),x) ∂P) hu.aemeasurable)
  apply lintegral_congr
  intro a
  have ha' : Measurable (proposal z v H a) := (measurable_const.mul (window_field_measurable hv a)).mul
    (hh.comp (measurable_id.add measurable_const))
  have hf' : Measurable (fun p : Space d × Box (Space d) => F (a,p)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [observedLaw,lintegral_map ha' fromOrigin_measurable]
  exact lintegral_prod _ hf'.aemeasurable

#print axioms proposal_bound
#print axioms insertionMass_bound
#print axioms countingMass_le
#print axioms interior_countingMass
#print axioms origin_countingMass
#print axioms origin_insertionMass
end Paper2.Selection
end
