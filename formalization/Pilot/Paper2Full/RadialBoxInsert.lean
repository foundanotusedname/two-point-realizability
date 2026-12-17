import Pilot.Paper2Full.RadialForbidden
import Pilot.Paper2Full.WindowCampbell

/-! Insertion in any measurable subwindow of the actual finite Gibbs
sample. The local count multiplies an arbitrary measurable function of
the full configuration, so exterior events are retained. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2400000
variable {E : Type} [MeasurableSpace E] {d : ℕ}

theorem finite_window_insert (μ : Measure E) [IsFiniteMeasure μ] {z : ℝ≥0∞} (hz : z ≠ ∞)
    {K : E → E → ℝ≥0∞} (hk : Measurable (Function.uncurry K))
    (hsym : ∀ a b, K a b = K b a) (hK : ∀ a b, K a b ≤ 1)
    {s : Set E} (hs : MeasurableSet s) {H : Measure E → ℝ≥0∞} (hh : Measurable H) :
    let P := law μ z (fun _ => 1) K
    (∫⁻ x, fill 0 x.2 s * H (fill 0 x.2) ∂P) =
      ∫⁻ a in s, ∫⁻ x, z * insertion (fun _ => 1) K a x.2 *
        H (fill 0 x.2 + Measure.dirac a) ∂P ∂μ := by
  intro P
  let G (a : E) (ξ : Measure E) := s.indicator (fun _ => H ξ) a
  have hg : Measurable (Function.uncurry G) :=
    (hh.comp measurable_snd).indicator (measurable_fst hs)
  have hz0 : ∀ᵐ a ∂(0 : Measure E), ∀ ξ, G a ξ = 0 := by simp
  have he (x : Box E) : fill 0 x.2 s * H (fill 0 x.2) = deleted (marked 0 G) x.1 x.2 := by
    rw [← full_sum 0 hg hz0 x.2]
    unfold G
    rw [lintegral_indicator hs,setLIntegral_const,mul_comm]
  have hp := partition_ne_top μ hz (u:=fun _ => 1) (fun _ => le_rfl) hK
  refine Eq.trans (lintegral_congr he) ((law_gnz μ hp measurable_const hk hsym (marked_meas 0 hg)).trans ?_)
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ s
  · rw [indicator_of_mem ha]
    apply lintegral_congr
    intro x
    simp only [marked,G,indicator_of_mem ha]
  · rw [indicator_of_not_mem ha]
    simp only [marked,G,indicator_of_not_mem ha,mul_zero,lintegral_zero]

theorem repulsive_window_insert (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) {s : Set (Space d)} (hs : MeasurableSet s)
    {H : Measure (Space d) → ℝ≥0∞} (hh : Measurable H) :
    let P := law μ z (fun _ => 1) (repulsion v)
    let U := field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0)
    (∫⁻ x, fill 0 x.2 s * H (fill 0 x.2) ∂P) =
      ∫⁻ a in s, ∫⁻ x, z * U (fill 0 x.2) a * H (fill 0 x.2 + Measure.dirac a) ∂P ∂μ := by
  intro P U
  obtain ⟨hk,hsym,hK⟩ := repulsion_data hv hr
  refine (finite_window_insert μ hz hk hsym hK hs hh).trans ?_
  let p := fun x y : Space d => ENNReal.ofReal (v (x-y))
  let q := fun _ _ : Space d => (0:ℝ≥0∞)
  have hp : Measurable (Function.uncurry p) := (hv.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hq : Measurable (Function.uncurry q) := measurable_const
  have hzero : field p q 0 = fun _ => 1 := by
    funext a
    simp [field,factor]
  apply lintegral_congr
  intro a
  apply lintegral_congr
  intro x
  have h : U (fill 0 x.2) a = insertion (fun _ => 1) (repulsion v) a x.2 := by
    change field p q (fill 0 x.2) a = _
    rw [field_split hp hq 0 x.1 x.2 a,hzero]
    rfl
  rw [h]

#print axioms finite_window_insert
#print axioms repulsive_window_insert
end Paper2.Selection
end
