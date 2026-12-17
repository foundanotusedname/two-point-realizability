import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Paper 2, saturation. The mean is common to all windows. A pointwise
upper density bound thus yields an intensity bound, and equality forces
convergence along a single deterministic sequence of radii. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 900000
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : ℕ → Ω → ℝ} {a C ρ : ℝ}

theorem excess_zero (hY : ∀ n, Integrable (Y n) P)
    (hb : ∀ᵐ ω ∂P, ∀ n, Y n ω ≤ C)
    (hu : ∀ᵐ ω ∂P, limsup (fun n => Y n ω) atTop ≤ a) :
    Tendsto (fun n => ∫ ω, max (Y n ω - a) 0 ∂P) atTop (𝓝 0) := by
  let E := fun n ω => max (Y n ω - a) 0
  have hi (n : ℕ) : Integrable (E n) P :=
    ((hY n).sub (integrable_const a)).sup (integrable_const 0)
  have he : ∀ᵐ ω ∂P, Tendsto (fun n => E n ω) atTop (𝓝 0) := by
    filter_upwards [hb,hu] with ω hω hlim
    have hbound : IsBoundedUnder (· ≤ ·) atTop (fun n => Y n ω) :=
      ⟨C,show ∀ᶠ n in atTop, Y n ω ≤ C from Eventually.of_forall hω⟩
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim
      (lt_add_of_pos_right a hε)) hbound] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_max_right _ _ : 0 ≤ E n ω)]
    exact max_lt (by linarith) hε
  have hd := tendsto_integral_of_dominated_convergence (μ := P) (F := E)
    (f := fun _ => 0) (fun _ => max (C - a) 0) (fun n => (hi n).aestronglyMeasurable)
    (integrable_const _) (fun n => by
      filter_upwards [hb] with ω hω
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _ : 0 ≤ E n ω)]
      exact max_le_max (sub_le_sub_right (hω n) a) le_rfl) he
  simpa only [integral_zero,E] using hd

theorem mean_le_and_eq_subsequence (hY : ∀ n, Integrable (Y n) P)
    (hm : ∀ n, (∫ ω, Y n ω ∂P) = ρ)
    (hb : ∀ᵐ ω ∂P, ∀ n, Y n ω ≤ C)
    (hu : ∀ᵐ ω ∂P, limsup (fun n => Y n ω) atTop ≤ a) :
    ρ ≤ a ∧ (ρ = a →
      Tendsto (fun n => ∫ ω, |Y n ω - a| ∂P) atTop (𝓝 0) ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂P, Tendsto (fun i => Y (k i) ω) atTop (𝓝 a)) := by
  have ht := excess_zero hY hb hu
  have hi (n : ℕ) : Integrable (fun ω => Y n ω - a) P := (hY n).sub (integrable_const a)
  have hp (n : ℕ) : Integrable (fun ω => max (Y n ω - a) 0) P :=
    (hi n).sup (integrable_const 0)
  have he (n : ℕ) : (∫ ω, Y n ω - a ∂P) = ρ - a := by
    rw [integral_sub (hY n) (integrable_const a),hm,integral_const]
    simp
  constructor
  · apply sub_nonpos.mp
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    rw [← he n]
    exact integral_mono (hi n) (hp n) (fun _ => le_max_left _ _)
  intro hρ
  have hl : Tendsto (fun n => ∫ ω, |Y n ω - a| ∂P) atTop (𝓝 0) := by
    have h : Tendsto (fun n => 2 * ∫ ω, max (Y n ω - a) 0 ∂P) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul 2
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have eq : (fun ω => |Y n ω - a|) =
        (fun ω => 2 * max (Y n ω - a) 0 - (Y n ω - a)) := by
      funext ω
      rcases le_total (Y n ω - a) 0 with h | h
      · rw [abs_of_nonpos h,max_eq_right h]; ring
      · rw [abs_of_nonneg h,max_eq_left h]; ring
    change _ = ∫ ω, |Y n ω - a| ∂P
    rw [eq,integral_sub ((hp n).const_mul _) (hi n),integral_const_mul,he,hρ,sub_self,sub_zero]
  refine ⟨hl,?_⟩
  have hm' : TendstoInMeasure P Y atTop (fun _ => a) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (fun n => (hY n).aestronglyMeasurable) aestronglyMeasurable_const ?_
    have h := ENNReal.tendsto_ofReal hl
    rw [ENNReal.ofReal_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change _ = eLpNorm (fun ω => Y n ω - a) 1 P
    rw [eLpNorm_one_eq_lintegral_enorm]
    change _ = ∫⁻ ω, ‖Y n ω - a‖ₑ ∂P
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    simp only [Real.norm_eq_abs,Function.comp_apply]
  exact hm'.exists_seq_tendsto_ae

#print axioms excess_zero
#print axioms mean_le_and_eq_subsequence
end Paper2.Saturation
end
