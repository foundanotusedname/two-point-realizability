import Pilot.Paper2Full.CanonicalLowCost
import Pilot.Paper2Full.CanonicalMassBound
import Pilot.Paper2Full.CanonicalDelete

/-! At least half of the window contributes the full lower bound on the
insertion weight whenever the mean clipped cost is at most one half. -/
open MeasureTheory Set Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1700000

theorem half_mass {E : Type} [MeasurableSpace E] {μ : Measure E}
    {f w : E → ℝ≥0∞} {c : ℝ≥0∞} (ht : μ univ ≠ ∞) (hc : c ≠ ∞)
    (hf : Measurable f) (hsmall : (∫⁻ x, f x ∂μ) ≤ μ univ / 2)
    (hw : ∀ x, f x < 1 → c ≤ w x) : c * (μ univ / 2) ≤ ∫⁻ x, w x ∂μ := by
  have hle : c * μ univ ≤ (∫⁻ x, w x ∂μ) + c * (μ univ / 2) := by
    calc
      _ = ∫⁻ _x, c ∂μ := (lintegral_const c).symm
      _ ≤ ∫⁻ x, w x + c * f x ∂μ := by
        apply lintegral_mono
        intro x
        rcases lt_or_ge (f x) 1 with hx|hx
        · exact (hw x hx).trans (le_add_of_nonneg_right (zero_le _))
        · exact (show c ≤ c * f x by simpa only [mul_one] using mul_le_mul_left' hx c).trans (le_add_of_nonneg_left (zero_le _))
      _ = (∫⁻ x, w x ∂μ) + c * ∫⁻ x, f x ∂μ := by
        rw [lintegral_add_right _ (measurable_const.mul hf),lintegral_const_mul _ hf]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_left' hsmall c)
  have ht' : c * (μ univ / 2) ≠ ∞ := ENNReal.mul_ne_top hc
    (by rw [div_eq_mul_inv]; exact ENNReal.mul_ne_top ht (ENNReal.inv_ne_top.mpr (by norm_num)))
  apply (ENNReal.add_le_add_iff_right ht').mp
  rw [← mul_add,ENNReal.add_halves]
  exact hle

variable {d : ℕ} {p q : Space d → ℝ≥0∞} {M : ℝ} {s : Set (Space d)}
  {μ ν : Measure (Space d)} {S : Set (Space d)}

def clipSum (p : Space d → ℝ≥0∞) (M : ℝ) (μ : Measure (Space d)) (x : Space d) : ℝ≥0∞ :=
  ∫⁻ y, min (p (x-y) / ENNReal.ofReal M) 1 ∂μ

theorem clipSum_meas [IsLocallyFiniteMeasure μ] (hp : Measurable p) :
    Measurable (clipSum p M μ) := by
  have hh : Measurable (fun z : Space d × Space d =>
      min (p (z.1-z.2) / ENNReal.ofReal M) 1) :=
    ((hp.comp (measurable_fst.sub measurable_snd)).div_const _).min measurable_const
  exact hh.lintegral_prod_right' (ν:=μ)

theorem low_mean_insertion [IsLocallyFiniteMeasure μ]
    (hs : S.Countable) (he : μ = Measure.count.restrict S) (hle : ν ≤ μ)
    (hp : Measurable p) (hM : 0 < M) (h0 : 0 < volume s) (ht : volume s ≠ ∞)
    {V : Space d × Measure (Space d) → ℝ}
    (ev : ∀ a ξ, IsLocallyFiniteMeasure ξ → V (a,ξ) =
      deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ)
    (hl : (∫⁻ x in s, clipSum p M μ x) ≤ volume s / 2) :
    ENNReal.ofReal (Real.exp (-M)) / 2 ≤ meanInsertion V s ν := by
  let c := ENNReal.ofReal (Real.exp (-M))
  have hn : IsLocallyFiniteMeasure ν := Measure.isLocallyFiniteMeasure_of_le hle
  have hb (x : Space d) (hx : clipSum p M μ x < 1) : c ≤ ENNReal.ofReal (Real.exp (-V (x,ν))) := by
    have hu := low_cost_of_clip hs he hle (p:=fun y => p (x-y))
      (hp.comp (measurable_const.sub measurable_id)) (ENNReal.ofReal_pos.mpr hM).ne'
      ENNReal.ofReal_ne_top hx
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
    rw [ENNReal.toReal_ofReal hM.le] at hr
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp,neg_le_neg_iff,ev x ν hn,deleteEnergy]
    exact (sub_le_self _ ENNReal.toReal_nonneg).trans hr
  have hg := half_mass (μ:=volume.restrict s) (w:=fun x => ENNReal.ofReal (Real.exp (-V (x,ν))))
    (by simpa using ht) ENNReal.ofReal_ne_top (clipSum_meas (μ:=μ) (M:=M) hp) (by simpa using hl) hb
  rw [Measure.restrict_apply_univ] at hg
  unfold meanInsertion
  refine le_trans (le_of_eq ?_) (mul_le_mul_left' hg (volume s)⁻¹)
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_left_comm (volume s)⁻¹ c,← mul_assoc (volume s)⁻¹,
    ENNReal.inv_mul_cancel h0.ne' ht,one_mul]

#print axioms half_mass
#print axioms clipSum_meas
#print axioms low_mean_insertion
end Paper2.Canonical
end
