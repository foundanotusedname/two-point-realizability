import Pilot.Paper1Tail.PlanarMeasurable

/-! Extension of the nonnegative area formula to signed, absolutely
integrable table tests. Both signs and the absolute series are controlled. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {X Ω I : Type} [MeasurableSpace X] [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure X}
set_option maxHeartbeats 1700000

def transfer (w : I → Ω → ℝ≥0∞) (x : I → Ω → X) (g : X → ℝ≥0∞) (z : Ω) :=
  ∑' i, w i z * g (x i z)

variable {w : I → Ω → ℝ≥0∞} {x : I → Ω → X} {g : X → ℝ}
  (hw : ∀ f : X → ℝ≥0∞, Measurable f → Measurable (transfer w x f) ∧
     (∫⁻ z, transfer w x f z ∂μ) = ∫⁻ y, f y ∂ν)
include hw

theorem transfer_pos (hg : Measurable g) (hi : Integrable g ν) :
    let f := fun y => ENNReal.ofReal (g y)
    (∀ᵐ z ∂μ, transfer w x f z < ⊤) ∧
    Integrable (fun z => (transfer w x f z).toReal) μ ∧
    (∫ z, (transfer w x f z).toReal ∂μ) = (∫⁻ y, f y ∂ν).toReal := by
  intro f
  obtain ⟨hm,he⟩ := hw f hg.ennreal_ofReal
  have hfin : (∫⁻ z, transfer w x f z ∂μ) ≠ ⊤ := by
    rw [he]
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g:=fun y => ENNReal.ofReal ‖g y‖) ?_) ?_)
    · intro y
      exact ENNReal.ofReal_le_ofReal (le_abs_self _ |>.trans_eq (Real.norm_eq_abs _).symm)
    · exact ((lintegral_ofReal_ne_top_iff_integrable hi.norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => norm_nonneg (g y))).mpr hi.norm).lt_top
  have ha := ae_lt_top hm hfin
  exact ⟨ha,integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin,
    (integral_toReal hm.aemeasurable ha).trans (congrArg ENNReal.toReal he)⟩

omit hw in
theorem signed_sum {a : I → ℝ≥0∞} {b : I → ℝ}
    (hp : (∑' i, a i * ENNReal.ofReal (b i)) ≠ ⊤)
    (hn : (∑' i, a i * ENNReal.ofReal (-b i)) ≠ ⊤) :
    Summable (fun i => (a i).toReal * b i) ∧
    (∑' i, (a i).toReal * b i) = (∑' i, a i * ENNReal.ofReal (b i)).toReal -
      (∑' i, a i * ENNReal.ofReal (-b i)).toReal := by
  have he (i) : (a i).toReal * b i = (a i * ENNReal.ofReal (b i)).toReal -
      (a i * ENNReal.ofReal (-b i)).toReal := by
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul]
    rcases le_total 0 (b i) with h|h
    · rw [ENNReal.toReal_ofReal h,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
      simp
    · rw [ENNReal.toReal_ofReal (neg_nonneg.mpr h),ENNReal.ofReal_of_nonpos h]
      simp
  simp_rw [he]
  exact ⟨(ENNReal.summable_toReal hp).sub (ENNReal.summable_toReal hn),by
    rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hp),
      ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hn),
      (ENNReal.summable_toReal hp).tsum_sub (ENNReal.summable_toReal hn)]⟩

theorem signed_transfer (hg : Measurable g) (hi : Integrable g ν) :
    (∀ᵐ z ∂μ, Summable (fun i => (w i z).toReal * g (x i z))) ∧
    Integrable (fun z => ∑' i, (w i z).toReal * g (x i z)) μ ∧
    (∫ z, ∑' i, (w i z).toReal * g (x i z) ∂μ) = ∫ y, g y ∂ν := by
  obtain ⟨hp,hi₁,he₁⟩ := transfer_pos hw hg hi
  obtain ⟨hn,hi₂,he₂⟩ := transfer_pos hw hg.neg hi.neg
  have h := (hp.and hn).mono fun z hz => signed_sum (a:=fun i => w i z)
    (b:=fun i => g (x i z)) hz.1.ne hz.2.ne
  have he : (fun z => ∑' i, (w i z).toReal * g (x i z)) =ᵐ[μ]
      fun z => (transfer w x (fun y => ENNReal.ofReal (g y)) z).toReal -
        (transfer w x (fun y => ENNReal.ofReal (-g y)) z).toReal := h.mono fun _ h' => h'.2
  refine ⟨h.mono fun _ h' => h'.1,(hi₁.sub hi₂).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub hi₁ hi₂,he₁,he₂,integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]

#print axioms transfer
#print axioms transfer_pos
#print axioms signed_sum
#print axioms signed_transfer
end Paper1Tail.Planar.Bridge
end
