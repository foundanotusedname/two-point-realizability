import Pilot.Paper2Full.RandomIntegral

/-! The mixed second moment of independent locally finite random measures.
No hypothesis of simplicity or of a second moment is required. -/
open MeasureTheory Set Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.PairProcess
variable {d : ℕ} {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
variable {P : Measure Ω} {Q : Measure Ψ} {Z : Ω → Measure (Space d)} {Y : Ψ → Measure (Space d)}
variable {a b : ℝ≥0∞} {w : Space d → Space d → ℝ≥0∞}

theorem first_test (hz : Measurable Z)
    (hfirst : ∀ A, MeasurableSet A → (∫⁻ z, Z z A ∂P) = volume A * a)
    {f : Space d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, ∫⁻ x, f x ∂Z z ∂P) = (∫⁻ x, f x) * a := by
  have he : P.bind Z = a • (volume : Measure (Space d)) := by
    ext A hA
    rw [Measure.bind_apply hA hz.aemeasurable,hfirst A hA,Measure.smul_apply,smul_eq_mul,mul_comm]
  rw [← Measure.lintegral_bind hz.aemeasurable hf.aemeasurable,he,lintegral_smul_measure,smul_eq_mul,mul_comm]

theorem fixed_cross {μ : Measure (Space d)} [IsLocallyFiniteMeasure μ]
    (hy : Measurable Y) (hr : ∀ᵐ y ∂Q, IsLocallyFiniteMeasure (Y y))
    (hfirst : ∀ A, MeasurableSet A → (∫⁻ y, Y y A ∂Q) = volume A * b)
    (hw : Measurable (Function.uncurry w)) :
    (∫⁻ z, ∫⁻ x, ∫⁻ y, w x y ∂Y z ∂μ ∂Q) = (∫⁻ x, ∫⁻ y, w x y ∂volume ∂μ)*b := by
  calc
    _ = ∫⁻ z, ∫⁻ y, ∫⁻ x, w x y ∂μ ∂Y z ∂Q := by
      apply lintegral_congr_ae
      filter_upwards [hr] with z hz
      exact lintegral_lintegral_swap hw.aemeasurable
    _ = (∫⁻ y, ∫⁻ x, w x y ∂μ ∂volume)*b := first_test hy hfirst hw.lintegral_prod_left
    _ = _ := by rw [lintegral_lintegral_swap (μ:=μ) (ν:=volume) hw.aemeasurable]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure P] in
theorem independent_cross (hz : Measurable Z) (hy : Measurable Y)
    (hl : ∀ᵐ z ∂P, IsLocallyFiniteMeasure (Z z)) (hr : ∀ᵐ y ∂Q, IsLocallyFiniteMeasure (Y y))
    (hZ : ∀ A, MeasurableSet A → (∫⁻ z, Z z A ∂P) = volume A * a)
    (hY : ∀ A, MeasurableSet A → (∫⁻ y, Y y A ∂Q) = volume A * b)
    (hw : Measurable (Function.uncurry w)) :
    AEMeasurable (fun p : Ω × Ψ => ∫⁻ x, ∫⁻ y, w x y ∂Y p.2 ∂Z p.1) (P.prod Q) ∧
    (∫⁻ p, ∫⁻ x, ∫⁻ y, w x y ∂Y p.2 ∂Z p.1 ∂P.prod Q) = ∫⁻ x, ∫⁻ y, w x y * (a*b) := by
  have hf : Measure.QuasiMeasurePreserving Prod.fst (P.prod Q) P := Measure.quasiMeasurePreserving_fst
  have hs : Measure.QuasiMeasurePreserving Prod.snd (P.prod Q) Q := Measure.quasiMeasurePreserving_snd
  have h := cross_measurable (hz.comp measurable_fst) (hy.comp measurable_snd) (hf.ae hl) (hs.ae hr) hw
  simp only [Function.comp_apply] at h
  refine ⟨h,?_⟩
  rw [lintegral_prod _ h]
  calc
    _ = ∫⁻ z, (∫⁻ x, ∫⁻ y, w x y ∂volume ∂Z z)*b ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hl] with z hz'
      exact fixed_cross hy hr hY hw
    _ = _ := by
      have hi : Measurable (fun x => ∫⁻ y, w x y) := hw.lintegral_prod_right
      have hzm : Measurable (fun z => ∫⁻ x, ∫⁻ y, w x y ∂volume ∂Z z) := (Measure.measurable_lintegral hi).comp hz
      rw [lintegral_mul_const b hzm,first_test hz hZ hi,
        mul_assoc,← lintegral_mul_const _ hi]
      apply lintegral_congr
      intro x
      have hwx : Measurable (w x) := hw.comp measurable_prodMk_left
      exact (lintegral_mul_const _ hwx).symm

#print axioms first_test
#print axioms fixed_cross
#print axioms independent_cross
end Paper2.PairProcess
end
