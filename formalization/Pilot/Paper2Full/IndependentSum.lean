import Pilot.Paper2Full.CrossMoment
import Pilot.Paper2Full.SumMeasures
import Pilot.Paper2Full.RepulsiveRealization

/-! Independent sums are simple when both intensity measures are diffuse.
The cross terms count ordered pairs from different components. -/
open MeasureTheory Set Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.PairProcess
variable {d : ℕ} {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
variable {P : Measure Ω} {Q : Measure Ψ} {Z : Ω → Measure (Space d)} {Y : Ψ → Measure (Space d)}
variable {r s : ℝ} {g h : Space d → ℝ} {w : Space d → Space d → ℝ≥0∞}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure P] in
theorem IsPair.disjoint_ae (hz : IsPair P Z r g) (hy : IsPair Q Y s h) (hd : 0 < d) :
    ∀ᵐ p ∂P.prod Q, ∃ S : Set (Space d), S.Countable ∧ superpose Z Y p = Measure.count.restrict S := by
  letI : NeZero d := ⟨hd.ne'⟩
  let D := fun x y : Space d => if x = y then (1:ℝ≥0∞) else 0
  have hD : Measurable (Function.uncurry D) :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const measurable_const
  obtain ⟨hm,he⟩ := independent_cross hz.measurable hy.measurable hz.locallyFinite hy.locallyFinite
    hz.first hy.first hD
  have hv (x : Space d) : (∫⁻ y, D x y * (ENNReal.ofReal r*ENNReal.ofReal s)) = 0 := by
    have hn : ∀ᵐ y ∂(volume : Measure (Space d)), y ∉ ({x} : Set (Space d)) := ae_iff.mpr (by simp)
    apply (lintegral_eq_zero_iff ((hD.comp measurable_prodMk_left).mul_const _)).mpr
    filter_upwards [hn] with y hxy
    simp [D,Ne.symm (show y ≠ x from hxy)]
  simp_rw [hv,lintegral_zero] at he
  have hf : Measure.QuasiMeasurePreserving Prod.fst (P.prod Q) P := Measure.quasiMeasurePreserving_fst
  have hs : Measure.QuasiMeasurePreserving Prod.snd (P.prod Q) Q := Measure.quasiMeasurePreserving_snd
  filter_upwards [hf.ae hz.simple,hs.ae hy.simple,(lintegral_eq_zero_iff' hm).mp he] with p hp hq h0
  obtain ⟨S,hS,eS⟩ := hp
  obtain ⟨T,hT,eT⟩ := hq
  have hst : Disjoint S T := by
    apply disjoint_left.mpr
    intro x hx hy'
    have hx' : Measure.dirac x ≤ Z p.1 := eS.symm ▸ Paper3.Construction.atom_le hx
    have hy'' : Measure.dirac x ≤ Y p.2 := eT.symm ▸ Paper3.Construction.atom_le hy'
    have hl : (∫⁻ a, ∫⁻ b, D a b ∂Measure.dirac x ∂Measure.dirac x) ≤
        ∫⁻ a, ∫⁻ b, D a b ∂Y p.2 ∂Z p.1 :=
      lintegral_mono' hx' fun _ => lintegral_mono' hy'' le_rfl
    change (∫⁻ a, ∫⁻ b, D a b ∂Y p.2 ∂Z p.1) = 0 at h0
    rw [h0,lintegral_dirac,lintegral_dirac] at hl
    simp [D] at hl
  exact ⟨S ∪ T,hS.union hT,by rw [superpose,eS,eT,Measure.restrict_union hst hT.measurableSet]⟩

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem IsPair.sum_local (hz : IsPair P Z r g) (hy : IsPair Q Y s h) :
    ∀ᵐ p ∂P.prod Q, IsLocallyFiniteMeasure (superpose Z Y p) := by
  have hf : Measure.QuasiMeasurePreserving Prod.fst (P.prod Q) P := Measure.quasiMeasurePreserving_fst
  have hs : Measure.QuasiMeasurePreserving Prod.snd (P.prod Q) Q := Measure.quasiMeasurePreserving_snd
  filter_upwards [hf.ae hz.locallyFinite,hs.ae hy.locallyFinite] with p hp hq
  refine ⟨fun x => ⟨Metric.ball x 1,Metric.ball_mem_nhds _ zero_lt_one,?_⟩⟩
  rw [superpose,Measure.add_apply]
  exact ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top,measure_ball_lt_top⟩

omit [IsProbabilityMeasure P] in
theorem pull_first {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) (Q : Measure Ψ) [IsProbabilityMeasure Q] :
    AEMeasurable (fun p : Ω × Ψ => f p.1) (P.prod Q) ∧
      (∫⁻ p, f p.1 ∂P.prod Q) = ∫⁻ z, f z ∂P := by
  have hm : AEMeasurable (fun p : Ω × Ψ => f p.1) (P.prod Q) :=
    hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  exact ⟨hm,by rw [lintegral_prod _ hm]; simp⟩

theorem pull_second {f : Ψ → ℝ≥0∞} (hf : AEMeasurable f Q) (P : Measure Ω) [IsProbabilityMeasure P] :
    AEMeasurable (fun p : Ω × Ψ => f p.2) (P.prod Q) ∧
      (∫⁻ p, f p.2 ∂P.prod Q) = ∫⁻ z, f z ∂Q := by
  have hm : AEMeasurable (fun p : Ω × Ψ => f p.2) (P.prod Q) :=
    hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact ⟨hm,by rw [lintegral_prod_symm _ hm]; simp⟩

theorem IsPair.sum_first (hz : IsPair P Z r g) (hy : IsPair Q Y s h) {A : Set (Space d)}
    (ha : MeasurableSet A) : (∫⁻ p, superpose Z Y p A ∂P.prod Q) = volume A * ENNReal.ofReal (r+s) := by
  obtain ⟨hm,he⟩ := pull_first (P := P) (f := fun z => Z z A) ((Measure.measurable_coe ha).comp hz.measurable).aemeasurable Q
  obtain ⟨_,he'⟩ := pull_second (Q := Q) (f := fun z => Y z A) ((Measure.measurable_coe ha).comp hy.measurable).aemeasurable P
  simp only [superpose,Measure.add_apply]
  rw [lintegral_add_left' hm,he,he',hz.first A ha,hy.first A ha,← mul_add,
    ENNReal.ofReal_add hz.intensity_nonneg hy.intensity_nonneg]

#print axioms IsPair.disjoint_ae
#print axioms IsPair.sum_local
#print axioms pull_first
#print axioms pull_second
#print axioms IsPair.sum_first
end Paper2.PairProcess
end
