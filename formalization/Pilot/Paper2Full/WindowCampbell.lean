import Pilot.Paper2Full.WindowResample
import Pilot.Paper2Full.RandomIntegral

/-! A forward Campbell identity from the resampling equation on locally
finite measures. The statistics may be unbounded and the measures need
not be simple. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.PairProcess Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 1200000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem fill_finite {η : Measure (Space d)} (hη : IsLocallyFiniteMeasure η)
    {n : ℕ} (x : Fin n → Space d) : IsLocallyFiniteMeasure (fill η x) := by
  have hf : IsFiniteMeasure (∑ i, Measure.dirac (x i)) := by
    constructor
    rw [← one_mul ((∑ i, Measure.dirac (x i)) univ),← lintegral_const,lintegral_finset_sum_measure]
    simp
  refine ⟨fun a => ?_⟩
  obtain ⟨s,hs,ht⟩ := η.finiteAt_nhds a
  exact ⟨s,hs,by rw [fill,Measure.add_apply]; exact ENNReal.add_lt_top.mpr ⟨ht,measure_lt_top _ _⟩⟩

/-- A joint version is enough: the integrals below refer to U itself. -/
theorem campbell {P : Measure Ω} [SFinite P] {Z : Ω → Measure (Space d)}
    (hz : Measurable Z) (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω))
    {s : Set (Space d)} (hs : MeasurableSet s) {μ : Measure (Space d)} [SigmaFinite μ]
    {z : ℝ≥0∞} {U : Measure (Space d) → Space d → ℝ≥0∞} {K : Space d → Space d → ℝ≥0∞}
    (hd : Resamples P Z s μ z U K)
    (hv : ∃ V : Measure (Space d) × Space d → ℝ≥0∞, Measurable V ∧
      ∀ ξ, IsLocallyFiniteMeasure ξ → ∀ a, V (ξ,a) = U ξ a)
    (hadd : ∀ (η : Measure (Space d)) (n : ℕ) (x : Fin n → Space d) a,
      U (fill η x) a = insertion (U η) K a x)
    (hk : Measurable (Function.uncurry K)) (hsym : ∀ a b, K a b = K b a)
    {G : Space d → Measure (Space d) → ℝ≥0∞} (hg : Measurable (Function.uncurry G))
    (h0 : ∀ a ∉ s, ∀ ξ, G a ξ = 0) :
    (∫⁻ ω, ∫⁻ a, G a (Z ω) ∂Z ω ∂P) =
      ∫⁻ a, ∫⁻ ω, z * U (Z ω) a * G a (Z ω + Measure.dirac a) ∂P ∂μ := by
  obtain ⟨V,hV,eV⟩ := hv
  obtain ⟨A,hA,eA⟩ := measurable_version (measurable_id (α:=Measure (Space d)))
    (f:=fun ξ a => G a ξ) (hg.comp (measurable_snd.prodMk measurable_fst))
  let W (p : Measure (Space d) × Space d) := z * V p * G p.2 (p.1 + Measure.dirac p.2)
  have hw : Measurable W := (measurable_const.mul hV).mul
    (hg.comp (measurable_snd.prodMk (measurable_fst.add (Measure.measurable_dirac.comp measurable_snd))))
  let B (ξ : Measure (Space d)) := ∫⁻ a, W (ξ,a) ∂μ
  have hB : Measurable B := hw.lintegral_prod_right' (ν:=μ)
  have hout : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure ((Z ω).restrict sᶜ) := by
    filter_upwards [hl] with ω hω
    refine ⟨fun x => ?_⟩
    obtain ⟨b,hb,hb'⟩ := (Z ω).finiteAt_nhds x
    exact ⟨b,hb,lt_of_le_of_lt (Measure.restrict_le_self (s:=sᶜ) b) hb'⟩
  have hu : ∀ᵐ ω ∂P, Measurable (U ((Z ω).restrict sᶜ)) := by
    filter_upwards [hout] with ω hω
    rw [← funext (eV _ hω)]
    exact hV.comp (measurable_const.prodMk measurable_id)
  have he : (∫⁻ ω, A (Z ω) ∂P) = ∫⁻ ω, B (Z ω) ∂P := by
    apply resample_test hs hd hu hk hsym hg h0 hA hB
    filter_upwards [hout] with ω hω
    intro n x
    have hf := fill_finite hω x
    refine ⟨eA _ hf,?_⟩
    unfold B
    apply lintegral_congr
    intro a
    simp only [W,eV _ hf,hadd]
  refine Eq.trans (b:=∫⁻ ω, A (Z ω) ∂P) ?_ (he.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [hl] with ω hω using (eA _ hω).symm
  · unfold B
    rw [lintegral_lintegral_swap (f:=fun ω a => W (Z ω,a))
      (hw.comp ((hz.comp measurable_fst).prodMk measurable_snd)).aemeasurable]
    apply lintegral_congr
    intro a
    apply lintegral_congr_ae
    filter_upwards [hl] with ω hω
    simp only [W,eV _ hω]

#print axioms fill_finite
#print axioms campbell
end Paper2.WindowGNZ
end
