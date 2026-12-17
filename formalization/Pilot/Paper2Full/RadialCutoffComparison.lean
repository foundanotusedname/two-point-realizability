import Pilot.Paper2Full.RadialWeightedPass
import Pilot.Paper2Full.RadialProposalLimit

/-! A weighted continuous statistic between two window counts. The inner
compact set may have a boundary of positive measure. The enclosing open
set is chosen separately and will shrink by outer regularity. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.WindowGNZ
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2700000
variable {d : ℕ}

def smoothMass (f : Space d → ℝ) (ξ : Measure (Space d)) := ∫⁻ x, ENNReal.ofReal (f x) ∂ξ

theorem cutoff_between {K U : Set (Space d)} (hk : IsCompact K) (hu : IsOpen U) (hku : K ⊆ U) :
    ∃ f : Space d → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧
      ∀ ξ : Measure (Space d), ξ K ≤ smoothMass f ξ ∧ smoothMass f ξ ≤ ξ U := by
  obtain ⟨f,h1,h0,hs,hp⟩ := exists_continuous_one_zero_of_isCompact hk hu.isClosed_compl
    (disjoint_compl_right.mono_left hku)
  refine ⟨f,f.continuous,hs,fun x => (hp x).1,?_⟩
  intro ξ
  rw [← lintegral_indicator_one hk.measurableSet,← lintegral_indicator_one hu.measurableSet]
  constructor
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · have he : f x = (1 : ℝ) := h1 hx
      simp [hx,he]
    · simp [hx]
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      simpa using ENNReal.ofReal_le_ofReal (hp x).2
    · have he : f x = (0 : ℝ) := h0 (show x ∈ Uᶜ from hx)
      simp [hx,he]

theorem weighted_mass_caps {f : Space d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) {H : Measure (Space d) → ℝ≥0∞}
    (ht : Continuous (fun ξ : LocalConfig d => (H ξ.val).toReal)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hb : ∀ ξ, H ξ ≤ C) (k : ℕ) :
    Continuous (fun ξ : LocalConfig d => (min (smoothMass f ξ.val * H ξ.val) ((k:ℝ≥0∞)+1)).toReal) := by
  let t : SignedTest d := ⟨f,hf,hc⟩
  have he : Topology.IsInducing (signedCoordinates (d:=d)) := ⟨rfl⟩
  have hg : Continuous (fun ξ : LocalConfig d => signedCoordinates ξ t) := (continuous_apply t).comp he.continuous
  let R := (k:ℝ≥0∞)+1
  have hr : R ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _,ENNReal.one_ne_top⟩
  have hm (ξ : LocalConfig d) : smoothMass f ξ.val * H ξ.val =
      ENNReal.ofReal (signedCoordinates ξ t * (H ξ.val).toReal) := by
    haveI : IsLocallyFiniteMeasure ξ.val := ξ.property
    have hx : 0 ≤ signedCoordinates ξ t := integral_nonneg hn
    rw [ENNReal.ofReal_mul hx,ENNReal.ofReal_toReal (ne_top_of_le_ne_top hC (hb _))]
    exact congrArg (fun a => a * H ξ.val) (ofReal_integral_eq_lintegral_ofReal
      (hf.integrable_of_hasCompactSupport (μ:=ξ.val) hc) (ae_of_all _ hn)).symm
  simp_rw [hm]
  apply continuous_iff_continuousAt.mpr
  intro ξ
  let g := fun η : LocalConfig d => min (ENNReal.ofReal (signedCoordinates η t * (H η.val).toReal)) R
  have hgc : Continuous g := (ENNReal.continuous_ofReal.comp (hg.mul ht)).min continuous_const
  have hn' : g ξ ≠ ∞ := ne_top_of_le_ne_top hr (min_le_right _ R)
  exact (ENNReal.continuousAt_toReal hn').comp (f:=g) (x:=ξ) hgc.continuousAt

theorem weighted_count_comparison (P : ℕ → Measure (Measure (Space d))) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure (Measure (Space d))) [IsProbabilityMeasure Q]
    (hw : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂P n) atTop (𝓝 (∫ ξ, F ξ ∂Q)))
    {H : Measure (Space d) → ℝ≥0∞} (hh : Measurable H)
    (ht : Continuous (fun ξ : LocalConfig d => (H ξ.val).toReal)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hb : ∀ ξ, H ξ ≤ C) {K U : Set (Space d)} (hk : IsCompact K) (hu : IsOpen U) (hku : K ⊆ U)
    {B : ℝ≥0∞} (htop : B ≠ ∞) (h4 : ∀ n, (∫⁻ ξ, (ξ U)^4 ∂P n) ≤ B)
    {a b : ℝ≥0∞} (ha : Tendsto (fun n => ∫⁻ ξ, ξ K * H ξ ∂P n) atTop (𝓝 a))
    (hb' : Tendsto (fun n => ∫⁻ ξ, ξ U * H ξ ∂P n) atTop (𝓝 b)) :
    (∫⁻ ξ, ξ K * H ξ ∂Q) ≤ b ∧ a ≤ ∫⁻ ξ, ξ U * H ξ ∂Q := by
  obtain ⟨f,hf,hc,hn,hs⟩ := cutoff_between hk hu hku
  let F := fun ξ => smoothMass f ξ * H ξ
  have hm : Measurable F := (Measure.measurable_lintegral hf.measurable.ennreal_ofReal).mul hh
  have hlim (k : ℕ) : Tendsto (fun n => ∫⁻ ξ, min (F ξ) ((k:ℝ≥0∞)+1) ∂P n) atTop
      (𝓝 (∫⁻ ξ, min (F ξ) ((k:ℝ≥0∞)+1) ∂Q)) :=
    bounded_lintegral_limit P Q hw (hm.min measurable_const) (weighted_mass_caps hf hc hn ht hC hb k)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _,ENNReal.one_ne_top⟩) (fun _ => min_le_right _ _)
  have hlo (ξ : Measure (Space d)) : ξ K * H ξ ≤ F ξ := mul_le_mul' (hs ξ).1 le_rfl
  have hhi (ξ : Measure (Space d)) : F ξ ≤ ξ U * H ξ := mul_le_mul' (hs ξ).2 le_rfl
  have hF (n : ℕ) : (∫⁻ ξ, (F ξ)^4 ∂P n) ≤ C^4 * B := by
    refine le_trans ?_ (mul_le_mul' (le_refl (C^4)) (h4 n))
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hC)]
    apply lintegral_mono
    intro ξ
    have hh' : F ξ ≤ C * ξ U := by rw [mul_comm]; exact mul_le_mul' (hs ξ).2 (hb ξ)
    exact (pow_le_pow_left' hh' 4).trans_eq (mul_pow _ _ _)
  exact ⟨(lintegral_mono hlo).trans (lower_cap_comparison P Q hm hb' (fun n => lintegral_mono hhi) hlim),
    (upper_cap_comparison P Q hm ha (fun n => lintegral_mono hlo)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top hC) htop) hF hlim).trans (lintegral_mono hhi)⟩

#print axioms cutoff_between
#print axioms weighted_mass_caps
#print axioms weighted_count_comparison
end Paper2.Selection
end
