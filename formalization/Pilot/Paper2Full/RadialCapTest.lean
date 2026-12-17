import Pilot.Paper2Full.RadialCapError
import Pilot.Paper2Full.RadialVague

/-! Bounded caps of local mass are globally measurable functions of
the input measure. Restricted to locally finite measures, they are
continuous in the vague topology given by the signed test coordinates. -/
open Set MeasureTheory Filter Paper3.PoissonMarked Paper2.WindowGNZ
open scoped Classical ENNReal Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2400000
variable {d : ℕ}

def cappedMass (f : Space d → ℝ) (k : ℕ) (ξ : Measure (Space d)) : ℝ :=
  (min (∫⁻ y, ENNReal.ofReal (f y) ∂ξ) ((k:ℝ≥0∞)+1)).toReal

theorem capped_mass_measurable {f : Space d → ℝ} (hf : Continuous f) (k : ℕ) :
    Measurable (cappedMass f k) :=
  ((Measure.measurable_lintegral hf.measurable.ennreal_ofReal).min measurable_const).ennreal_toReal

theorem capped_mass_bound (f : Space d → ℝ) (k : ℕ) (ξ : Measure (Space d)) :
    |cappedMass f k ξ| ≤ (k:ℝ)+1 := by
  have ht : (k:ℝ≥0∞)+1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _,ENNReal.one_ne_top⟩
  unfold cappedMass
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_mono ht (min_le_right _ _)).trans_eq ?_
  rw [ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,ENNReal.toReal_natCast,ENNReal.toReal_one]

theorem capped_mass_continuous {f : Space d → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (hn : ∀ y, 0 ≤ f y) (k : ℕ) : Continuous (fun ξ : LocalConfig d => cappedMass f k ξ.val) := by
  let t : SignedTest d := ⟨f,hf,hs⟩
  have he : Topology.IsInducing (signedCoordinates (d:=d)) := ⟨rfl⟩
  have ho : Continuous (fun ξ : LocalConfig d => signedCoordinates ξ t) :=
    (continuous_apply t).comp he.continuous
  let R := (k:ℝ≥0∞)+1
  have ht : R ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _,ENNReal.one_ne_top⟩
  have hh : (fun ξ : LocalConfig d => cappedMass f k ξ.val) = fun ξ =>
      (min (ENNReal.ofReal (signedCoordinates ξ t)) R).toReal := by
    funext ξ
    haveI : IsLocallyFiniteMeasure ξ.val := ξ.property
    change (min (∫⁻ y, ENNReal.ofReal (f y) ∂ξ.val) R).toReal =
      (min (ENNReal.ofReal (∫ y, f y ∂ξ.val)) R).toReal
    rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_of_hasCompactSupport hs) (ae_of_all _ hn)]
  rw [hh]
  apply continuous_iff_continuousAt.mpr
  intro ξ
  let g := fun u : LocalConfig d => min (ENNReal.ofReal (signedCoordinates u t)) R
  have hg : Continuous g := (ENNReal.continuous_ofReal.comp ho).min (continuous_const (y:=R))
  have hfin : g ξ ≠ ∞ := ne_top_of_le_ne_top ht (min_le_right _ _)
  exact (ENNReal.continuousAt_toReal hfin).tendsto.comp (hg.tendsto ξ)

theorem capped_mass_identity {f : Space d → ℝ} (hf : Continuous f) (k : ℕ)
    (P : Measure (Measure (Space d))) [IsProbabilityMeasure P] :
    ENNReal.ofReal (∫ ξ, cappedMass f k ξ ∂P) =
      ∫⁻ ξ, min (∫⁻ y, ENNReal.ofReal (f y) ∂ξ) ((k:ℝ≥0∞)+1) ∂P := by
  have ht : (k:ℝ≥0∞)+1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _,ENNReal.one_ne_top⟩
  have hi : Integrable (cappedMass f k) P := (integrable_const ((k:ℝ)+1)).mono'
    (capped_mass_measurable hf k).aestronglyMeasurable
    (ae_of_all _ fun ξ => (Real.norm_eq_abs _).trans_le (capped_mass_bound f k ξ))
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun ξ => ENNReal.ofReal_toReal (ne_top_of_le_ne_top ht (min_le_right _ _))

theorem capped_mass_limit (P : ℕ → Measure (Measure (Space d))) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure (Measure (Space d))) [IsProbabilityMeasure Q]
    (hw : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂P n) atTop (𝓝 (∫ ξ, F ξ ∂Q)))
    {f : Space d → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y)
    (k : ℕ) : Tendsto (fun n => ∫⁻ ξ, min (∫⁻ y, ENNReal.ofReal (f y) ∂ξ) ((k:ℝ≥0∞)+1) ∂P n)
      atTop (𝓝 (∫⁻ ξ, min (∫⁻ y, ENNReal.ofReal (f y) ∂ξ) ((k:ℝ≥0∞)+1) ∂Q)) := by
  have h := hw _ (capped_mass_measurable hf k) (capped_mass_continuous hf hs hn k)
    ⟨_,capped_mass_bound f k⟩
  have h' := (ENNReal.continuous_ofReal.tendsto _).comp h
  simp only [Function.comp_def,capped_mass_identity hf k] at h'
  exact h'

#print axioms capped_mass_measurable
#print axioms capped_mass_bound
#print axioms capped_mass_continuous
#print axioms capped_mass_identity
#print axioms capped_mass_limit
end Paper2.Selection
end
