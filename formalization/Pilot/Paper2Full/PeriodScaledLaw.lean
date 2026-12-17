import Pilot.Paper2Full.PeriodDilation
import Pilot.Paper2Full.PeriodControl

/-!
# Dilation on locally finite simple point processes

The integrals below are taken under the original laws. The point sets are
actually dilated, including every labelled entry of each factorial tuple.
-/

open Set Filter Topology MeasureTheory
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2000000
variable {d k : Type} [Fintype d] [Fintype k]

def dilatedSet (a : ℝ) (X : Set (d → ℝ)) := (fun y => a • y) '' X

omit [Fintype d] in
theorem dilated_finite {a : ℝ} (ha : a ≠ 0) (X : Set (d → ℝ))
    (hx : ∀ C : Set (d → ℝ), IsCompact C → (X ∩ C).Finite)
    (C : Set (d → ℝ)) (hc : IsCompact C) : (dilatedSet a X ∩ C).Finite := by
  have h := hx _ (hc.image (show Continuous (fun y : d → ℝ => a⁻¹ • y) from
    continuous_const.smul continuous_id))
  apply (h.image (fun y => a • y)).subset
  rintro _ ⟨⟨y,hy,rfl⟩,hc'⟩
  exact ⟨y,⟨hy,_,hc',inv_smul_smul₀ ha y⟩,rfl⟩

theorem observable_dilated {a : ℝ} (ha : a ≠ 0) (f : (k → d → ℝ) → ℝ) (X : Set (d → ℝ)) :
    observable f (dilatedSet a X) = observable (fun y => f (a • y)) X := by
  classical
  let e : (d → ℝ) ≃ (d → ℝ) := {
    toFun := fun y => a • y
    invFun := fun y => a⁻¹ • y
    left_inv := inv_smul_smul₀ ha
    right_inv := smul_inv_smul₀ ha }
  let E : (k → d → ℝ) ≃ (k → d → ℝ) := Equiv.arrowCongr (Equiv.refl k) e
  let g (y : k → d → ℝ) := if Function.Injective y ∧ (∀ i, y i ∈ dilatedSet a X) then f y else 0
  change (∑' y, g y) = _
  rw [← E.tsum_eq g]
  unfold observable
  apply tsum_congr
  intro y
  have hy : Function.Injective (E y) ↔ Function.Injective y :=
    ⟨fun h _ _ h' => h (congrArg e h'), fun h => e.injective.comp h⟩
  have hem : (∀ i, E y i ∈ dilatedSet a X) ↔ (∀ i, y i ∈ X) := by
    apply forall_congr'
    intro i
    change e (y i) ∈ e '' X ↔ y i ∈ X
    constructor
    · rintro ⟨z,hz,hze⟩
      exact (e.injective hze) ▸ hz
    · exact fun h => ⟨_,h,rfl⟩
  unfold g
  simp only [hy,hem]
  rfl

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]

theorem dilated_law_limit (X : ∀ n, Ω n → Set (d → ℝ)) (μ : ∀ n, Measure (Ω n))
    (hx : ∀ n z, ∀ C : Set (d → ℝ), IsCompact C → (X n z ∩ C).Finite)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1))
    {f : (k → d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (G : ℝ → ℝ) (hg : ∀ x y, |G x - G y| ≤ |x-y|)
    (hi : ∀ n, ∀ h : (k → d → ℝ) → ℝ, Continuous h → HasCompactSupport h →
      Integrable (fun z => G (observable h (X n z))) (μ n))
    (hm : ∀ H : (k → d → ℝ) → ℝ, Continuous H → HasCompactSupport H → (∀ x, 0 ≤ H x) →
      (∀ n, Integrable (fun z => observable H (X n z)) (μ n)) ∧
        ∃ c : ℝ, Tendsto (fun n => ∫ z, observable H (X n z) ∂μ n) atTop (𝓝 c))
    {b : ℝ} (hb : Tendsto (fun n => ∫ z, G (observable f (X n z)) ∂μ n) atTop (𝓝 b)) :
    Tendsto (fun n => ∫ z, G (observable f (dilatedSet (a n) (X n z))) ∂μ n) atTop (𝓝 b) := by
  let L := fun n (h : (k → d → ℝ) → ℝ) => ∫ z, G (observable h (X n z)) ∂μ n
  let M := fun n (h : (k → d → ℝ) → ℝ) => ∫ z, observable h (X n z) ∂μ n
  have ht : Tendsto (fun n => L n (fun x => f (a n • x))) atTop (𝓝 b) := by
    apply limit_of_dilated_tests ha hf hs L M hb (fun H hc sc hp => (hm H hc sc hp).2)
    intro n H hc sc hp hsc δ _ he
    apply integrated_difference (μ := μ n) (fun F z => observable F (X n z))
      (f := fun x => f (a n • x)) (g := f) (H := H) G hg
      (hi n _ (hf.comp (continuous_const.smul continuous_id)) hsc) (hi n f hf hs)
      ((hm H hc sc hp).1 n)
    exact ae_of_all _ fun z => observable_difference (hx n z) hsc hs sc he
  apply ht.congr'
  filter_upwards [ha.eventually (lt_mem_nhds zero_lt_one)] with n hn
  have hn' : 0 < a n := hn
  simp only [L,observable_dilated hn'.ne']

#print axioms dilatedSet
#print axioms dilated_finite
#print axioms observable_dilated
#print axioms dilated_law_limit

end Paper2.Period
