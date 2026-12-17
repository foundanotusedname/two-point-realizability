import Pilot.Paper2Full.PeriodScaledLaw
import Pilot.Paper2Full.PeriodPositiveScale

/-!
# Exact intensity and translation ergodicity under dilation

A scalar change of coordinates transforms every compact first-order test.
The new translations on the probability space run through the same family
as the original translations, hence have the same invariant events.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1800000
variable {d Ω : Type} [Fintype d] [MeasurableSpace Ω] {μ : Measure Ω}

theorem dilated_intensity (X : Ω → Set (d → ℝ)) {a r : ℝ} (ha : 0 < a)
    (h : ∀ g : (d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
      (∫ z, observable (fun y : Fin 1 → d → ℝ => g (y 0)) (X z) ∂μ) = r * ∫ y, g y ∂volume)
    {f : (d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ z, observable (fun y : Fin 1 → d → ℝ => f (y 0)) (dilatedSet a (X z)) ∂μ) =
      (r / a ^ Fintype.card d) * ∫ y, f y ∂volume := by
  let g (y : d → ℝ) := f (a • y)
  have hc : Continuous g := hf.comp (continuous_const.smul continuous_id)
  have hg : HasCompactSupport g := by
    have hi : Continuous (fun y : d → ℝ => a⁻¹ • y) := continuous_const.smul continuous_id
    apply (hs.image hi).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (hs.image hi).isClosed
    exact fun x hx => ⟨a • x,subset_tsupport f hx,inv_smul_smul₀ ha.ne' x⟩
  simp only [observable_dilated ha.ne']
  change (∫ z, observable (fun y : Fin 1 → d → ℝ => g (y 0)) (X z) ∂μ) = _
  rw [h _ hc hg]
  unfold g
  rw [Measure.integral_comp_smul_of_nonneg volume f a (hR := ha.le),Module.finrank_pi,
    smul_eq_mul,div_eq_mul_inv,mul_assoc]

omit [Fintype d] [MeasurableSpace Ω] in
theorem dilated_translation (X : Ω → Set (d → ℝ)) (T : (d → ℝ) → Ω → Ω)
    (ht : ∀ v z y, y ∈ X (T v z) ↔ v + y ∈ X z) {a : ℝ} (ha : a ≠ 0)
    (v : d → ℝ) (z : Ω) (y : d → ℝ) :
    y ∈ dilatedSet a (X (T (a⁻¹ • v) z)) ↔ v + y ∈ dilatedSet a (X z) := by
  have h (w : d → ℝ) (s : Set (d → ℝ)) : w ∈ dilatedSet a s ↔ a⁻¹ • w ∈ s := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [inv_smul_smul₀ ha]
    · exact fun hw => ⟨_,hw,smul_inv_smul₀ ha w⟩
  rw [h,h,ht,smul_add]

theorem dilated_action_measurable {T : (d → ℝ) → Ω → Ω} (hm : Measurable T.uncurry) (a : ℝ) :
    Measurable (Function.uncurry (fun v => T (a⁻¹ • v))) := by
  exact hm.comp ((measurable_const.smul measurable_fst).prodMk measurable_snd)

omit [Fintype d] in
theorem dilated_ergodic (T : (d → ℝ) → Ω → Ω) {a : ℝ} (ha : a ≠ 0)
    (hp : ∀ v, MeasurePreserving (T v) μ μ)
    (he : ∀ A : Set Ω, MeasurableSet A → (∀ v, T v ⁻¹' A =ᵐ[μ] A) → μ A = 0 ∨ μ Aᶜ = 0) :
    (∀ v, MeasurePreserving (T (a⁻¹ • v)) μ μ) ∧
      ∀ A : Set Ω, MeasurableSet A → (∀ v, T (a⁻¹ • v) ⁻¹' A =ᵐ[μ] A) → μ A = 0 ∨ μ Aᶜ = 0 := by
  refine ⟨fun _ => hp _,?_⟩
  intro A hA hi
  apply he A hA
  intro v
  simpa only [inv_smul_smul₀ ha] using hi (a • v)

variable {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]

theorem exact_intensity_tail [Nonempty d] (X : ∀ n, Ξ n → Set (d → ℝ)) (P : ∀ n, Measure (Ξ n))
    {r : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hr : Tendsto r atTop (𝓝 ρ))
    (h : ∀ n, ∀ g : (d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
      (∫ z, observable (fun y : Fin 1 → d → ℝ => g (y 0)) (X n z) ∂P n) =
        r n * ∫ y, g y ∂volume) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 1) ∧
      ∃ N : ℕ, ∀ n : ℕ, ∀ f : (d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        (∫ z, observable (fun y : Fin 1 → d → ℝ => f (y 0))
          (dilatedSet (a (n+N)) (X (n+N) z)) ∂P (n+N)) = ρ * ∫ y, f y ∂volume := by
  obtain ⟨a,ha,ht,hq⟩ := positive_scales hρ hr (Fintype.card_pos (α := d))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hq
  refine ⟨a,ha,ht,N,?_⟩
  intro n f hf hs
  rw [dilated_intensity (X (n+N)) (ha _) (h _) hf hs,(hN (n+N) (Nat.le_add_left _ _)).2]

#print axioms dilated_intensity
#print axioms dilated_translation
#print axioms dilated_action_measurable
#print axioms dilated_ergodic
#print axioms exact_intensity_tail

end Paper2.Period
