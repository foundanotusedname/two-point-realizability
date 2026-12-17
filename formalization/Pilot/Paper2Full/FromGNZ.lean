import Pilot.Paper2Full.TargetDivergence
import Pilot.Paper2Full.InsertionMoments

/-! Reduction of the potential-norm conclusion to the moment and test
identities of the insertion fields. No bound on the norms is assumed. -/
open MeasureTheory Set Filter Real Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped Topology
noncomputable section
namespace Paper2.Insertion
set_option maxHeartbeats 1300000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ}

theorem divergence_from_gnz (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k)
    (hc : HasCompactSupport k) (hm : (∫ x, k x) = 1)
    (hz : IsPair P Z ρ (fun x => 1+α*targetKernel k x))
    {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)] (Q : ∀ n, Measure (Ξ n))
    [∀ n, IsProbabilityMeasure (Q n)] (Y : ∀ n, Ξ n → Measure (Space d))
    {δ z : ℕ → ℝ} (v g : ℕ → Space d → ℝ) (L H : ∀ n, Space d → Ξ n → ℝ)
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 ≤ δ n)
    (hw : ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∀ F : ℝ → ℝ, Continuous F → (∃ B, ∀ x, 0 ≤ x → |F x| ≤ B) →
      Tendsto (fun n => ∫ y, F (shot (Y n) f y) ∂Q n) atTop (𝓝 (∫ y, F (shot Z f y) ∂P)))
    (hy : ∀ᶠ n in atTop, Measurable (Y n) ∧ Measurable (Function.uncurry (L n)) ∧
      0 < z n ∧ Integrable (v n) ∧ Integrable (fun x => v n x * g n x) ∧
      Integrable (fun x => v n x * targetKernel k x) ∧ (0 ≤ ∫ x, v n x * targetKernel k x) ∧
      (∀ᵐ x ∂volume, |g n x - (1+α*targetKernel k x)| ≤ δ n))
    (hins : ∀ᶠ n in atTop, ∀ᵐ x ∂volume, (∀ᵐ y ∂Q n, L n x y = z n * exp (-H n x y)) ∧
      Integrable (L n x) (Q n) ∧ Integrable (H n x) (Q n) ∧
      Integrable (fun y => L n x y * H n x y) (Q n) ∧ (∫ y, L n x y ∂Q n) = ρ ∧
      (∫ y, H n x y ∂Q n) = ρ * (∫ u, v n u) ∧
      (∫ y, L n x y * H n x y ∂Q n) = ρ^2 * (∫ u, v n u * g n u))
    (hgnz : ∀ᶠ n in atTop, ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f →
      (∀ x, 0 ≤ f x) → ∀ t : ℝ, 0 < t →
      (∫ y, shot (Y n) f y * exp (-(t*shot (Y n) f y)) ∂Q n) =
      ∫ x, f x * exp (-(t*f x)) * (∫ y, exp (-(t*shot (Y n) f y)) * L n x y ∂Q n)) :
    Tendsto (fun n => ∫ x, |v n x|) atTop atTop := by
  apply target_divergence hr ha hs hc hm hz Q Y v hd hp hw
  intro f hf hcf hn t ht
  refine ⟨(∫ x, f x) * √(ρ^3),mul_nonneg (integral_nonneg hn) (sqrt_nonneg _),?_⟩
  filter_upwards [hy,hins,hgnz] with n h hi he
  obtain ⟨hmY,hl,hzn,hv,hvg,hvw,hpos,hg⟩ := h
  have hx : Measurable (shot (Y n) f) :=
    ((Measure.measurable_lintegral hf.measurable.ennreal_ofReal).comp hmY).ennreal_toReal
  exact insertion_moment_error ht hr ha hzn hx (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    hf.measurable hn (hf.integrable_of_hasCompactSupport hcf) hl hv hvg hvw hpos hg hi
    (he f hf hcf hn t ht)

#print axioms divergence_from_gnz
end Paper2.Insertion
end
