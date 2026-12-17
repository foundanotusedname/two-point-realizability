import Pilot.Paper2Full.PeriodRotation
import Pilot.Paper2Full.PeriodTuple

/-!
# Rotation invariance of target expectations

The action on the probability space is only required separately for each
orthogonal matrix. In particular no joint measurable choice of the lifting
maps is required. Ordered tuples of distinct points are reindexed by a
bijection of the ambient space.
-/

open Set Matrix MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2400000
variable {d k Ω : Type} [Fintype d] [DecidableEq d] [Fintype k] [MeasurableSpace Ω]
  {μ : Measure Ω}

theorem observable_rotated (Q : Orientation d) (f : (k → d → ℝ) → ℝ)
    {X Y : Set (d → ℝ)} (he : ∀ y, Q.val *ᵥ y ∈ Y ↔ y ∈ X) :
    observable (rotated f Q) X = observable f Y := by
  classical
  have hi : Q.val * Q.valᵀ = 1 := mul_eq_one_comm.mp Q.property
  let e : (d → ℝ) ≃ (d → ℝ) := {
    toFun := fun y => Q.val *ᵥ y
    invFun := fun y => Q.valᵀ *ᵥ y
    left_inv := fun y => by
      change Q.valᵀ *ᵥ (Q.val *ᵥ y) = y
      rw [Matrix.mulVec_mulVec,Q.property,Matrix.one_mulVec]
    right_inv := fun y => by
      change Q.val *ᵥ (Q.valᵀ *ᵥ y) = y
      rw [Matrix.mulVec_mulVec,hi,Matrix.one_mulVec] }
  let E : (k → d → ℝ) ≃ (k → d → ℝ) := Equiv.arrowCongr (Equiv.refl k) e
  let g (y : k → d → ℝ) := if Function.Injective y ∧ (∀ i, y i ∈ Y) then f y else 0
  change observable (rotated f Q) X = ∑' y, g y
  rw [← E.tsum_eq g]
  unfold observable
  apply tsum_congr
  intro y
  have hy : Function.Injective (E y) ↔ Function.Injective y :=
    ⟨fun h _ _ h' => h (congrArg e h'), fun h => e.injective.comp h⟩
  have hem : (∀ i, E y i ∈ Y) ↔ (∀ i, y i ∈ X) := forall_congr' fun i => he (y i)
  unfold g
  simp only [hy,hem]
  rfl

theorem target_rotated {X : Ω → Set (d → ℝ)} (Q : Orientation d)
    (f : (k → d → ℝ) → ℝ) (G : ℝ → ℝ)
    (hinv : ∃ S : Ω → Ω, MeasurePreserving S μ μ ∧ ∀ x y, Q.val *ᵥ y ∈ X (S x) ↔ y ∈ X x)
    (hm : Measurable (fun x => G (observable f (X x)))) :
    (∫ x, G (observable (rotated f Q) (X x)) ∂μ) = ∫ x, G (observable f (X x)) ∂μ := by
  obtain ⟨S,hS,hy⟩ := hinv
  have hs : AEStronglyMeasurable (fun x => G (observable f (X x))) (μ.map S) :=
    hm.aestronglyMeasurable
  have he := integral_map hS.measurable.aemeasurable hs
  rw [hS.map_eq] at he
  rw [he]
  apply integral_congr_ae
  exact ae_of_all _ fun x => congrArg G (observable_rotated Q f (hy x))

theorem rotations_from_target {m : ℕ → ℕ} (V : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ)
    (hv : ∀ l, IsUnit (basis (V l)).det) (X : Ω → Set (d → ℝ))
    (hinv : ∀ Q : Orientation d, ∃ S : Ω → Ω, MeasurePreserving S μ μ ∧
      ∀ x y, Q.val *ᵥ y ∈ X (S x) ↔ y ∈ X x)
    (hM : ∀ H : (k → d → ℝ) → ℝ, Continuous H → HasCompactSupport H →
      Tendsto (fun l => average H id (V l)) atTop (𝓝 (∫ x, observable H (X x) ∂μ)))
    (G : ℝ → ℝ) (hlim : ∀ h : (k → d → ℝ) → ℝ, Continuous h → HasCompactSupport h →
      (G = id ∨ ((∀ y, 0 ≤ h y) ∧ G = fun a => Real.exp (-a))) →
        Tendsto (fun l => average h G (V l)) atTop (𝓝 (∫ x, G (observable h (X x)) ∂μ)))
    {f : (k → d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (hg : G = id ∨ ((∀ y, 0 ≤ f y) ∧ G = fun a => Real.exp (-a)))
    (hm : Measurable (fun x => G (observable f (X x)))) :
    TendstoUniformly (fun l Q => average (rotated f Q) G (V l))
      (fun _ => ∫ x, G (observable f (X x)) ∂μ) atTop := by
  apply uniform_rotations V hv hf hs G hg (fun H hc hH _ => ⟨_,hM H hc hH⟩)
  intro Q
  rw [← target_rotated (X := X) Q f G (hinv Q) hm]
  have hc : Continuous (rotated f Q) :=
    (continuous_rotated hf).comp (continuous_const.prodMk continuous_id)
  obtain ⟨K,hK,hz⟩ := rotated_support hs
  have hk : HasCompactSupport (rotated f Q) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun x hx => Classical.byContradiction fun hn => hx (hz Q x hn)) hK.isClosed
  apply hlim _ hc hk
  exact hg.imp id (fun h => ⟨fun _ => h.1 _,h.2⟩)

#print axioms observable_rotated
#print axioms target_rotated
#print axioms rotations_from_target

end Paper2.Period
