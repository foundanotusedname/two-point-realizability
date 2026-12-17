import Mathlib.LinearAlgebra.Dual.Lemmas
import Pilot.Paper1Boxes.Displacements

open Finset
noncomputable section
namespace Paper1.Boxes
variable {J : Type*} [Fintype J]

theorem linear_coordinates (f : (J → ℝ) →ₗ[ℝ] ℝ) :
    ∃ c : J → ℝ, ∀ x : J → ℝ, f x = ∑ j, c j * x j := by
  classical
  let e := fun i j : J => if i = j then (1:ℝ) else 0
  refine ⟨fun j => f (e j),fun x => ?_⟩
  have hx : ∑ j, x j • e j = x := by
    ext i
    simp [sum_apply,e,mul_ite]
  calc
    _ = f (∑ j, x j • e j) := congrArg f hx.symm
    _ = _ := by simp [map_sum,mul_comm]

theorem affine_hull_criterion {B : Set (J → ℝ)} (hne : B.Nonempty) {v : ℝ}
    (he : ∀ x ∈ B, 2 * ∑ j, x j = -v)
    (hc : ∀ c : J → ℝ, (∀ x ∈ B, ∀ y ∈ B, ∑ j, c j * x j = ∑ j, c j * y j) →
      ∃ t, ∀ j, c j = t) (x : J → ℝ) :
    x ∈ affineSpan ℝ B ↔ 2 * ∑ j, x j = -v := by
  let T : AffineSubspace ℝ (J → ℝ) := {
    carrier := {w | 2 * ∑ j, w j = -v}
    smul_vsub_vadd_mem := by
      intro t a b c ha hb hc'
      change 2 * ∑ j, a j = -v at ha
      change 2 * ∑ j, b j = -v at hb
      change 2 * ∑ j, c j = -v at hc'
      change 2 * ∑ j, (t • (a - b) + c) j = -v
      simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,sum_add_distrib,← mul_sum,sum_sub_distrib]
      rw [show (∑ j, a j) = ∑ j, b j by linarith,sub_self,mul_zero,zero_add,hc'] }
  constructor
  · have hle : affineSpan ℝ B ≤ T := affineSpan_le.mpr (fun _ hx => he _ hx)
    exact fun hx => hle hx
  intro hx
  obtain ⟨b,hb⟩ := hne
  let D := (affineSpan ℝ B).direction
  have hm : x-b ∈ D := by
    by_contra hnot
    obtain ⟨f,hf,hfD⟩ := D.exists_dual_map_eq_bot_of_nmem hnot inferInstance
    obtain ⟨c,cf⟩ := linear_coordinates f
    have hconst : ∀ y ∈ B, ∀ z ∈ B, ∑ j, c j * y j = ∑ j, c j * z j := by
      intro y hy z hz
      rw [← cf,← cf,← sub_eq_zero,← map_sub]
      have hd : y-z ∈ D := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hy) (subset_affineSpan ℝ _ hz)
      have hm : f (y-z) ∈ D.map f := ⟨_,hd,rfl⟩
      rw [hfD] at hm
      exact hm
    obtain ⟨t,ht⟩ := hc c hconst
    apply hf
    rw [cf]
    simp only [ht,Pi.sub_apply,← mul_sum,sum_sub_distrib]
    rw [show (∑ j, x j) = ∑ j, b j by linarith [he b hb],sub_self,mul_zero]
  have hm' := AffineSubspace.vadd_mem_of_mem_direction hm (subset_affineSpan ℝ _ hb)
  simpa only [vadd_eq_add,sub_add_cancel] using hm'

theorem box_affine_hull {d n k : ℕ} (hd : 1 ≤ d) (hn : 4 ≤ n) (hk : 2 ≤ k) (hs : k+2 ≤ n^d)
    (rep : J → Disp d) (hi : Function.Injective rep) (hh : ∀ i j, -rep i ≠ rep j)
    (hr : ∀ j, ∃ x y : Site d n, x ≠ y ∧ diff x y = rep j)
    (cover : ∀ x y : Site d n, x ≠ y → ∃ j, diff x y = rep j ∨ diff x y = -rep j)
    (y : J → ℝ) :
    let φ := (k:ℝ)/(n:ℝ)^d
    y ∈ affineSpan ℝ (boxMap d n φ rep '' {p | Legal k φ p}) ↔ 2 * ∑ j, y j = -(φ*(1-φ)) := by
  intro φ
  have hcard : Fintype.card (Site d n) = n^d := by simp [Site,Fintype.card_fun]
  have h := uniform_legal (S:=Site d n) (k:=k) (by omega) (by omega)
  rw [hcard,Nat.cast_pow] at h
  have hφ : (k:ℝ) = (n:ℝ)^d * φ := by unfold φ; field_simp
  apply affine_hull_criterion
  · exact ⟨_,_,h,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact box_sum (by omega) hφ rep hi hh cover hp
  · intro c hc
    exact box_annihilator hd hn hk hs rep hi hh hr c
      (fun p q hp hq => hc _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩)

#print axioms linear_coordinates
#print axioms affine_hull_criterion
#print axioms box_affine_hull
end Paper1.Boxes
end
