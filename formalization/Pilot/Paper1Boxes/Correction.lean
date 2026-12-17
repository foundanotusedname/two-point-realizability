import Pilot.Paper1Boxes.Hull

/-! Exact correction of every relative-interior target by mixing a sufficiently
large core with an arbitrary bounded exterior vector in the same affine plane. -/
open Set Filter Topology
noncomputable section
namespace Paper1.Boxes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem correct_mixture {B : Set E} {y : E} (hy : y ∈ intrinsicInterior ℝ B)
    (M : ℝ) (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, 1 - δ < c → c ≤ 1 →
      ∀ z ∈ affineSpan ℝ B, ‖y-z‖ ≤ M →
      ∃ w ∈ B, c • w + (1-c) • z = y := by
  obtain ⟨u,hu,rfl⟩ := mem_intrinsicInterior.mp hy
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  refine ⟨min (1/2) (ε/(2*M)), by positivity, ?_⟩
  intro c hc hc' z hz hm
  have hsub : 1-c < min (1/2) (ε/(2*M)) := by linarith
  have hc0 : 1/2 < c := by linarith [(lt_min_iff.mp hsub).1]
  have hc1 : 0 < c := by linarith
  let r := (1-c)/c
  have hr : 0 ≤ r := div_nonneg (by linarith) hc1.le
  have hr' : r * M < ε := by
    rw [show r = (1-c)/c by rfl, div_mul_eq_mul_div,div_lt_iff₀ hc1]
    have he := (lt_div_iff₀ (by positivity : 0 < 2*M)).mp (lt_min_iff.mp hsub).2
    nlinarith [mul_lt_mul_of_pos_left hc0 hε]
  let w := u.val + r • (u.val - z)
  have hw : w ∈ affineSpan ℝ B := by
    have hd := AffineSubspace.vsub_mem_direction u.property hz
    unfold w
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction ((affineSpan ℝ B).direction.smul_mem r hd) u.property
  have hd : dist w u.val < ε := by
    rw [dist_eq_norm,show w - u.val = r • (u.val-z) by unfold w; abel,norm_smul,Real.norm_of_nonneg hr]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm hr) hr'
  refine ⟨w,hball (show (⟨w,hw⟩ : affineSpan ℝ B) ∈ Metric.ball u ε from hd),?_⟩
  have he : c * r = 1-c := by unfold r; field_simp
  unfold w
  rw [smul_add,smul_smul,he,smul_sub,← add_sub_assoc,sub_add_cancel,← add_smul]
  simp

variable {J : Type*} [Fintype J]

theorem prescribed_covariance {d n k : ℕ} (hd : 1 ≤ d) (hn : 4 ≤ n)
    (hk : 2 ≤ k) (hs : k+2 ≤ n^d) (rep : J → Disp d) (hi : Function.Injective rep)
    (hh : ∀ i j, -rep i ≠ rep j) (hr : ∀ j, ∃ x y : Site d n, x ≠ y ∧ diff x y = rep j)
    (cover : ∀ x y : Site d n, x ≠ y → ∃ j, diff x y = rep j ∨ diff x y = -rep j)
    (y : J → ℝ) :
    let φ := (k:ℝ)/(n:ℝ)^d
    y ∈ intrinsicInterior ℝ (boxMap d n φ rep '' {p | Legal k φ p}) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, 1-δ < c → c ≤ 1 →
      ∀ z : J → ℝ, 2 * ∑ j, z j = -(φ*(1-φ)) → ‖z‖ ≤ φ*(1-φ) →
      ∃ q, Legal k φ q ∧ c • boxMap d n φ rep q + (1-c) • z = y := by
  intro φ hy
  obtain ⟨δ,hδ,hm⟩ := correct_mixture hy (‖y‖ + φ^2 + 1) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro c hc hc' z hz hnz
  have hplane := (box_affine_hull hd hn hk hs rep hi hh hr cover z).mpr hz
  have hnorm : ‖y-z‖ ≤ ‖y‖ + φ^2 + 1 := by
    linarith [norm_sub_le y z, sq_nonneg (φ - 1/2),sq_nonneg φ]
  obtain ⟨w,⟨q,hq,rfl⟩,he⟩ := hm c hc hc' z hplane hnorm
  exact ⟨q,hq,he⟩

#print axioms prescribed_covariance

#print axioms correct_mixture
end Paper1.Boxes
end
