import Pilot.Paper1Tail.PlanarWeights

/-! Bounds for the entire normalizing constant. A single triple close to
its targets supplies the lower bound regardless of the other candidates. -/
open Paper1Tail.Kernel Metric Finset
noncomputable section
namespace Paper1Tail.Planar
variable {I : Type} {s J c C ε δ : ℝ}

def entry (ε R : ℝ) (x : Plane) (y : I → Triangle) (w : ℝ) (v : I → Fin 3 → ℝ) (i : I) :=
  mass4 w (v i) * candidate ε R x (y i)

theorem normalizer_bounds (hs : 0 < s) (hj : 0 < J) (hc : 0 < c) (hC : 0 < C)
    (hd : 0 < δ) (hd' : δ ≤ 1) (he : δ ≤ ε) (x : Plane) (y : I → Triangle)
    (A : Finset I) {N : ℕ} (hn : A.card ≤ N) {w : ℝ} {v : I → Fin 3 → ℝ}
    (hw : c*s^2 ≤ w ∧ w ≤ C*s^2)
    (hv : ∀ i ∈ A, ∀ j, c*(100*s)^2 ≤ v i j ∧ v i j ≤ C*(100*s)^2)
    (hy : ∃ i ∈ A, ∀ j, dist (y i j) (x+(2*(J*s)) • equilateral j) ≤ δ*(J*s)) :
    (∀ i ∈ A, 0 ≤ entry ε (J*s) x y w v i) ∧
    (c^4*100^6)*δ*height ε/(3^9*J^8) ≤ ∑ i ∈ A, entry ε (J*s) x y w v i ∧
    (∑ i ∈ A, entry ε (J*s) x y w v i) ≤ N * (99*(C^4*100^6)*height ε/J^8) := by
  have ha (i) (hi : i ∈ A) := mass4_bounds hc hw (hv i hi)
  have hb (i) (hi : i ∈ A) := scaled_upper (ε:=ε) (x:=x) (y:=y i) hs hj (ha i hi).2
    ((by positivity : (0:ℝ) ≤ (c^4*100^6)*s^8).trans (ha i hi).1)
  have hp (i) (hi : i ∈ A) : 0 ≤ entry ε (J*s) x y w v i := (hb i hi).1
  refine ⟨hp,?_,?_⟩
  · obtain ⟨i,hi,h⟩ := hy
    exact (scaled_lower hs hj (by positivity) (ha i hi).1 hd hd' he h).trans
      (single_le_sum hp hi)
  · refine (sum_le_sum (s:=A) (fun i hi => (hb i hi).2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have ht : 0 ≤ height ε := by unfold height; positivity
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

theorem normalized_variance {z Z : ℝ} (hz : 0 < z) :
    ∃ k : ℕ, 1 ≤ k ∧ Z/z < (k:ℝ)^2 ∧
      ∀ t : ℝ, z ≤ t → t ≤ Z → 1 ≤ (1/z)*t ∧ (1/z)*t ≤ (k:ℝ)^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (1:ℝ) (Z/z))
  have h1 := (le_max_left _ _).trans hk.le
  have h2 : Z/z < (k:ℝ)^2 := lt_of_lt_of_le ((le_max_right _ _).trans_lt hk) (by nlinarith)
  refine ⟨k,by exact_mod_cast h1,h2,fun t hl hu => ?_⟩
  rw [one_div,← div_eq_inv_mul]
  exact ⟨(one_le_div hz).mpr hl,(div_le_div_of_nonneg_right hu hz.le).trans h2.le⟩

#print axioms normalizer_bounds
#print axioms normalized_variance
end Paper1Tail.Planar
end
