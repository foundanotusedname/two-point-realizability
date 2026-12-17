import Pilot.Paper1Boxes.Proposition
import Pilot.Paper1Boxes.PlanePartition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Paper 1, after the masked covariance formula. The real Fourier polynomial
on a fundamental cube, and its second derivative along each nonzero vector. -/
open Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.OldGroups
noncomputable section
namespace Paper1.Closure.Spectral
variable {d : ℕ} {C : Grid d → ℝ} {φ : ℝ} {A : Finset (Grid d)}

def dot (h : Grid d) (v : Fin d → ℝ) : ℝ := ∑ i, (h i : ℝ) * v i

theorem dot_unit (i : Fin d) (v : Fin d → ℝ) : dot (axis d i.val) v = v i := by
  unfold dot
  rw [sum_eq_single i]
  · simp [axis]
  · intro j _ hj
    simp [axis,show j.val ≠ i.val from fun h => hj (Fin.ext h)]
  · simp

theorem dot_smul (h : Grid d) (v : Fin d → ℝ) (t : ℝ) : dot h (t • v) = t * dot h v := by
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def cosineSum (C : Grid d → ℝ) (A : Finset (Grid d)) (v : Fin d → ℝ) : ℝ :=
  ∑ h ∈ A, C h * Real.cos (dot h v)

theorem zero_mass (hz : (∑ h ∈ A, C h) = 0) (v : Fin d → ℝ) :
    cosineSum C A v = ∑ h ∈ A, -C h * (1 - Real.cos (dot h v)) := by
  simp only [cosineSum,mul_sub,mul_one,neg_mul,sum_sub_distrib,sum_neg_distrib,hz]
  ring

theorem direction_index {v : Fin d → ℝ} (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra he
  exact hv (funext fun i => Classical.byContradiction fun h => he ⟨i,h⟩)

theorem positive_sum (hs : ∀ h, h ∉ A → C h = 0) (hn : ∀ h, h ≠ 0 → C h ≤ 0)
    (ha : ∀ i : Fin d, C (axis d i.val) < 0) (f : Grid d → ℝ) (h0 : f 0 = 0)
    (hf : ∀ h, 0 ≤ f h) {i : Fin d} (hi : 0 < f (axis d i.val)) :
    0 < ∑ h ∈ A, -C h * f h := by
  have hm : axis d i.val ∈ A := by
    by_contra h
    exact (ha i).ne (hs _ h)
  refine (mul_pos (neg_pos.mpr (ha i)) hi).trans_le (single_le_sum (f:=fun h => -C h * f h) ?_ hm)
  intro h _
  by_cases h' : h = 0
  · simp [h',h0]
  exact mul_nonneg (neg_nonneg.mpr (hn h h')) (hf h)

theorem cosine_zero_iff (hs : ∀ h, h ∉ A → C h = 0) (hz : (∑ h ∈ A, C h) = 0)
    (hn : ∀ h, h ≠ 0 → C h ≤ 0) (ha : ∀ i : Fin d, C (axis d i.val) < 0)
    (v : Fin d → ℝ) (hv : ∀ i, |v i| ≤ Real.pi) : cosineSum C A v = 0 ↔ v = 0 := by
  constructor
  · intro he
    by_contra h
    obtain ⟨i,hi⟩ := direction_index h
    obtain ⟨hl,hu⟩ := abs_le.mp (hv i)
    have hne : Real.cos (v i) ≠ 1 := mt (Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [Real.pi_pos] : -(2 * Real.pi) < v i)
      (by linarith [Real.pi_pos] : v i < 2 * Real.pi)).mp hi
    rw [zero_mass hz] at he
    refine (ne_of_gt ?_ : (∑ h ∈ A, -C h * (1 - Real.cos (dot h v))) ≠ 0) he
    exact positive_sum hs hn ha (fun h => 1 - Real.cos (dot h v))
      (by simp [dot]) (fun h => sub_nonneg.mpr (Real.cos_le_one _)) (i:=i)
      (by simpa only [dot_unit] using sub_pos.mpr ((Real.cos_le_one (v i)).lt_of_ne hne))
  · rintro rfl
    simpa [cosineSum,dot] using hz

theorem along_first (C : Grid d → ℝ) (A : Finset (Grid d)) (v : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => cosineSum C A (s • v))
      (∑ h ∈ A, C h * (-Real.sin (t * dot h v) * dot h v)) t := by
  simp only [cosineSum,dot_smul]
  apply HasDerivAt.sum
  intro h _
  have ht : HasDerivAt (fun s : ℝ => s * dot h v) (dot h v) t := by
    simpa using (hasDerivAt_id' t).mul_const (dot h v)
  exact ht.cos.const_mul _

theorem along_second (C : Grid d → ℝ) (A : Finset (Grid d)) (v : Fin d → ℝ) :
    HasDerivAt (deriv (fun s : ℝ => cosineSum C A (s • v)))
      (∑ h ∈ A, -C h * dot h v ^ 2) 0 := by
  rw [show deriv (fun s : ℝ => cosineSum C A (s • v)) =
    (fun t => ∑ h ∈ A, C h * (-Real.sin (t * dot h v) * dot h v)) from
    funext fun t => (along_first C A v t).deriv]
  apply HasDerivAt.sum
  intro h _
  have ht : HasDerivAt (fun s : ℝ => s * dot h v) (dot h v) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (dot h v)
  convert (ht.sin.neg.mul_const (dot h v)).const_mul (C h) using 1
  simp only [zero_mul,Real.cos_zero]
  ring

theorem strict_spectrum (hC : FinitaryCovariance φ C) (hn : ∀ h, h ≠ 0 → C h ≤ 0)
    (ha : ∀ i : Fin d, C (axis d i.val) < 0) :
    ∃ A : Finset (Grid d), (∀ h, h ∉ A → C h = 0) ∧
      (∀ v, cosineSum C A v = ∑ h ∈ A, -C h * (1 - Real.cos (dot h v))) ∧
      (∀ v : Fin d → ℝ, (∀ i, |v i| ≤ Real.pi) → (cosineSum C A v = 0 ↔ v = 0)) ∧
      (∀ v : Fin d → ℝ, v ≠ 0 → 0 < deriv (deriv (fun t : ℝ => cosineSum C A (t • v))) 0) := by
  let A := hC.1.toFinset
  have hs (h) (hh : h ∉ A) : C h = 0 := by
    by_contra h'
    exact hh (hC.1.mem_toFinset.mpr h')
  have hz := (tsum_eq_sum hs).symm.trans hC.2.2.1
  refine ⟨A,hs,zero_mass hz,cosine_zero_iff hs hz hn ha,?_⟩
  intro v hv
  obtain ⟨i,hi⟩ := direction_index hv
  rw [(along_second C A v).deriv]
  exact positive_sum hs hn ha (fun h => dot h v ^ 2) (by simp [dot]) (fun _ => sq_nonneg _)
    (i:=i) (by simpa only [dot_unit] using sq_pos_of_ne_zero hi)

#print axioms dot
#print axioms dot_unit
#print axioms dot_smul
#print axioms cosineSum
#print axioms zero_mass
#print axioms direction_index
#print axioms positive_sum
#print axioms cosine_zero_iff
#print axioms along_first
#print axioms along_second
#print axioms strict_spectrum
end Paper1.Closure.Spectral
end
