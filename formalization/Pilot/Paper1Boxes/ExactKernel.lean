import Pilot.Paper1Boxes.Averaging
import Pilot.Paper1Boxes.Representatives

/-! The entire displacement kernel from a representative vector. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Mixed
set_option maxHeartbeats 1800000
variable {d n : ℕ} {A : Type} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
  {Y : (Grid d → A) → Bool} {φ : ℝ}

def extend (φ : ℝ) (y : Axis d n → ℝ) (h : Grid d) :=
  (if h = 0 then φ*(1-φ) else 0) + coeff (representative d n) y h

theorem rep_ne_zero (j : Axis d n) : representative d n j ≠ 0 := by
  obtain ⟨x,y,hxy,h⟩ := rep_pair j
  exact fun e => hxy ((diff_zero_iff x y).mp (h.trans e))

theorem extend_rep (φ : ℝ) (y : Axis d n → ℝ) (j : Axis d n) :
    extend φ y (representative d n j) = y j := by
  rw [extend,if_neg (rep_ne_zero j),zero_add,coeff_rep _ (rep_injective d n) rep_opposite]

theorem extend_zero (φ : ℝ) (y : Axis d n → ℝ) : extend φ y 0 = φ*(1-φ) := by
  rw [extend,if_pos rfl,coeff]
  have he : ∀ i : Axis d n, (0 : Grid d) ≠ representative d n i := fun i => (rep_ne_zero i).symm
  simp [orient,he]

theorem extend_even (φ : ℝ) (y : Axis d n → ℝ) (h : Grid d) :
    extend φ y (-h) = extend φ y h := by simp only [extend,neg_eq_zero,coeff_even]

theorem extend_off (φ : ℝ) (y : Axis d n → ℝ) (h : Grid d) (hz : h ≠ 0)
    (ho : h ∉ offsets d n) : extend φ y h = 0 := by
  rw [extend,if_neg hz,zero_add,coeff]
  apply sum_eq_zero
  intro i _
  obtain ⟨x,z,_,he⟩ := rep_pair i
  have hn : h ≠ representative d n i := fun e => ho ((mem_offsets h).mpr ⟨x,z,he.trans e.symm⟩)
  have hm : -h ≠ representative d n i := by
    intro e
    apply ho
    apply (mem_offsets h).mpr
    exact ⟨z,x,by rw [diff_symm,he,← e,neg_neg]⟩
  simp [orient,hn,hm]

theorem kernel_zero (hm : (∫ z, realBit Y z ∂iid μ (Grid d)) = φ) :
    kernel μ Y φ 0 = φ*(1-φ) := by
  have hz : (fun z => realBit Y z * realBit Y (shift 0 z)) = realBit Y := by
    funext z
    have e : shift 0 z = z := by funext x; simp [shift]
    rw [e]
    unfold realBit
    split <;> simp
  rw [kernel,corr,hz,hm]
  ring

theorem kernel_even (hY : Measurable Y) (μ : Measure A) [IsProbabilityMeasure μ] (φ : ℝ)
    (h : Grid d) : kernel μ Y φ (-h) = kernel μ Y φ h := by
  have hh := corr_shift μ (realBit Y) (realBit Y) (bit_meas hY) (bit_meas hY) h 0
  rw [zero_sub] at hh
  rw [kernel,kernel,← hh,corr]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  have e : shift 0 z = z := by funext x; simp [shift]
  dsimp only
  rw [e,mul_comm]

theorem full_kernel (y : Axis d n → ℝ) (hY : Measurable Y)
    (hm : (∫ z, realBit Y z ∂iid μ (Grid d)) = φ)
    (hr : ∀ j, kernel μ Y φ (representative d n j) = y j)
    (ho : ∀ h, h ∉ offsets d n → kernel μ Y φ h = 0) :
    kernel μ Y φ = extend φ y := by
  funext h
  by_cases hz : h = 0
  · subst h
    rw [kernel_zero hm,extend_zero]
  by_cases hi : h ∈ offsets d n
  · obtain ⟨x,z,rfl⟩ := (mem_offsets h).mp hi
    obtain ⟨j,he|he⟩ := rep_cover x z (fun e => hz ((diff_zero_iff x z).mpr e))
    · rw [he,hr,extend_rep]
    · rw [he,kernel_even hY,extend_even,hr,extend_rep]
  · rw [ho h hi,extend_off φ y h hz hi]

#print axioms extend
#print axioms rep_ne_zero
#print axioms extend_rep
#print axioms extend_zero
#print axioms extend_even
#print axioms extend_off
#print axioms kernel_zero
#print axioms kernel_even
#print axioms full_kernel
end Paper1.Boxes.Mixed
end
