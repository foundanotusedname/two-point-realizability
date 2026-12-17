import Pilot.Paper1Boxes.GreedyCells

/-! Finite Euclidean neighbourhoods for greedy centers in all coordinates. -/
open Finset Paper1Full.Resampling Paper1.Boxes.Greedy
open scoped Classical
noncomputable section
namespace Paper1.Closure.Voronoi
variable {d r : ℕ}

def energy (x : Grid d) : ℤ := ∑ i, x i ^ 2

def ball (d r : ℕ) := (box d r).filter fun x => energy x ≤ (r:ℤ)^2

theorem energy_nonneg (x : Grid d) : 0 ≤ energy x := sum_nonneg fun _ _ => sq_nonneg _

theorem energy_neg (x : Grid d) : energy (-x) = energy x := by simp [energy]

theorem energy_coordinate (x : Grid d) (i : Fin d) : x i ^ 2 ≤ energy x :=
  single_le_sum (f:=fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem in_ball (x : Grid d) : x ∈ ball d r ↔ energy x ≤ (r:ℤ)^2 := by
  rw [ball,mem_filter,box_mem]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  intro i
  have hi := (energy_coordinate x i).trans h
  exact abs_le.mp (le_of_sq_le_sq (by rw [sq_abs];exact hi) (by positivity))

theorem inside_box {x : Grid d} (h : x ∈ ball d r) : x ∈ box d r := (mem_filter.mp h).1

theorem ball_zero (d r : ℕ) : 0 ∈ ball d r := by rw [in_ball];simp [energy,sq_nonneg]

theorem ball_neg {x : Grid d} (h : x ∈ ball d r) : -x ∈ ball d r := by
  rw [in_ball,energy_neg]
  exact (in_ball x).mp h

theorem two_inside {x y : Grid d} (hx : 4*energy x ≤ (r:ℤ)^2)
    (hy : 4*energy y ≤ (r:ℤ)^2) : x - y ∈ ball d r := by
  have hh : energy (x-y) ≤ 2*energy x + 2*energy y := by
    unfold energy
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply]
    nlinarith [sq_nonneg (x i+y i)]
  rw [in_ball]
  linarith

theorem box_inside {b : ℕ} (hb : 4*(d:ℤ)*(b:ℤ)^2 ≤ (r:ℤ)^2)
    {x : Grid d} (hx : x ∈ box d b) : 4*energy x ≤ (r:ℤ)^2 := by
  have he : energy x ≤ ∑ _i : Fin d, (b:ℤ)^2 := by
    refine sum_le_sum fun i _ => ?_
    have h := abs_le.mpr ((box_mem x).mp hx i)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  linarith

#print axioms energy
#print axioms ball
#print axioms energy_nonneg
#print axioms energy_neg
#print axioms energy_coordinate
#print axioms in_ball
#print axioms inside_box
#print axioms ball_zero
#print axioms ball_neg
#print axioms two_inside
#print axioms box_inside
end Paper1.Closure.Voronoi
end
