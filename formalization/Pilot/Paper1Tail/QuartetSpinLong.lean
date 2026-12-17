import Pilot.Paper1Tail.QuartetSpinFiber

/-! Long pairs and quartets contribute the prescribed correction. The
summability used for grouping follows directly from the mesh estimates. -/
open Paper1Full.Resampling Paper1Tail.QuartetMesh
noncomputable section
namespace Paper1Tail.QuartetSpin
set_option maxHeartbeats 1800000
variable {d : ℕ} {A L : ℝ} {e z : Grid d}

theorem sum_incoming (hd : 0 < d) (hl : 1 ≤ L) (hA : 0 ≤ A) (he : ‖e‖ ≤ 1) (z : Grid d) :
    HasSum (fun h => incomingPair A L e h z) (demand A L e z) := by
  have hs (u : Grid d) : Summable (fun h => weight A L e h u) := by
    apply Summable.of_nonneg_of_le (fun h => weight_nonneg hA L e h u) _
      (total_mass hd hl hA he).1
    intro h
    exact (weight_row A L he h).le_tsum u (fun j _ => weight_nonneg hA L e h j)
  exact ((hs z).hasSum.add (hs (z-e)).hasSum).mul_left 2

def longTerm (A L : ℝ) (e : Grid d) (P : Grid d → ℝ) (z : Grid d) :
    Grid d × Option (Grid d) → ℝ
  | (h,none) => - (P h * both h z)
  | (h,some u) => weight A L e h u * crossWeight e h u z

def rowTerm (A L : ℝ) (e : Grid d) (P : Grid d → ℝ) (z h : Grid d) :=
  -(P h * both h z) + (outgoing A L e h * (both h z + both e z) -
    incomingPair A L e h z - incomingPair A L e h (-z))

def longValue (A L : ℝ) (e : Grid d) (P : Grid d → ℝ) (z : Grid d) :=
  -(P z + P (-z)) + (outgoing A L e z + outgoing A L e (-z) +
    (∑' h, outgoing A L e h) * both e z - demand A L e z - demand A L e (-z))

theorem long_row (A L : ℝ) (he : ‖e‖ ≤ 1) (P : Grid d → ℝ) (z h : Grid d) :
    HasSum (fun u => longTerm A L e P z (h,u)) (rowTerm A L e P z h) :=
  option_sum (f:=fun u => longTerm A L e P z (h,u)) (cross_sum A L he h z)

theorem long_rows (hd : 0 < d) (hl : 1 ≤ L) (hA : 0 ≤ A) (he : ‖e‖ ≤ 1)
    (P : Grid d → ℝ) (z : Grid d) : HasSum (rowTerm A L e P z) (longValue A L e P z) := by
  have hp := (sum_both P id id z (fun _ _ => Iff.rfl)).neg
  have ho := sum_both (outgoing A L e) id id z (fun _ _ => Iff.rfl)
  have hh := (total_mass hd hl hA he).1.hasSum.mul_right (both e z)
  have hk := ((ho.add hh).sub (sum_incoming hd hl hA he z)).sub (sum_incoming hd hl hA he (-z))
  exact (hp.add hk).congr_fun fun h => by simp only [rowTerm,id_eq,mul_add]

theorem long_summable (hd : 0 < d) (hl : 1 ≤ L) (hA : 0 ≤ A) (he : ‖e‖ ≤ 1)
    (P : Grid d → ℝ) (z : Grid d) : Summable (longTerm A L e P z) := by
  have h₀ := (sum_both P id id z (fun _ _ => Iff.rfl)).neg.summable.abs
  let v := fun h : Grid d => |-(P h * both h z)|
  have hv : Summable v := h₀
  have hb (p : Grid d) : |both p z| ≤ 2 := by
    unfold both atom
    split <;> split <;> norm_num
  have hm (h u : Grid d) : |crossWeight e h u z| ≤ 12 := by
    rw [abs_le]
    unfold crossWeight
    have hf (p : Grid d) := abs_le.mp (hb p)
    constructor <;> linarith [hf h,hf e,hf u,hf (u+e),hf (h-u),hf (h-u-e)]
  let M : Grid d × Option (Grid d) → ℝ := fun t => match t.2 with
    | none => v t.1
    | some u => weight A L e t.1 u * 12
  have hM (h : Grid d) : HasSum (fun u => M (h,u)) (v h + outgoing A L e h * 12) :=
    option_sum (f:=fun u => M (h,u)) ((weight_row A L he h).hasSum.mul_right 12)
  have hn : 0 ≤ M := by
    rintro ⟨h,_|u⟩
    · exact abs_nonneg _
    · exact mul_nonneg (weight_nonneg hA L e h u) (by norm_num)
  have ht : Summable M := by
    rw [summable_prod_of_nonneg hn]
    refine ⟨fun h => (hM h).summable,?_⟩
    exact (hv.add ((total_mass hd hl hA he).1.mul_right 12)).congr fun h => (hM h).tsum_eq.symm
  apply Summable.of_norm_bounded _ ht
  rintro ⟨h,_|u⟩
  · exact le_of_eq (Real.norm_eq_abs _)
  · change ‖weight A L e h u * crossWeight e h u z‖ ≤ weight A L e h u * 12
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg hA L e h u)]
    exact mul_le_mul_of_nonneg_left (hm h u) (weight_nonneg hA L e h u)

theorem long_sum (hd : 0 < d) (hl : 1 ≤ L) (hA : 0 ≤ A) (he : ‖e‖ ≤ 1)
    (P : Grid d → ℝ) (z : Grid d) : HasSum (longTerm A L e P z) (longValue A L e P z) := by
  have hs := (long_summable hd hl hA he P z).hasSum
  have hr := hs.prod_fiberwise (long_row A L he P z)
  rw [← hr.unique (long_rows hd hl hA he P z)]
  exact hs

#print axioms sum_incoming
#print axioms long_row
#print axioms long_rows
#print axioms long_summable
#print axioms long_sum
end Paper1Tail.QuartetSpin
end
