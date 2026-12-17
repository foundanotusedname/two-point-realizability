import Pilot.Paper2Full.CubeGrid

/-! Place floor(L/h)^d disjoint open cubes of side h inside the cube of side L.
All translations depend on L, so both end strips are accounted for. -/
open MeasureTheory Set Paper3.PoissonMarked Filter
open scoped Topology ENNReal
noncomputable section
namespace Paper2.Rare
variable {d : ℕ} {L h : ℝ}

def tileShift (L h : ℝ) (i : Fin d → ℕ) : Space d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun j => L/2 - (i j:ℝ)*h - h/2)

def tile (L h : ℝ) (i : Fin d → ℕ) : Set (Space d) :=
  (fun u => tileShift L h i + u) ⁻¹' cube d h

theorem tile_mem (hh : 0 < h) (L : ℝ) (i : Fin d → ℕ) (x : Space d) :
    x ∈ tile L h i ↔ ∀ j, (i j:ℝ)*h < L/2 + x j ∧ L/2 + x j < ((i j:ℝ)+1)*h := by
  rw [tile,mem_preimage,cube_mem hh]
  apply forall_congr'
  intro j
  change |L/2-(i j:ℝ)*h-h/2+x j| < h/2 ↔ _
  rw [abs_lt]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

theorem tile_disjoint (d : ℕ) (L : ℝ) (hh : 0 < h) :
    Pairwise (fun i j : Fin d → ℕ => Disjoint (tile L h i) (tile L h j)) := by
  intro i j hij
  refine disjoint_left.mpr fun x hx hy => hij ?_
  funext a
  have hi := (tile_mem hh L i x).mp hx a
  have hj := (tile_mem hh L j x).mp hy a
  have h1 : i a < j a + 1 := by exact_mod_cast (lt_of_mul_lt_mul_right (hi.1.trans hj.2) hh.le)
  have h2 : j a < i a + 1 := by exact_mod_cast (lt_of_mul_lt_mul_right (hj.1.trans hi.2) hh.le)
  omega

theorem tile_inside (hl : 0 < L) (hh : 0 < h) {i : Fin d → ℕ}
    (hi : i ∈ gridBox d ⌊L/h⌋₊) : tile L h i ⊆ cube d L := by
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
  intro x hx
  apply (cube_mem hl).mpr
  intro j
  have hj := (tile_mem hh L _ x).mp hx j
  have hu : ((t j).val:ℝ)+1 ≤ L/h := by
    apply le_trans _ (Nat.floor_le (by positivity : 0 ≤ L/h))
    exact_mod_cast (show (t j).val+1 ≤ ⌊L/h⌋₊ from (t j).isLt)
  have h1 := (le_div_iff₀ hh).mp hu
  have h2 : 0 ≤ ((t j).val:ℝ)*h := by positivity
  apply abs_lt.mpr
  constructor <;> linarith

theorem tile_ratio_limit (hh : 0 < h) :
    Tendsto (fun L : ℝ => (⌊L/h⌋₊:ℝ)/L) atTop (𝓝 (1/h)) := by
  have hlow : Tendsto (fun L : ℝ => 1/h - 1/L) atTop (𝓝 (1/h)) := by
    simpa only [one_div,sub_zero] using
      (tendsto_const_nhds (x:=h⁻¹)).sub (tendsto_inv_atTop_zero (𝕜:=ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
    rw [le_div_iff₀ hl,sub_mul,one_div_mul_cancel hl.ne',one_div,mul_comm h⁻¹,← div_eq_mul_inv]
    linarith [Nat.lt_floor_add_one (L/h)]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
    rw [div_le_iff₀ hl,one_div,mul_comm,← div_eq_mul_inv]
    exact Nat.floor_le (by positivity)

#print axioms tileShift
#print axioms tile
#print axioms tile_mem
#print axioms tile_disjoint
#print axioms tile_inside
#print axioms tile_ratio_limit
end Paper2.Rare
end
