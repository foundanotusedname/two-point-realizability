import Pilot.Paper2Full.CubeEntropy

/-! A fixed lattice of disjoint unit cubes. The cube with side 2n contains
at least n^d of them, which suffices to test a zero limit. -/
open MeasureTheory Set Paper3.PoissonMarked
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Rare
variable {d n : ℕ}

theorem cube_mass {L : ℝ} (h : 0 < L) : volume (cube d L) = ENNReal.ofReal (L^d) := by
  have he : MeasurePreserving (EuclideanSpace.equiv (Fin d) ℝ) :=
    PiLp.volume_preserving_equiv (Fin d)
  rw [cube,he.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    Real.volume_pi_ball _ (half_pos h),Fintype.card_fin,show 2*(L/2) = L by ring]

theorem cube_mem {x : Space d} {L : ℝ} (h : 0 < L) :
    x ∈ cube d L ↔ ∀ i, |x i| < L/2 := by
  rw [cube,mem_preimage,Metric.mem_ball,dist_zero_right,pi_norm_lt_iff (half_pos h)]
  exact forall_congr' fun i => by rw [Real.norm_eq_abs]; rfl

def gridShift (i : Fin d → ℕ) : Space d := (WithLp.equiv 2 (Fin d → ℝ)).symm (fun j => (i j:ℝ))

def gridTile (i : Fin d → ℕ) : Set (Space d) := (fun u => gridShift i + u) ⁻¹' cube d 1

theorem grid_mem (i : Fin d → ℕ) (x : Space d) :
    x ∈ gridTile i ↔ ∀ j, |(i j:ℝ)+x j| < 1/2 := by
  rw [gridTile,mem_preimage,cube_mem zero_lt_one]
  rfl

theorem grid_disjoint (d : ℕ) : Pairwise (fun i j : Fin d → ℕ => Disjoint (gridTile i) (gridTile j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hx hy
  apply hij
  funext a
  have h1 := abs_lt.mp ((grid_mem i x).mp hx a)
  have h2 := abs_lt.mp ((grid_mem j x).mp hy a)
  have h3 : (i a : ℝ) < (j a:ℝ)+1 := by linarith
  have h4 : (j a : ℝ) < (i a:ℝ)+1 := by linarith
  have h5 : i a < j a + 1 := by exact_mod_cast h3
  have h6 : j a < i a + 1 := by exact_mod_cast h4
  omega

def gridBox (d n : ℕ) : Finset (Fin d → ℕ) :=
  Finset.univ.image (fun i : Fin d → Fin n => fun j => (i j).val)

theorem grid_count (d n : ℕ) : (gridBox d n).card = n^d := by
  have hi : Function.Injective (fun i : Fin d → Fin n => fun j => (i j).val) := by
    intro i j h
    exact funext fun a => Fin.ext (congrFun h a)
  rw [gridBox,Finset.card_image_of_injective _ hi,Finset.card_univ]
  simp [Fintype.card_fun]

theorem grid_inside (hn : 0 < n) {i : Fin d → ℕ} (hi : i ∈ gridBox d n) :
    gridTile i ⊆ cube d (2*(n:ℝ)) := by
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
  intro x hx
  apply (cube_mem (by positivity : 0 < 2*(n:ℝ))).mpr
  intro a
  have h := abs_lt.mp ((grid_mem _ x).mp hx a)
  have hu : (((t a).val:ℝ)+1) ≤ (n:ℝ) := by exact_mod_cast (show (t a).val+1 ≤ n from (t a).isLt)
  have hl : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hv := Nat.cast_nonneg (α:=ℝ) (t a).val
  apply abs_lt.mpr
  constructor <;> linarith

#print axioms cube_mass
#print axioms cube_mem
#print axioms gridShift
#print axioms gridTile
#print axioms grid_mem
#print axioms grid_disjoint
#print axioms gridBox
#print axioms grid_count
#print axioms grid_inside
end Paper2.Rare
end
