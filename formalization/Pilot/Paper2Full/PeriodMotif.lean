import Pilot.Paper2Full.PeriodPhase
import Pilot.Paper2Full.PeriodBoxes

/-!
# A periodic array of finite point samples

Each cell stores the restriction in local coordinates, as a finite subset of
its half-open cube. The period-motif matrix retains all pairs of box and
particle indices. The period basis is scalar diagonal.
-/

open Matrix Set
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1200000

variable {d : Type} [Fintype d] [DecidableEq d] {K : ℕ}

omit [DecidableEq d] [Fintype d] in
/-- Restriction of an arbitrary locally finite set to the basic cell. -/
theorem finite_tile_sample (a : ℝ) (X : Set (d → ℝ))
    (hx : ∀ C : Set (d → ℝ), IsCompact C → (X ∩ C).Finite) :
    (X ∩ tile a 0).Finite := by
  apply (hx (Icc (0 : d → ℝ) (fun _ => a)) isCompact_Icc).subset
  rintro y ⟨hy, hz⟩
  refine ⟨hy, fun i => ?_, fun i => ?_⟩
  · simpa using (hz i).1
  · simpa using (hz i).2.le

def sampleCell (a : ℝ) (X : Set (d → ℝ))
    (hx : ∀ C : Set (d → ℝ), IsCompact C → (X ∩ C).Finite) :=
  (finite_tile_sample a X hx).toFinset

variable (Y : (d → Fin K) → Finset (d → ℝ))

abbrev Motif := Σ c : d → Fin K, ↥(Y c)

def arrayMatrix (a : ℝ) : Matrix d (d ⊕ Motif Y) ℝ :=
  Matrix.of fun i => Sum.elim (fun j => if i = j then a * (K : ℝ) else 0)
    (fun b => a * ((b.1 i).val : ℝ) + b.2.val i)

omit [Fintype d] in
theorem array_basis (a : ℝ) : basis (arrayMatrix Y a) = (a * (K : ℝ)) • (1 : Matrix d d ℝ) := by
  ext i j
  by_cases h : i = j <;> simp [basis, arrayMatrix, h, Matrix.one_apply]

theorem array_det (a : ℝ) : (basis (arrayMatrix Y a)).det = (a * K) ^ Fintype.card d := by
  rw [array_basis, Matrix.det_smul, Matrix.det_one, mul_one]

theorem array_nonsingular {a : ℝ} (ha : 0 < a) (hK : 0 < K) :
    IsUnit (basis (arrayMatrix Y a)).det := by
  rw [array_det, isUnit_iff_ne_zero]
  positivity

/-- An integer box is identified by a residue in the array and a period
shift. -/
def boxIndex (c : d → Fin K) (z : d → ℤ) : d → ℤ :=
  fun i => ((c i).val : ℤ) + (K : ℤ) * z i

theorem array_point (a : ℝ) (u : d → ℝ) (b : Motif Y) (z : d → ℤ) (i : d) :
    point (arrayMatrix Y a) u (b, z) i =
      a * (boxIndex b.1 z i : ℝ) + b.2.val i + a * K * u i := by
  rw [point, array_basis, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, offset, arrayMatrix, Matrix.of_apply,
    Sum.elim_inr, boxIndex, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

/-- Without phase shift the geometric particle lies in its designated box. -/
theorem array_tile (a : ℝ) (hy : ∀ c, ∀ y ∈ Y c, y ∈ tile a 0)
    (b : Motif Y) (z : d → ℤ) :
    point (arrayMatrix Y a) 0 (b, z) ∈ tile a (boxIndex b.1 z) := by
  intro i
  have h := hy b.1 b.2.val b.2.property i
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_add, mul_one] at h
  rw [array_point, Pi.zero_apply]
  constructor <;> linarith

omit [Fintype d] [DecidableEq d] in
/-- Each integer box occurs once when the period shift varies. -/
theorem box_bijective (hK : 0 < K) :
    Function.Bijective (fun t : (d → Fin K) × (d → ℤ) => boxIndex t.1 t.2) := by
  constructor
  · rintro ⟨c, z⟩ ⟨b, w⟩ h
    have hs (i : d) : ((c i).val : ℤ) + K * z i = ((b i).val : ℤ) + K * w i := congrFun h i
    have hm (j : Fin K) : ((j.val : ℤ) % K) = j.val := Int.emod_eq_of_lt (by omega) (by omega)
    have hc : c = b := by
      funext i
      have hr := congrArg (fun x : ℤ => x % K) (hs i)
      simp only [Int.add_mul_emod_self_left, hm] at hr
      exact Fin.ext (by exact_mod_cast hr)
    subst b
    have hz : z = w := by
      funext i
      exact mul_left_cancel₀ (show (K : ℤ) ≠ 0 by omega) (add_left_cancel (hs i))
    rw [hz]
  · intro x
    have hp : 0 < (K : ℤ) := by omega
    have hn (i : d) := Int.emod_nonneg (x i) hp.ne'
    have hl (i : d) := Int.emod_lt_of_pos (x i) hp
    let c (i : d) : Fin K := ⟨(x i % K).toNat, by have := hl i; omega⟩
    refine ⟨(c, fun i => x i / K), ?_⟩
    funext i
    change ((x i % (K : ℤ)).toNat : ℤ) + (K : ℤ) * (x i / K) = x i
    rw [Int.toNat_of_nonneg (hn i), Int.emod_def]
    ring

/-- Distinct sample labels give distinct positions already before the
algebraically independent perturbation. -/
theorem array_injective {a : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hy : ∀ c, ∀ y ∈ Y c, y ∈ tile a 0) : Function.Injective (point (arrayMatrix Y a) 0) := by
  rintro ⟨⟨c, x⟩, z⟩ ⟨⟨b, y⟩, w⟩ he
  have hx := (mem_tile_iff ha _ _).mp (array_tile Y a hy ⟨c,x⟩ z)
  have hy' := (mem_tile_iff ha _ _).mp (array_tile Y a hy ⟨b,y⟩ w)
  rw [he] at hx
  have hc : (c,z) = (b,w) := (box_bijective (d := d) hK).1 (hx.trans hy'.symm)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  have hxy : x = y := by
    apply Subtype.ext
    funext i
    have hi := congrFun he i
    rw [array_point, array_point, add_left_inj, add_right_inj] at hi
    exact hi
  rw [hxy]

#print axioms box_bijective
#print axioms array_injective
#print axioms finite_tile_sample
#print axioms sampleCell
#print axioms Motif
#print axioms arrayMatrix
#print axioms array_basis
#print axioms array_det
#print axioms array_nonsingular
#print axioms boxIndex
#print axioms array_point
#print axioms array_tile

end Paper2.Period
