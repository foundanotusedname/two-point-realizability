import Pilot.Paper1Phase.RankPhaseSupport

/-! The Euclidean quotient and remainder along one axis. All formulas hold
for negative coordinates as well as nonnegative ones. -/
open Paper1Full.Resampling Paper1.Boxes.OldGroups Finset
noncomputable section
namespace Paper1.RankPhase
variable {d m : ℕ} {i : Fin d}

def coarse (i : Fin d) (a : Fin m) (x : Grid d) : Grid d :=
  fun j => if j = i then (x i + a.val) / (m:ℤ) else x j

def residue (i : Fin d) (a : Fin m) (x : Grid d) : Fin m :=
  let hm : (0:ℤ) < m := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  ⟨((x i + a.val) % (m:ℤ)).toNat,by
    have h := Int.emod_lt_of_pos (x i + a.val) hm
    omega⟩

def restore (i : Fin d) (a b : Fin m) (y : Grid d) : Grid d :=
  fun j => if j = i then b.val + (m:ℤ)*y i - a.val else y j

theorem decomposition (i : Fin d) (a : Fin m) (x : Grid d) :
    ((residue i a x).val:ℤ) + (m:ℤ) * coarse i a x i = x i + a.val := by
  have hp : (0:ℤ) < m := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  simp only [residue,coarse,if_true,Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'),Int.emod_add_ediv]

theorem coarse_restore (i : Fin d) (a b : Fin m) (y : Grid d) :
    coarse i a (restore i a b y) = y ∧ residue i a (restore i a b y) = b := by
  have hp : (0:ℤ) < m := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  have h := (Int.ediv_emod_unique (a:=(restore i a b y i)+a.val) (r:=b.val) (q:=y i) hp).mpr
    ⟨by simp [restore],by omega,by omega⟩
  constructor
  · funext j
    by_cases e : j = i
    · subst j; simpa only [coarse,if_true] using h.1
    · simp [coarse,restore,e]
  · exact Fin.ext (by simp only [residue,h.2,Int.toNat_natCast])

def splitGrid (i : Fin d) (a : Fin m) : Grid d ≃ Grid d × Fin m where
  toFun x := (coarse i a x,residue i a x)
  invFun p := restore i a p.2 p.1
  left_inv x := by
    funext j
    by_cases e : j = i
    · subst j; simp only [restore,if_true,decomposition,add_sub_cancel_right]
    · simp [coarse,restore,e]
  right_inv := by rintro ⟨y,b⟩; exact Prod.ext (coarse_restore i a b y).1 (coarse_restore i a b y).2

theorem coarse_add (i : Fin d) (a : Fin m) (x y : Grid d) :
    coarse i a (x+y) = coarse i a x + coarse i (residue i a x) y := by
  have hp : (0:ℤ) < m := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  funext j
  by_cases e : j = i
  · subst j
    have he : x i + y i + a.val = (y i + (residue i a x).val) + (m:ℤ)*coarse i a x i :=
      by linarith [decomposition i a x]
    change ((if i = i then ((x+y) i + a.val)/(m:ℤ) else (x+y) i)) =
      coarse i a x i + coarse i (residue i a x) y i
    rw [if_pos rfl,Pi.add_apply,he,Int.add_mul_ediv_left _ _ hp.ne',add_comm]
    simp only [coarse,if_true]
  · simp [coarse,e]

theorem residue_injective (i : Fin d) (x : Grid d) :
    Function.Injective (fun a : Fin m => residue i a x) := by
  intro a b he
  have hp : (0:ℤ) < m := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  have heq := decomposition i a x
  rw [show residue i a x = residue i b x from he] at heq
  have hab : (a.val:ℤ) - b.val = (m:ℤ)*(coarse i a x i - coarse i b x i) := by
    rw [mul_sub]; linarith [decomposition i b x]
  have hu : coarse i a x i - coarse i b x i = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have := mul_le_mul_of_nonneg_left (show coarse i a x i - coarse i b x i ≤ -1 by omega) hp.le
      omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ coarse i a x i - coarse i b x i by omega) hp.le
      omega
  rw [hu,mul_zero] at hab
  exact Fin.ext (by omega)

def rotatePhase (i : Fin d) (x : Grid d) (m : ℕ) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (fun a => residue i a x)
    (Finite.injective_iff_bijective.mp (residue_injective i x))

#print axioms decomposition
#print axioms coarse_restore
#print axioms splitGrid
#print axioms coarse_add
#print axioms residue_injective
#print axioms rotatePhase
end Paper1.RankPhase
end
