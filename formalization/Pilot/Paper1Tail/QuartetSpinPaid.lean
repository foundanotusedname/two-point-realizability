import Pilot.Paper1Tail.QuartetSpinTarget
import Pilot.Paper1Tail.QuartetParameters

/-! The actual horizontal intensity need only exceed the budget charged
in the mesh construction. Extra horizontal and all vertical edges remain. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.QuartetMesh Paper1Tail.Request
open Paper1Tail.Square Paper1Tail.Pairing
open Paper1Tail.QuartetSwitch (unitVec)
noncomputable section
namespace Paper1Tail.QuartetSpin
set_option maxHeartbeats 2500000
variable {d K : ℕ} {A L ρ : ℝ} {z : Grid d} {i j : Fin d}

abbrev extraPair (i j : Fin d) (A L : ℝ) :=
  correction (baseRate (tiles i j)) A L (unitVec i)

def horizontal (i j : Fin d) (K : ℕ) (A L : ℝ) :=
  2 * (source d).real (idle K A L (unitVec i) (extraPair i j A L) 0)

def vertical (i j : Fin d) (K : ℕ) (A L : ℝ) :=
  (source d).real (upright i K A L (extraPair i j A L) 0)

def paid (i j : Fin d) (K : ℕ) (A L ρ : ℝ) (z : Grid d) :=
  coeff (baseRate (tiles i j)) A L ρ (unitVec i) z +
  (horizontal i j K A L - ρ) * atom (unitVec i) z + vertical i j K A L * atom (unitVec j) z

theorem atom_neg (e z : Grid d) : atom e (-z) = atom (-e) z := by
  simp only [atom,neg_eq_iff_eq_neg]

theorem both_atom (e z : Grid d) : both e z = atom e z + atom e (-z) := by
  rw [both,atom_neg]

theorem paid_expand (i j : Fin d) (K : ℕ) (A L ρ : ℝ) (z : Grid d) :
    paid i j K A L ρ z = baseRate (tiles i j) z + extraPair i j A L z +
      demand A L (unitVec i) z - outgoing A L (unitVec i) z +
      (horizontal i j K A L - ∑' h, outgoing A L (unitVec i) h) * atom (unitVec i) z +
      vertical i j K A L * atom (unitVec j) z := by
  unfold paid coeff extraPair atom
  by_cases h : z = unitVec i
  · simp only [if_pos h,if_pos h.symm]
    ring
  · simp only [if_neg h,if_neg (Ne.symm h)]
    ring

theorem root_coeff (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L) (hA : 0 ≤ A)
    (ht : ∀ t, (source d).real (chosen K A L (unitVec i) (extraPair i j A L) t) =
      targetRate A L (unitVec i) (extraPair i j A L) t) (ρ : ℝ) (hz : z ≠ 0) :
    HasSum (fun g : Kind d => (source d).real (root i j K A L (extraPair i j A L) g 0) *
        orderedWeight (sites i j g) (charge g) z)
      ((law d).real (edge (tiles i j) 0 z) - (paid i j K A L ρ z + paid i j K A L ρ (-z))) := by
  have h := root_sum hd hij hl hA (correction_far _ _ _ _) ht hz
  have he : (law d).real (edge (tiles i j) 0 z) = 2 * baseRate (tiles i j) z := by
    unfold baseRate
    ring
  rw [he,paid_expand,paid_expand,baseRate_even]
  convert h using 1
  unfold horizontal vertical longValue
  simp only [both_atom]
  ring

theorem horizontal_lower (hd : 0 < d) (hl : 200000 ≤ L) (hk : 2*(K:ℝ) ≤ L)
    (i j : Fin d) (A : ℝ) : 1 / (7:ℝ)^d ≤ horizontal i j K A L :=
  idle_lower hd (by linarith : 1 ≤ L) hk A _ _ _

theorem paid_lower (hd : 0 < d) (hl : 200000 ≤ L) (hk : 2*(K:ℝ) ≤ L)
    (hr : ρ ≤ 1 / (7:ℝ)^d) (i j : Fin d) (A : ℝ) (z : Grid d) :
    coeff (baseRate (tiles i j)) A L ρ (unitVec i) z ≤ paid i j K A L ρ z := by
  have hh := sub_nonneg.mpr (hr.trans (horizontal_lower hd hl hk i j A))
  have hv : 0 ≤ vertical i j K A L := measureReal_nonneg
  have ha (u : Grid d) : 0 ≤ atom u z := by unfold atom; split <;> norm_num
  exact (le_add_of_nonneg_right (mul_nonneg hh (ha _))).trans
    (le_add_of_nonneg_right (mul_nonneg hv (ha _)))

theorem paid_support (K : ℕ)
    (hf : (Function.support (coeff (baseRate (tiles i j)) A L ρ (unitVec i))).Finite) :
    (Function.support (paid i j K A L ρ)).Finite := by
  refine (hf.union (Set.finite_singleton (unitVec i) |>.insert (unitVec j))).subset ?_
  intro y hy
  by_contra h
  have hc : coeff (baseRate (tiles i j)) A L ρ (unitVec i) y = 0 :=
    not_not.mp (fun hn => h (Or.inl hn))
  have hi : y ≠ unitVec i := fun he => h (Or.inr (Or.inr he))
  have hj : y ≠ unitVec j := fun he => h (Or.inr (Or.inl he))
  exact hy (by simp [paid,hc,atom,hi.symm,hj.symm])

#print axioms atom_neg
#print axioms both_atom
#print axioms paid_expand
#print axioms root_coeff
#print axioms horizontal_lower
#print axioms paid_lower
#print axioms paid_support
end Paper1Tail.QuartetSpin
end
