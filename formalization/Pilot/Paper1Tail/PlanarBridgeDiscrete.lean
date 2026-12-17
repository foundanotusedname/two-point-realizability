import Pilot.Paper1Tail.PlanarBridgeArea
import Pilot.Paper1Tail.PlanarBridgeCharge
import Pilot.Paper1Tail.PlanarKernelCharge

/-! A single discrete source and recipient triple. The arrow definition
allows repeated recipient cells and takes all three contributions. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
open scoped ENNReal Function
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {E F : Set Plane} {ε R : ℝ} {Q P I : Type}
  (p : Q → ℕ → P) (i : Q → ℕ → I) (s : Q → ℕ → Finset I) (w : Q → ℕ → I → ℝ)
  (a : Q → ℕ → ℝ)
set_option maxHeartbeats 1900000

def rowMass (j : ℕ) (c : Fin 4) (q : Fin 4 → Q) (z : Pool P × Positions Q) (ε R : ℝ) :=
  (rowWeight p i s w a j c q z).toReal *
    candidate ε R (positions4 q z.2 c) (fun k => positions4 q z.2 (c.succAbove k))

theorem rowMass_zero (j : ℕ) (c : Fin 4) (q : Fin 4 → Q) (z : Pool P × Positions Q)
    (h : ¬∀ b, z.1 ∈ leaves (p (q b)) (i (q b)) (s (q b)) (w (q b)) b (levels j c b)) :
    rowMass p i s w a j c q z ε R = 0 := by
  rw [rowMass,rowWeight,atoms4_event,indicator_of_not_mem (mt mem_iInter.mp h),ENNReal.toReal_zero,zero_mul]

theorem rowMass_eq (j : ℕ) (c : Fin 4) (q : Fin 4 → Q) (z : Pool P × Positions Q)
    (ha : ∀ q k, 0 < a q k) (hb : ∀ q k, 2*a q k ≤ a q (k+1))
    (h : ∀ b, z.1 ∈ leaves (p (q b)) (i (q b)) (s (q b)) (w (q b)) b (levels j c b)) :
    rowMass p i s w a j c q z ε R =
      mass4 (exitWeight (a (q c) j) (a (q c) (j+1)))
        (fun k => exitWeight (a (q (c.succAbove k)) (j+1)) (a (q (c.succAbove k)) (j+2))) *
      candidate ε R (positions4 q z.2 c) (fun k => positions4 q z.2 (c.succAbove k)) := by
  rw [rowMass,rowWeight,atoms4_event,indicator_of_mem (mem_iInter.mpr h),ENNReal.toReal_prod]
  have he (q k) : 0 ≤ exitWeight (a q k) (a q (k+1)) :=
    (ha q k).le.trans (exitWeight_range (ha q k) (hb q k)).1
  rw [c.prod_univ_succAbove]
  simp only [mass4,levels,ite_true,if_neg (Fin.succAbove_ne _ _),ENNReal.toReal_ofReal (he _ _)]

variable {N J : Type} [DecidableEq N] (preds : N → Finset N) (recips : N → J → Fin 3 → N)
  (x : N → Plane) (A B : Finset N)

theorem physical_charge (hE : ∀ n, x n ∈ E ↔ n ∈ A) {n : N} {b : J}
    (hp : ∀ k, n ∈ preds (recips n b k))
    (he : 0 < ε) (hε : closedBall equilateral ε ⊆ {u | Good u}) (hr : 0 < R)
    (hc : candidate ε R (x n) (fun k => x (recips n b k)) ≠ 0) :
    charge preds (arrows recips (fun t v => bary (displacement x recips t v))) A n b =
      cellCharge E (x n) (fun k => x (recips n b k)) := by
  obtain ⟨r,u,hpos,hu,hx⟩ := candidate_witness he hε hr hc
  rw [kernel_charge preds A recips x E hE hp hpos hu (fun k => congrFun hx k),hx,
    charge_points E (x n) hpos hu]
  simp only [template,dif_pos hu]

theorem entry_discrete (j : ℕ) (c : Fin 4) (q : Fin 4 → Q) (z : Pool P × Positions Q)
    (hE : ∀ n, x n ∈ E ↔ n ∈ A) (hF : ∀ n, x n ∈ F ↔ n ∈ B) {n : N} {b : J}
    (hp : ∀ k, n ∈ preds (recips n b k)) (hx : x n = positions4 q z.2 c)
    (hy : ∀ k, x (recips n b k) = positions4 q z.2 (c.succAbove k))
    (he : 0 < ε) (hε : closedBall equilateral ε ⊆ {u | Good u}) (hr : 0 < R) :
    let β := arrows recips (fun t v => bary (displacement x recips t v))
    entry p i s w a (weighted ε R E F) j c q z =
      rowMass p i s w a j c q z ε R * (charge preds β A n b * charge preds β B n b) := by
  intro β
  rw [entry,weighted,select_eq,rowMass]
  simp only [← hx,← hy]
  by_cases hc : candidate ε R (x n) (fun k => x (recips n b k)) = 0
  · simp only [hc,mul_zero,zero_mul]
  rw [physical_charge preds recips x A hE hp he hε hr hc,
    physical_charge preds recips x B hF hp he hε hr hc,mul_assoc]

#print axioms rowMass
#print axioms rowMass_zero
#print axioms rowMass_eq
#print axioms physical_charge
#print axioms entry_discrete
end Paper1Tail.Planar.Bridge
end
