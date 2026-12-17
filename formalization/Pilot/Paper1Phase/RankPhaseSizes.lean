import Pilot.Paper1Phase.RankPhaseAddress
import Pilot.Paper1Closure.RationalBoxes

/-! Simultaneous size, density and divisibility constraints at rational density. -/
open Finset Paper1Full.Resampling Paper1.Closure Paper1.Boxes Paper1.Boxes.OldGroups
open scoped Classical
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1200000
variable {d m p q : ℕ}

theorem choose_box (i : Fin d) (hd : 2 ≤ d) (hm : 2 ≤ m) (hp : 0 < p) (hpq : p < q) :
    ∃ n l : ℕ, m ∣ n ∧ m < n ∧ 2*diameter q + 2*q ≤ n ∧
      m+2 ≤ Fintype.card (Label i m n) ∧ l ≤ Fintype.card (Label i m n) ∧
      2 ≤ l*m ∧ l*m+2 ≤ n^d ∧ (l:ℝ)/Fintype.card (Label i m n) = (p:ℝ)/q ∧
      ((l*m:ℕ):ℝ)/(n:ℝ)^d = (p:ℝ)/q := by
  let B := 2*diameter q + 2*q + m + 2
  let n := m * (q*B)
  let L := B * n^(d-1)
  have hB : 2*diameter q + 2*q + m + 2 = B := rfl
  have hq : 0 < q := by omega
  have hm' : 0 < m := by omega
  have hBn : B ≤ n := (Nat.le_mul_of_pos_left B hq).trans
    (Nat.le_mul_of_pos_left (q*B) hm')
  have hn : 0 < n := by omega
  have hn' : m ∣ n := ⟨_,rfl⟩
  have hBL : B ≤ L := Nat.le_mul_of_pos_right _ (pow_pos hn _)
  have hl : 0 < L := by omega
  have hN : n^d = q*L*m := by
    calc
      n^d = n * n^(d-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)]
      _ = _ := by unfold L n; ring
  have hK : Fintype.card (Label i m n) = q*L :=
    Nat.eq_of_mul_eq_mul_right hm' ((split_card i hm' hn').trans hN)
  have hL : L ≤ q*L := Nat.le_mul_of_pos_left L hq
  have hs : (p*L+1)*m ≤ q*L*m :=
    Nat.mul_le_mul_right m (Nat.mul_lt_mul_of_pos_right hpq hl)
  rw [Nat.add_mul,one_mul] at hs
  have hk : m ≤ p*L*m := Nat.le_mul_of_pos_left m (Nat.mul_pos hp hl)
  have hQ : (0:ℝ) < q := by exact_mod_cast hq
  have hM : (0:ℝ) < m := by exact_mod_cast hm'
  have hR : (0:ℝ) < L := by exact_mod_cast hl
  refine ⟨n,p*L,hn',by omega,by omega,by omega,?_,by omega,by omega,?_,?_⟩
  · rw [hK]
    exact Nat.mul_le_mul_right _ hpq.le
  · rw [hK,Nat.cast_mul,Nat.cast_mul]
    field_simp
    unfold L
    simp only [Nat.cast_mul,Nat.cast_pow]
    ring
  · rw [← Nat.cast_pow,hN]
    simp only [Nat.cast_mul]
    field_simp
    ring

#print axioms choose_box
end Paper1.RankPhase
end
