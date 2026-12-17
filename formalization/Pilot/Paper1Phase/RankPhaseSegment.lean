import Pilot.Paper1Closure.WindowPairs
import Pilot.Paper1Boxes.PlanePartition

/-! The displacement formulas in the segment section of Paper 1. The
parameter K counts blocks and m K counts sites in a box. -/
open Finset Paper1Full.Resampling Paper1.Closure Paper1.Boxes.OldGroups
open scoped Classical
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1100000
variable {d m n : ℕ} {i : Fin d} {h : Grid d} {K v t : ℝ}

def axial (i : Fin d) (h : Grid d) : Prop := ∀ j, j ≠ i → h j = 0

def block (i : Fin d) (m : ℕ) (h : Grid d) : ℝ :=
  if axial i h then sideWeight m (h i) else 0

def start (i : Fin d) (m n : ℕ) (K v : ℝ) (h : Grid d) : ℝ :=
  v * (K * block i m h - window n h) / (K - 1)

def finish (m n : ℕ) (K v : ℝ) (h : Grid d) : ℝ :=
  v * ((m:ℝ) * K * (if h = 0 then 1 else 0) - window n h) / ((m:ℝ) * K - 1)

def segment (i : Fin d) (m n : ℕ) (K v t : ℝ) (h : Grid d) : ℝ :=
  (1-t) * start i m n K v h + t * finish m n K v h

theorem block_nonneg (i : Fin d) (m : ℕ) (h : Grid d) : 0 ≤ block i m h := by
  unfold block
  split
  · exact (side_bounds _ _).1
  · exact le_rfl

theorem side_pos_iff (hm : 0 < m) (z : ℤ) : 0 < sideWeight m z ↔ z.natAbs < m := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [sideWeight,lt_max_iff,or_iff_left (lt_irrefl _),sub_pos,div_lt_iff₀ hm',one_mul,
    ← Int.cast_abs,← Int.cast_natAbs]
  exact_mod_cast (Iff.rfl : z.natAbs < m ↔ z.natAbs < m)

theorem side_min (hm : 0 < m) {z : ℤ} (hz : 0 < sideWeight m z) :
    1 / (m:ℝ) ≤ sideWeight m z := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hle : (z.natAbs:ℝ) + 1 ≤ m := by exact_mod_cast (show z.natAbs + 1 ≤ m from (side_pos_iff hm z).mp hz)
  apply le_trans _ (le_max_left _ _)
  rw [← Int.cast_abs,← Int.cast_natAbs,le_sub_iff_add_le,← add_div,div_le_iff₀ hm',one_mul,add_comm]
  exact hle

theorem block_min (hm : 0 < m) (hb : 0 < block i m h) : 1/(m:ℝ) ≤ block i m h := by
  by_cases ha : axial i h
  · rw [block,if_pos ha] at hb ⊢
    exact side_min hm hb
  · simp [block,ha] at hb

theorem block_window (hm : 0 < m) (hn : m ≤ n) (hb : 0 < block i m h) :
    0 < window n h := by
  unfold block at hb
  split at hb
  next ha =>
    apply prod_pos
    intro j _
    rw [side_pos_iff (hm.trans_le hn)]
    by_cases e : j = i
    · subst j
      exact ((side_pos_iff hm _).mp hb).trans_le hn
    · simpa [ha j e] using hm.trans_le hn
  next => exact (lt_irrefl _ hb).elim

theorem segment_denoms (hm : 2 ≤ m) (hk : (m:ℝ)+2 ≤ K) :
    0 < K-1 ∧ 0 < (m:ℝ)*K-1 := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · linarith
  · nlinarith

theorem segment_zero (i : Fin d) (n : ℕ) (v t : ℝ) (hm : 2 ≤ m) (hk : (m:ℝ)+2 ≤ K) :
    segment i m n K v t 0 = v := by
  obtain ⟨hK,hN⟩ := segment_denoms hm hk
  have ha : axial i 0 := by simp [axial]
  have hw : window n (0 : Grid d) = 1 := by simp [window, sideWeight]
  simp only [segment,start,finish,block,if_pos ha,hw,if_true]
  have h1 : sideWeight m ((0 : Grid d) i) = 1 := by simp [sideWeight]
  rw [h1,mul_one,mul_one,mul_div_cancel_right₀ _ hK.ne',mul_div_cancel_right₀ _ hN.ne']
  ring

theorem segment_negative (hm : 2 ≤ m) (hk : (m:ℝ)+2 ≤ K) (hv : 0 < v)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hh : h ≠ 0) (hb : block i m h = 0)
    (hw : 0 < window n h) : segment i m n K v t h < 0 := by
  obtain ⟨hK,hN⟩ := segment_denoms hm hk
  have a : start i m n K v h < 0 := by
    rw [start,hb,mul_zero,zero_sub]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hv (neg_neg_of_pos hw)) hK
  have b : finish m n K v h < 0 := by
    rw [finish,if_neg hh,mul_zero,zero_sub]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hv (neg_neg_of_pos hw)) hN
  unfold segment
  rcases ht.1.eq_or_lt with e|e
  · rw [← e]; simpa using a
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) a.le)
    (mul_neg_of_pos_of_neg e b)

theorem strict_margin (hm : 2 ≤ m) (hk : (m:ℝ)+2 ≤ K) {b w : ℝ}
    (hb : 1/(m:ℝ) ≤ b) (hw : w ≤ 1) :
    w/((m:ℝ)*K-1) < (K*b-w)/(K-1) := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  obtain ⟨hK,hN⟩ := segment_denoms hm hk
  have kp : 0 < K := by linarith
  have hb' : 1 ≤ b*m := (div_le_iff₀ mp).mp hb
  have hl : 2/(m:ℝ) ≤ K*b-w := by
    rw [div_le_iff₀ mp]
    nlinarith [mul_le_mul_of_nonneg_left hb' kp.le,mul_le_mul_of_nonneg_right hw mp.le]
  rw [div_lt_div_iff₀ hN hK]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hw hK.le) ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hl hN.le)
  rw [div_mul_eq_mul_div,lt_div_iff₀ mp]
  nlinarith

theorem segment_positive (hm : 2 ≤ m) (hk : (m:ℝ)+2 ≤ K) (hv : 0 < v)
    (ht : t ∈ Set.Icc (0:ℝ) (1/2)) (hh : h ≠ 0) (hb : 0 < block i m h) :
    0 < segment i m n K v t h := by
  have hN := (segment_denoms hm hk).2
  have hw := window_bounds n h
  have he : -finish m n K v h < start i m n K v h := by
    rw [finish,if_neg hh,mul_zero,zero_sub,mul_neg,neg_div,neg_neg,start,
      mul_div_assoc,mul_div_assoc]
    exact mul_lt_mul_of_pos_left (strict_margin hm hk (block_min (by omega) hb) hw.2) hv
  have hf : finish m n K v h ≤ 0 := by
    rw [finish,if_neg hh,mul_zero,zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hv.le
      (neg_nonpos.mpr hw.1)) hN.le
  have p : 0 < 1-t := by linarith [ht.2]
  unfold segment
  nlinarith [mul_lt_mul_of_pos_left he p,mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 1-2*t by linarith [ht.2]) hf]

theorem segment_vanish (hm : 2 ≤ m) (hn : m ≤ n) (hh : h ≠ 0) (hw : window n h = 0)
    (i : Fin d) (K v t : ℝ) : segment i m n K v t h = 0 := by
  have hb : block i m h = 0 := (block_nonneg i m h).eq_or_lt.elim Eq.symm fun hp =>
    (hw.not_gt (block_window (by omega) hn hp)).elim
  simp [segment,start,finish,hh,hb,hw]

#print axioms block_nonneg
#print axioms side_pos_iff
#print axioms side_min
#print axioms block_min
#print axioms block_window
#print axioms segment_denoms
#print axioms segment_zero
#print axioms segment_negative
#print axioms strict_margin
#print axioms segment_positive
#print axioms segment_vanish
end Paper1.RankPhase
end
