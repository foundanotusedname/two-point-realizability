import Pilot.Paper2Full.WordLimit

/-! At the endpoint, a word with unit imbalance on every odd interval
belongs to one of the two dimer phases. The alternating continuation has
positive comparison mass and preserves dimer support. -/
open Finset
noncomputable section
namespace Paper2.Lattice
variable {r : ℕ}

def wordSpin (w : Word (r+1)) (i : ℕ) : ℝ :=
  if h : i < r+1 then spin (w ⟨i,h⟩) else 0

theorem weight_one_nonneg (q : Bool) (w : Word (r+1)) : 0 ≤ weight 1 r q w := by
  induction r generalizing q with
  | zero => norm_num [weight]
  | succ r ih =>
    obtain ⟨v,b,rfl⟩ := back_onto w
    rw [weight_back]
    refine mul_nonneg (ih _ _) ?_
    cases q <;> cases b <;> cases h : v (Fin.last r) <;> norm_num [bond,spin]

theorem mixed_one_nonneg (e : Edge r) : 0 ≤ mixed 1 e :=
  div_nonneg (add_nonneg (weight_one_nonneg _ _) (weight_one_nonneg _ _)) (by norm_num)

theorem weight_tail_pos {w : Word (r+1+1)} {q : Bool} (h : 0 < weight 1 (r+1) q w) :
    0 < weight 1 r q (cut w) := by
  rw [← weight_front]
  have he : 0 < weight 1 (r+1) q (front (cut w) (w 0)) := by rw [front_cut]; exact h
  cases h0 : w 0
  · rw [h0] at he
    exact add_pos_of_nonneg_of_pos (weight_one_nonneg _ _) he
  · rw [h0] at he
    exact add_pos_of_pos_of_nonneg he (weight_one_nonneg _ _)

theorem positive_back_edge {w : Word (r+1)} {b q : Bool}
    (h : 0 < weight 1 (r+1) q (back w b)) :
    0 < mixed 1 (w,b) ∧ 0 < weight 1 r q (advance w b) := by
  constructor
  · unfold mixed phaseLaw
    apply div_pos _ (by norm_num)
    cases q
    · exact add_pos_of_nonneg_of_pos (weight_one_nonneg _ _) h
    · exact add_pos_of_pos_of_nonneg h (weight_one_nonneg _ _)
  · have he := weight_tail_pos h
    have hc : cut (back w b) = advance w b := by
      rw [← front_cut w,← front_back]
      simp [advance,cut,front,Fin.tail]
    rwa [hc] at he

theorem dimer_advance {w : Word (r+1)} {q : Bool} (h : 0 < weight 1 r q w) (b : Bool)
    (hb : q = true ∨ b = !(w (Fin.last r))) :
    0 < mixed 1 (w,b) ∧ 0 < weight 1 r (!q) (advance w b) := by
  apply positive_back_edge
  rw [weight_back,Bool.not_not]
  apply mul_pos h
  rcases hb with rfl | rfl
  · norm_num [bond]
  · cases q <;> cases w (Fin.last r) <;> norm_num [bond,spin]

theorem dimer_next {w : Word (r+1)} (h : ∃ q, 0 < weight 1 r q w) :
    0 < mixed 1 (w, !(w (Fin.last r))) ∧
    ∃ q, 0 < weight 1 r q (advance w (!(w (Fin.last r)))) := by
  obtain ⟨q,hq⟩ := h
  have hh := dimer_advance hq _ (Or.inr rfl)
  exact ⟨hh.1,!q,hh.2⟩

theorem parity_prefix (f : ℕ → ℝ) (N : ℕ)
    (h : ∀ i n : ℕ, i+n ≤ N → Odd n → (∑ j ∈ range n, f (i+j)) ^ 2 = 1) :
    ∃ e : ℕ, e ≤ 1 ∧ ∀ i : ℕ, i+2 ≤ N → i % 2 = e → f i + f (i+1) = 0 := by
  let S (i : ℕ) := ∑ j ∈ range i, f j
  have hdist (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) (hd : i % 2 ≠ j % 2) :
      (S j - S i)^2 = 1 := by
    have hodd : Odd (j-i) := ⟨(j-i)/2, by omega⟩
    have hs : S j = S i + ∑ a ∈ range (j-i), f (i+a) := by
      simpa only [Nat.add_sub_of_le hij] using (sum_range_add f i (j-i))
    rw [hs,add_sub_cancel_left]
    exact h i (j-i) (by omega) hodd
  have hcross (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) (hd : i % 2 ≠ j % 2) :
      (S j - S i)^2 = 1 := by
    rcases le_total i j with hle | hle
    · exact hdist i j hle hj hd
    · rw [sub_sq_comm]
      exact hdist j i hle hi (Ne.symm hd)
  have hstep (i : ℕ) : S (i+2) = S i + (f i + f (i+1)) := by
    simp only [S,sum_range_succ,add_assoc]
  by_cases hall : ∀ i : ℕ, i+2 ≤ N → i % 2 = 0 → f i + f (i+1) = 0
  · exact ⟨0,by decide,hall⟩
  push_neg at hall
  obtain ⟨a,ha,he,hd⟩ := hall
  have hne : S (a+2) - S a ≠ 0 := by rw [hstep,add_sub_cancel_left]; exact hd
  have hmid (j : ℕ) (hj : j ≤ N) (ho : j % 2 = 1) : 2*S j = S a + S (a+2) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (S (a+2) - S a) * (2*S j - (S a + S (a+2))) = 0 by
      nlinarith only [hcross a j (by omega) hj (by omega),hcross (a+2) j ha hj (by omega)])).resolve_left hne
  refine ⟨1,le_rfl,?_⟩
  intro i hi ho
  linarith only [hmid i (by omega) ho,hmid (i+2) hi (by omega),hstep i]

theorem wordSpin_init (w : Word (r+1+1)) {i : ℕ} (hi : i < r+1) :
    wordSpin (Fin.init w) i = wordSpin w i := by
  rw [wordSpin,wordSpin,dif_pos hi,dif_pos (by omega)]
  rfl

theorem phase_of_parity (w : Word (r+1)) (e : ℕ) (he : e ≤ 1)
    (h : ∀ i : ℕ, i+2 ≤ r+1 → i % 2 = e → wordSpin w i + wordSpin w (i+1) = 0) :
    0 < weight 1 r (decide (r % 2 ≠ e)) w := by
  induction r with
  | zero => norm_num [weight]
  | succ r ih =>
    have hp : (!decide ((r+1) % 2 ≠ e)) = decide (r % 2 ≠ e) := by
      by_cases hr : r % 2 = e
      · simp [hr,show (r+1) % 2 ≠ e by omega]
      · simp [hr,show (r+1) % 2 = e by omega]
    rw [weight,hp]
    apply mul_pos
    · apply ih
      intro i hi hi'
      rw [wordSpin_init w (by omega),wordSpin_init w (by omega)]
      exact h i (by omega) hi'
    · by_cases hr : r % 2 = e
      · have hpair := h r le_rfl hr
        have h1 : wordSpin w r = spin (Fin.init w (Fin.last r)) := by
          rw [wordSpin,dif_pos (by omega)]
          rfl
        have h2 : wordSpin w (r+1) = spin (w (Fin.last (r+1))) := by
          rw [wordSpin,dif_pos (by omega)]
          rfl
        rw [h1,h2] at hpair
        cases h3 : Fin.init w (Fin.last r) <;> cases h4 : w (Fin.last (r+1)) <;>
          simp only [h3,h4] at hpair <;> norm_num [spin,bond,show (r+1) % 2 ≠ e by omega] at hpair ⊢
      · norm_num [bond,show (r+1) % 2 = e by omega]

theorem dimer_of_odd (w : Word (r+1))
    (h : ∀ i n : ℕ, i+n ≤ r+1 → Odd n → (∑ j ∈ range n, wordSpin w (i+j)) ^ 2 = 1) :
    ∃ q, 0 < weight 1 r q w := by
  obtain ⟨e,he,hp⟩ := parity_prefix (wordSpin w) (r+1) h
  exact ⟨_,phase_of_parity w e he hp⟩

#print axioms weight_one_nonneg
#print axioms mixed_one_nonneg
#print axioms weight_tail_pos
#print axioms positive_back_edge
#print axioms dimer_advance
#print axioms dimer_next
#print axioms parity_prefix
#print axioms wordSpin_init
#print axioms phase_of_parity
#print axioms dimer_of_odd
end Paper2.Lattice
end
