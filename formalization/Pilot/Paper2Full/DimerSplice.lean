import Pilot.Paper2Full.WordLimit

/-! A finite support obstruction at s=1. Starting from any supported word,
append enough pairs of alternating signs to make both phases available.
One more positive spin is allowed. Repeating this operation three times
produces a positive odd path with imbalance three. -/
noncomputable section
namespace Paper2.Lattice.Splice
variable {r : ℕ}

def allowedWord (w : Word (r+1)) : Prop := ∃ q, 0 < weight 1 r q w

def lastBit (w : Word (r+1)) : Bool := w (Fin.last r)

def opp (w : Word (r+1)) : Word (r+1) := advance w (!lastBit w)

theorem last_new (w : Word (r+1)) (b : Bool) : lastBit (advance w b) = b := by
  unfold lastBit advance back
  rw [Fin.snoc_last]

theorem last_opp (w : Word (r+1)) : lastBit (opp w) = !lastBit w :=
  last_new _ _

theorem drop_iter (n : ℕ) (w : Word (r+1+1)) : cut (opp^[n] w) = opp^[n] (cut w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    unfold opp at *
    have hh (v : Word (r+1+1)) : lastBit (cut v) = lastBit v := rfl
    rw [cut_advance,← hh,ih]

theorem bond_opposite (q b : Bool) : 0 < bond 1 q b (!b) := by
  cases q <;> cases b <;> norm_num [bond,spin]

theorem wash (w : Word (r+1)) (m : ℕ) (hm : r ≤ m) (q : Bool) :
    0 < weight 1 r q (opp^[m] w) := by
  induction r generalizing m q with
  | zero => norm_num [weight]
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Function.iterate_succ_apply']
      change 0 < weight 1 (r+1) q (back (cut (opp^[m] w)) (!lastBit (opp^[m] w)))
      rw [weight_back]
      apply mul_pos
      · rw [drop_iter]
        exact ih (cut w) m (by omega) (!q)
      · exact bond_opposite q (lastBit (opp^[m] w))

theorem nonneg_weight (w : Word (r+1)) (q : Bool) : 0 ≤ weight 1 r q w := by
  induction r generalizing q with
  | zero => norm_num [weight]
  | succ r ih =>
    obtain ⟨u,b,rfl⟩ := back_onto w
    rw [weight_back]
    apply mul_nonneg (ih u (!q))
    cases q <;> cases b <;> cases h : u (Fin.last r) <;> norm_num [bond,spin]

theorem mixed_and_next {w : Word (r+1)} {q b : Bool}
    (hw : 0 < weight 1 r (!q) w) (hb : 0 < bond 1 q (lastBit w) b) :
    0 < mixed 1 (w,b) ∧ allowedWord (advance w b) := by
  have hwb : 0 < weight 1 (r+1) q (back w b) := by
    rw [weight_back]
    exact mul_pos hw hb
  constructor
  · unfold mixed phaseLaw
    apply div_pos _ (by norm_num)
    cases q
    · exact add_pos_of_nonneg_of_pos (nonneg_weight _ _) hwb
    · exact add_pos_of_pos_of_nonneg hwb (nonneg_weight _ _)
  · refine ⟨q,?_⟩
    have he : front (advance w b) (w 0) = back w b := by
      unfold advance
      rw [front_back,front_cut]
    rw [← he] at hwb
    rw [← weight_front]
    cases hx : w 0
    · rw [hx] at hwb
      exact add_pos_of_nonneg_of_pos (nonneg_weight _ _) hwb
    · rw [hx] at hwb
      exact add_pos_of_pos_of_nonneg hwb (nonneg_weight _ _)

theorem opposite_step {w : Word (r+1)} (hw : allowedWord w) :
    0 < mixed 1 (w,!lastBit w) ∧ allowedWord (opp w) := by
  obtain ⟨q,h⟩ := hw
  exact mixed_and_next (q := !q) (by simpa only [Bool.not_not] using h) (bond_opposite _ _)

theorem positive_after_wash (w : Word (r+1)) :
    0 < mixed 1 (opp^[r+r] w,true) ∧ allowedWord (advance (opp^[r+r] w) true) := by
  apply mixed_and_next (q := false) (wash _ _ (by omega) _)
  norm_num [bond]

variable {p : Word (r+1) → Bool → ℝ} {P : Word (r+1) → List Bool → Prop}

theorem lift_pairs (hs : ∀ e : Edge r, 0 < mixed 1 e → 0 < p e.1 e.2)
    (hc : ∀ w b l, 0 < p w b → P (advance w b) l → P w (b :: l))
    (k : ℕ) {w : Word (r+1)} (hw : allowedWord w) {l : List Bool} (hl : P (opp^[k+k] w) l) :
    ∃ t, P w t ∧ t.length = l.length + (k+k) ∧ (t.map spin).sum = (l.map spin).sum := by
  induction k generalizing w with
  | zero => exact ⟨l,hl,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨h₁,hw₁⟩ := opposite_step hw
    obtain ⟨h₂,hw₂⟩ := opposite_step hw₁
    rw [show k+1+(k+1) = k+k+1+1 by omega,Function.iterate_succ_apply,
      Function.iterate_succ_apply] at hl
    obtain ⟨t,ht,hlen,hsum⟩ := ih hw₂ hl
    refine ⟨(!lastBit w) :: (!lastBit (opp w)) :: t,
      hc _ _ _ (hs _ h₁) (hc _ _ _ (hs _ h₂) ht),?_,?_⟩
    · simp only [List.length_cons]
      omega
    · simp only [List.map_cons,List.sum_cons,last_opp,Bool.not_not,hsum]
      cases lastBit w <;> simp [spin]

theorem build_imbalance (hs : ∀ e : Edge r, 0 < mixed 1 e → 0 < p e.1 e.2)
    (hn : ∀ w, P w []) (hc : ∀ w b l, 0 < p w b → P (advance w b) l → P w (b :: l))
    (k : ℕ) {w : Word (r+1)} (hw : allowedWord w) :
    ∃ l, P w l ∧ l.length = k * (r+r+1) ∧ (l.map spin).sum = (k:ℝ) := by
  induction k generalizing w with
  | zero => exact ⟨[],hn w,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨hp,ha⟩ := positive_after_wash w
    obtain ⟨l,hl,hsize,hval⟩ := ih ha
    have h := hc _ _ _ (hs _ hp) hl
    obtain ⟨t,ht,hlen,hsum⟩ := lift_pairs hs hc r hw h
    refine ⟨t,ht,?_,?_⟩
    · rw [hlen,List.length_cons,hsize,Nat.succ_mul]
      omega
    · rw [hsum,List.map_cons,List.sum_cons,hval,Nat.cast_succ]
      change 1 + (k:ℝ) = k + 1
      ring

theorem splice_from_supported (hs : ∀ e : Edge r, 0 < mixed 1 e → 0 < p e.1 e.2)
    (hn : ∀ w, P w []) (hc : ∀ w b l, 0 < p w b → P (advance w b) l → P w (b :: l))
    {w : Word (r+1)} {q : Bool} (hw : 0 < weight 1 r q w) :
    ∃ l, P w l ∧ Odd l.length ∧ (l.map spin).sum = 3 := by
  obtain ⟨l,hl,hsize,hval⟩ := build_imbalance hs hn hc 3 (w := w) ⟨q,hw⟩
  exact ⟨l,hl,⟨3*r+1,by omega⟩,by norm_num at hval; exact hval⟩

def standard : (r : ℕ) → Bool → Word (r+1)
  | 0,b => fun _ => b
  | n+1,b => back (standard n (!b)) b

theorem standard_end (n : ℕ) (b : Bool) : lastBit (standard n b) = b := by
  cases n with
  | zero => rfl
  | succ n => simp [lastBit,standard,back]

theorem opp_clears (w : Word (r+1)) (m : ℕ) (hm : r ≤ m) :
    opp^[m] w = standard r (lastBit (opp^[m] w)) := by
  induction r generalizing m with
  | zero =>
    funext i
    have he : i = Fin.last 0 := by apply Fin.ext; simp only [Fin.val_last]; omega
    rw [he]
    rfl
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Function.iterate_succ_apply',last_opp,standard,Bool.not_not]
      change back (cut (opp^[m] w)) (!lastBit (opp^[m] w)) = _
      have he := ih (cut w) m (by omega)
      rw [← drop_iter] at he
      exact congrArg (fun v => back v (!lastBit (opp^[m] w))) he

theorem last_even (w : Word (r+1)) (k : ℕ) : lastBit (opp^[k+k] w) = lastBit w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+(k+1) = k+k+1+1 by omega,Function.iterate_succ_apply',
      Function.iterate_succ_apply',last_opp,last_opp,Bool.not_not,ih]

theorem standard_positive (n : ℕ) (q b : Bool) : 0 < weight 1 n q (standard n b) := by
  have h := wash (r := n) (fun _ => b) (n+n) (by omega) q
  rw [opp_clears _ _ (by omega),last_even] at h
  exact h

theorem reach_standard (hs : ∀ e : Edge r, 0 < mixed 1 e → 0 < p e.1 e.2)
    (hc : ∀ w b l, 0 < p w b → P (advance w b) l → P w (b :: l))
    {w : Word (r+1)} (hw : allowedWord w) {l : List Bool} (hl : P (standard r true) l) :
    ∃ t, P w t ∧ t.length ≤ l.length + (r+r+1) := by
  have aux (v : Word (r+1)) (hv : allowedWord v) (he : lastBit v = true) :
      ∃ t, P v t ∧ t.length = l.length + (r+r) := by
    have h : P (opp^[r+r] v) l := by
      rw [opp_clears _ _ (by omega),last_even,he]
      exact hl
    obtain ⟨t,ht,hlen,_⟩ := lift_pairs hs hc r hv h
    exact ⟨t,ht,hlen⟩
  cases he : lastBit w with
  | true =>
    obtain ⟨t,ht,hlen⟩ := aux w hw he
    exact ⟨t,ht,by omega⟩
  | false =>
    obtain ⟨hp,hv⟩ := opposite_step hw
    obtain ⟨t,ht,hlen⟩ := aux (opp w) hv (by rw [last_opp,he]; rfl)
    exact ⟨(!lastBit w) :: t,hc _ _ _ (hs _ hp) ht,by rw [List.length_cons]; omega⟩

theorem standard_splice (hs : ∀ e : Edge r, 0 < mixed 1 e → 0 < p e.1 e.2)
    (hn : ∀ w, P w []) (hc : ∀ w b l, 0 < p w b → P (advance w b) l → P w (b :: l)) :
    ∃ l, P (standard r true) l ∧ Odd l.length ∧ (l.map spin).sum = 3 :=
  splice_from_supported hs hn hc (standard_positive r true true)

#print axioms standard_end
#print axioms opp_clears
#print axioms last_even
#print axioms standard_positive
#print axioms reach_standard
#print axioms standard_splice
#print axioms last_new
#print axioms last_opp
#print axioms drop_iter
#print axioms bond_opposite
#print axioms wash
#print axioms nonneg_weight
#print axioms mixed_and_next
#print axioms opposite_step
#print axioms positive_after_wash
#print axioms lift_pairs
#print axioms build_imbalance
#print axioms splice_from_supported
end Paper2.Lattice.Splice
end
