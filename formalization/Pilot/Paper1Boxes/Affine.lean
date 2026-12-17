import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Paper 1, rational boxes. A displacement coefficient annihilating
all marginal-preserving four-point exchanges is constant off the diagonal. -/
namespace Paper1.Boxes
noncomputable section
variable {S : Type*} {a : S → S → ℝ}

def FourPoint (a : S → S → ℝ) : Prop :=
  ∀ i j s t, i ≠ j → i ≠ s → i ≠ t → j ≠ s → j ≠ t → s ≠ t →
    a i j + a s t = a i s + a j t

def score (a : S → S → ℝ) (i j s : S) := a i j + a i s - a j s

theorem score_swap (hs : ∀ i j, a i j = a j i) (i j s : S) :
    score a i j s = score a i s j := by
  unfold score
  rw [hs j s, add_comm (a i j)]

theorem score_last (hs : ∀ i j, a i j = a j i) (h : FourPoint a)
    {i j s t : S} (ij : i ≠ j) (is' : i ≠ s) (it : i ≠ t) (js : j ≠ s) (jt : j ≠ t) :
    score a i j s = score a i j t := by
  by_cases st : s = t
  · rw [st]
  have e := h i s t j is' it ij st js.symm jt.symm
  rw [hs t j,hs s j] at e
  unfold score
  linarith

theorem score_unique (hs : ∀ i j, a i j = a j i) (h : FourPoint a)
    {i j s t u : S} (ij : i ≠ j) (is' : i ≠ s) (js : j ≠ s)
    (it : i ≠ t) (iu : i ≠ u) (tu : t ≠ u) :
    score a i j s = score a i t u := by
  by_cases jt : j = t
  · subst t
    exact score_last hs h ij is' iu js tu
  calc
    _ = score a i j t := score_last hs h ij is' it js jt
    _ = score a i t j := score_swap hs i j t
    _ = score a i t u := score_last hs h it ij iu (Ne.symm jt) tu

theorem score_eq (hs : ∀ i j, a i j = a j i) (h : FourPoint a) {c : ℝ}
    (chain : ∀ i, ∃ m w, i ≠ m ∧ i ≠ w ∧ m ≠ w ∧ a i m = a m w ∧ a i w = c)
    {i j s : S} (ij : i ≠ j) (is' : i ≠ s) (js : j ≠ s) : score a i j s = c := by
  obtain ⟨m,w,im,iw,mw,e,f⟩ := chain i
  rw [score_unique hs h ij is' js im iw mw,score,e,f]
  ring

theorem constant_pair (hs : ∀ i j, a i j = a j i) (h : FourPoint a) {c : ℝ}
    (chain : ∀ i, ∃ m w, i ≠ m ∧ i ≠ w ∧ m ≠ w ∧ a i m = a m w ∧ a i w = c)
    {i j : S} (ij : i ≠ j) : a i j = c := by
  obtain ⟨m,w,im,iw,mw,_⟩ := chain i
  obtain ⟨s,is',js⟩ : ∃ s, i ≠ s ∧ j ≠ s := by
    by_cases jm : j = m
    · exact ⟨w,iw,jm.symm ▸ mw⟩
    · exact ⟨m,im,jm⟩
  have hi := score_eq hs h chain ij is' js
  have hj := score_eq hs h chain ij.symm js is'
  unfold score at hi hj
  rw [hs j i] at hj
  linarith

abbrev Site (d n : ℕ) := Fin d → Fin n
abbrev Disp (d : ℕ) := Fin d → ℤ
variable {d n : ℕ}

def diff (x y : Site d n) : Disp d := fun k => (y k : ℤ) - (x k : ℤ)
def step (i : Fin d) (v : ℤ) : Disp d := fun k => if k = i then v else 0

theorem diff_symm (x y : Site d n) : diff y x = -diff x y := by
  ext k
  simp [diff]

theorem shift_chain (hn : 4 ≤ n) (i : Fin d) (x : Site d n) :
    ∃ m w : Site d n, x ≠ m ∧ x ≠ w ∧ m ≠ w ∧ diff x m = diff m w ∧
      (diff x w = step i 2 ∨ diff x w = -step i 2) := by
  by_cases hx : (x i).val + 2 < n
  · let m : Site d n := Function.update x i ⟨(x i).val + 1,by omega⟩
    let w : Site d n := Function.update x i ⟨(x i).val + 2,hx⟩
    have em : (m i).val = (x i).val + 1 := by simp [m]
    have ew : (w i).val = (x i).val + 2 := by simp [w]
    refine ⟨m,w,?_,?_,?_,?_,Or.inl ?_⟩
    · intro h; rw [← h] at em; omega
    · intro h; rw [← h] at ew; omega
    · intro h; rw [← h] at ew; omega
    · ext k; by_cases hk : k = i
      · subst k; simp only [diff,em,ew]; omega
      · simp [diff,m,w,hk]
    · ext k; by_cases hk : k = i
      · subst k; simp only [diff,step,ew,if_true]; omega
      · simp [diff,m,w,step,hk]
  · let m : Site d n := Function.update x i ⟨(x i).val - 1,by omega⟩
    let w : Site d n := Function.update x i ⟨(x i).val - 2,by omega⟩
    have em : (m i).val = (x i).val - 1 := by simp [m]
    have ew : (w i).val = (x i).val - 2 := by simp [w]
    refine ⟨m,w,?_,?_,?_,?_,Or.inr ?_⟩
    · intro h; rw [← h] at em; omega
    · intro h; rw [← h] at ew; omega
    · intro h; rw [← h] at ew; omega
    · ext k; by_cases hk : k = i
      · subst k; simp only [diff,em,ew]; omega
      · simp [diff,m,w,hk]
    · ext k; by_cases hk : k = i
      · subst k; simp only [diff,step,ew,Pi.neg_apply,if_true]; omega
      · simp [diff,m,w,step,hk]

theorem displacement_constant (hd : 1 ≤ d) (hn : 4 ≤ n) (f : Disp d → ℝ)
    (he : ∀ z, f (-z) = f z) (h : FourPoint (fun x y : Site d n => f (diff x y))) :
    ∃ c : ℝ, ∀ x y : Site d n, x ≠ y → f (diff x y) = c := by
  let i : Fin d := ⟨0,hd⟩
  refine ⟨f (step i 2),?_⟩
  intro x y hxy
  refine constant_pair (a:=fun x y : Site d n => f (diff x y)) ?_ h ?_ hxy
  · intro v w
    change f (diff v w) = f (diff w v)
    rw [diff_symm v w,he]
  · intro v
    obtain ⟨m,w,vm,vw,mw,eq,hw⟩ := shift_chain hn i v
    refine ⟨m,w,vm,vw,mw,congrArg f eq,?_⟩
    change f (diff v w) = f (step i 2)
    rcases hw with e|e
    · rw [e]
    · rw [e,he]

open Finset
variable [DecidableEq S] [Fintype S]

def occ (i : S) (X : Finset S) : ℝ := if i ∈ X then 1 else 0

def avg (p g : Finset S → ℝ) : ℝ := ∑ X, p X * g X

def Legal (k : ℕ) (φ : ℝ) (p : Finset S → ℝ) : Prop :=
  (∀ X, 0 ≤ p X) ∧ (∀ X : Finset S, X.card ≠ k → p X = 0) ∧
  avg p (fun _ => 1) = 1 ∧ ∀ i, avg p (occ i) = φ

def atom (A X : Finset S) : ℝ := if A = X then 1 else 0

def perturb (p : Finset S → ℝ) (ε : ℝ) (A B C D : Finset S) (X : Finset S) : ℝ :=
  p X + ε * (atom A X + atom B X - atom C X - atom D X)

omit [Fintype S] in
theorem atom_range (A X : Finset S) : 0 ≤ atom A X ∧ atom A X ≤ 1 := by
  unfold atom
  split <;> simp

theorem perturb_avg (p g : Finset S → ℝ) (ε : ℝ) (A B C D : Finset S) :
    avg (perturb p ε A B C D) g = avg p g + ε * (g A + g B - g C - g D) := by
  have ha (U : Finset S) : ∑ X, atom U X * g X = g U := by simp [atom,ite_mul]
  unfold avg perturb
  simp only [add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,ha]

theorem exchange {k : ℕ} {φ : ℝ} {p : Finset S → ℝ} (hp : Legal k φ p)
    (hpos : ∀ X : Finset S, X.card = k → 0 < p X)
    {g : Finset S → ℝ} (hc : ∀ q, Legal k φ q → avg q g = avg p g)
    {A B C D : Finset S} (hA : A.card = k) (hB : B.card = k)
    (hC : C.card = k) (hD : D.card = k)
    (hbal : ∀ i, occ i A + occ i B = occ i C + occ i D) :
    g A + g B = g C + g D := by
  let ε := min (p C) (p D) / 2
  have hε : 0 < ε := half_pos (lt_min (hpos C hC) (hpos D hD))
  have hq : Legal k φ (perturb p ε A B C D) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro X
      unfold perturb
      have hpa := mul_nonneg hε.le (atom_range A X).1
      have hpb := mul_nonneg hε.le (atom_range B X).1
      have hpc : ε * atom C X ≤ p X / 2 := by
        by_cases hx : C = X
        · subst X; simp only [atom,if_true,mul_one]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        · simp only [atom,if_neg hx,mul_zero]; exact div_nonneg (hp.1 X) (by norm_num)
      have hpd : ε * atom D X ≤ p X / 2 := by
        by_cases hx : D = X
        · subst X; simp only [atom,if_true,mul_one]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        · simp only [atom,if_neg hx,mul_zero]; exact div_nonneg (hp.1 X) (by norm_num)
      linarith
    · intro X hx
      have hn (Y : Finset S) (hy : Y.card = k) : atom Y X = 0 := by
        unfold atom
        exact if_neg (fun h : Y = X => hx (h ▸ hy))
      simp [perturb,hp.2.1 X hx,hn A hA,hn B hB,hn C hC,hn D hD]
    · rw [perturb_avg,hp.2.2.1];ring
    · intro i
      rw [perturb_avg,hp.2.2.2 i,hbal];ring
  have he := hc _ hq
  rw [perturb_avg,add_eq_left] at he
  linarith [(mul_eq_zero.mp he).resolve_left hε.ne']

omit [Fintype S] in
theorem occ_insert (i x : S) (U : Finset S) (hx : x ∉ U) :
    occ i (insert x U) = occ i U + if i = x then 1 else 0 := by
  by_cases hi : i = x
  · subst i; simp [occ,hx]
  · simp [occ,hi]

omit [Fintype S] in
theorem occ_pair (i x y : S) (U : Finset S) (hx : x ∉ U) (hy : y ∉ U) (hxy : x ≠ y) :
    occ i (insert x (insert y U)) = occ i U + (if i = y then 1 else 0) + if i = x then 1 else 0 := by
  rw [occ_insert i x _ (by simp [hx,hxy]),occ_insert i y _ hy]

def energy (a : S → S → ℝ) (X : Finset S) := ∑ i ∈ X, ∑ j ∈ X, a i j

omit [Fintype S] in
theorem energy_insert (hs : ∀ i j, a i j = a j i) (X : Finset S) (x : S) (hx : x ∉ X) :
    energy a (insert x X) = energy a X + a x x + 2 * ∑ j ∈ X, a x j := by
  unfold energy
  simp only [sum_insert hx,sum_add_distrib]
  rw [show (∑ i ∈ X, a i x) = ∑ i ∈ X, a x i from sum_congr rfl fun i _ => hs i x]
  ring

omit [Fintype S] in
theorem energy_pair (hs : ∀ i j, a i j = a j i) (X : Finset S) (x y : S)
    (hx : x ∉ X) (hy : y ∉ X) (hxy : x ≠ y) :
    energy a (insert x (insert y X)) = energy a X + a x x + a y y + 2 * a x y +
    2 * (∑ j ∈ X, a x j) + 2 * (∑ j ∈ X, a y j) := by
  rw [energy_insert hs _ _ (by simp [hx,hxy]),energy_insert hs _ _ hy,sum_insert hy]
  ring

theorem four_from_law (hs : ∀ i j, a i j = a j i) {k : ℕ} {φ : ℝ} {p : Finset S → ℝ}
    (hk : 2 ≤ k) (hsize : k+2 ≤ Fintype.card S) (hp : Legal k φ p)
    (hpos : ∀ X : Finset S, X.card = k → 0 < p X)
    (hc : ∀ q, Legal k φ q → avg q (energy a) = avg p (energy a)) : FourPoint a := by
  intro i j s t ij is' it js jt st
  have hcard : ({i,j,s,t} : Finset S).card = 4 := by simp [ij,is',it,js,jt,st]
  have hroom : k-2 ≤ (univ \ ({i,j,s,t} : Finset S)).card := by
    rw [Finset.card_sdiff (subset_univ _),card_univ,hcard];omega
  obtain ⟨X,hX,hXC⟩ := Finset.exists_subset_card_eq hroom
  have hout (x : S) (h : x ∈ ({i,j,s,t} : Finset S)) : x ∉ X :=
    fun hx => (mem_sdiff.mp (hX hx)).2 h
  have hi := hout i (by simp)
  have hj := hout j (by simp)
  have hS := hout s (by simp)
  have ht := hout t (by simp)
  have hlen {x y : S} (hx : x ∉ X) (hy : y ∉ X) (hxy : x ≠ y) :
      (insert x (insert y X)).card = k := by
    rw [card_insert_of_not_mem (by simp [hx,hxy]),card_insert_of_not_mem hy,hXC];omega
  have hh := exchange hp hpos hc (hlen hi hj ij) (hlen hS ht st) (hlen hi hS is') (hlen hj ht jt)
    (by intro l; rw [occ_pair l i j X hi hj ij,occ_pair l s t X hS ht st,
      occ_pair l i s X hi hS is',occ_pair l j t X hj ht jt];ring)
  rw [energy_pair hs X i j hi hj ij,energy_pair hs X s t hS ht st,
      energy_pair hs X i s hi hS is',energy_pair hs X j t hj ht jt] at hh
  linarith

theorem law_displacement_constant (hd : 1 ≤ d) (hn : 4 ≤ n)
    {k : ℕ} (hk : 2 ≤ k) (hsize : k+2 ≤ n^d) {φ : ℝ} {p : Finset (Site d n) → ℝ}
    (hp : Legal k φ p) (hpos : ∀ X : Finset (Site d n), X.card = k → 0 < p X)
    (f : Disp d → ℝ) (he : ∀ z, f (-z) = f z)
    (hc : ∀ q : Finset (Site d n) → ℝ, Legal k φ q → avg q (energy (fun x y => f (diff x y))) =
      avg p (energy (fun x y => f (diff x y)))) :
    ∃ c : ℝ, ∀ x y : Site d n, x ≠ y → f (diff x y) = c := by
  apply displacement_constant hd hn f he
  refine four_from_law ?_ hk ?_ hp hpos hc
  · intro i j
    change f (diff i j) = f (diff j i)
    rw [diff_symm i j,he]
  · simpa [Site,Fintype.card_fun] using hsize

def uniform (k : ℕ) (X : Finset S) : ℝ :=
  if X.card = k then (Nat.choose (Fintype.card S) k : ℝ)⁻¹ else 0

omit [DecidableEq S] in
theorem uniform_positive {k : ℕ} (hk : k ≤ Fintype.card S) (X : Finset S)
    (hX : X.card = k) : 0 < uniform k X := by
  rw [uniform, if_pos hX]
  exact inv_pos.mpr (by exact_mod_cast Nat.choose_pos hk)

theorem uniform_legal {k : ℕ} (hk : k ≤ Fintype.card S) (hS : 0 < Fintype.card S) :
    Legal k (k / (Fintype.card S : ℝ)) (uniform k : Finset S → ℝ) := by
  let p : Finset S → ℝ := uniform k
  have hmass : avg p (fun _ => 1) = 1 := by
    have hfilter : univ.filter (fun X : Finset S => X.card = k) = univ.powersetCard k := by
      ext X; simp
    have hne : (Nat.choose (Fintype.card S) k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hk).ne'
    simp only [avg,p,uniform,mul_one,← sum_filter,hfilter,sum_const,card_powersetCard,
      card_univ,nsmul_eq_mul,mul_inv_cancel₀ hne]
  refine ⟨?_,?_,hmass,?_⟩
  · intro X; unfold uniform; split <;> positivity
  · intro X h; exact if_neg h
  intro i
  have heq (j : S) : avg p (occ i) = avg p (occ j) := by
    let e := Equiv.swap i j
    unfold avg
    refine Fintype.sum_equiv e.finsetCongr _ _ (fun X => ?_)
    have hmem : j ∈ e.finsetCongr X ↔ i ∈ X := by
      have he : e i = j := Equiv.swap_apply_left _ _
      rw [Equiv.finsetCongr_apply,Finset.mem_map]
      constructor
      · rintro ⟨x,hx,ex⟩
        have hx' : x = i := e.injective (ex.trans he.symm)
        exact hx' ▸ hx
      · intro hi; exact ⟨i,hi,he⟩
    change uniform k X * occ i X = uniform k (e.finsetCongr X) * occ j (e.finsetCongr X)
    have hc : (e.finsetCongr X).card = X.card := by simp [Equiv.finsetCongr_apply]
    simp only [uniform,occ,hmem,hc]
  have hsum (X : Finset S) : ∑ j : S, occ j X = (X.card : ℝ) := by
    have h : univ.filter (fun j => j ∈ X) = X := by ext; simp
    simp [occ,← sum_filter,h]
  change avg p (occ i) = _
  apply (eq_div_iff (by exact_mod_cast hS.ne' : (Fintype.card S : ℝ) ≠ 0)).mpr
  calc
    _ = ∑ _j : S, avg p (occ i) := by simp [mul_comm]
    _ = ∑ j : S, avg p (occ j) := sum_congr rfl fun j _ => heq j
    _ = ∑ X : Finset S, p X * X.card := by
      unfold avg
      rw [sum_comm]
      simp_rw [← mul_sum,hsum]
    _ = avg p (fun _ => 1) * k := by
      rw [avg,sum_mul]
      apply sum_congr rfl
      intro X _
      by_cases hc : X.card = k
      · rw [hc,mul_one]
      · simp [p,uniform,hc]
    _ = k := by rw [hmass,one_mul]

/-- All displacement functionals constant across fixed-count, fixed-marginal
box laws have a single off-diagonal coefficient. No law or swap is assumed. -/
theorem fixed_count_annihilator (hd : 1 ≤ d) (hn : 4 ≤ n)
    {k : ℕ} (hk : 2 ≤ k) (hsize : k+2 ≤ n^d)
    (f : Disp d → ℝ) (he : ∀ z, f (-z) = f z)
    (hc : ∀ p q : Finset (Site d n) → ℝ,
      Legal k ((k:ℝ)/(n:ℝ)^d) p → Legal k ((k:ℝ)/(n:ℝ)^d) q →
      avg p (energy (fun x y => f (diff x y))) = avg q (energy (fun x y => f (diff x y)))) :
    ∃ c : ℝ, ∀ x y : Site d n, x ≠ y → f (diff x y) = c := by
  have hcard : Fintype.card (Site d n) = n^d := by simp [Site,Fintype.card_fun]
  have hs : k ≤ Fintype.card (Site d n) := by omega
  have hp := uniform_legal hs (by omega)
  rw [hcard,Nat.cast_pow] at hp
  exact law_displacement_constant hd hn hk hsize hp (uniform_positive hs) f he
    (fun q hq => hc _ _ hq hp)

#print axioms uniform_positive
#print axioms uniform_legal
#print axioms fixed_count_annihilator

#print axioms energy_insert
#print axioms energy_pair
#print axioms four_from_law
#print axioms law_displacement_constant

#print axioms atom_range
#print axioms perturb_avg
#print axioms exchange
#print axioms occ_insert
#print axioms occ_pair

#print axioms score_swap
#print axioms score_last
#print axioms score_unique
#print axioms score_eq
#print axioms constant_pair
#print axioms diff_symm
#print axioms shift_chain
#print axioms displacement_constant
end
end Paper1.Boxes
