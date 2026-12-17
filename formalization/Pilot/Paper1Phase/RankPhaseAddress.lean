import Pilot.Paper1Closure.WindowPairs

/-! A concrete partition of a side-n cube into length-m axial blocks. -/
open Finset Paper1.Boxes Paper1Full.Resampling Paper1.Closure
open scoped Classical
noncomputable section
namespace Paper1.RankPhase
variable {d m n : ℕ} {i : Fin d}

def addr (i : Fin d) (m : ℕ) (x : Site d n) (j : Fin d) : ℕ :=
  if j = i then (x j).val / m else (x j).val

abbrev Label (i : Fin d) (m n : ℕ) := ↥(Set.range (addr (n:=n) i m))

def label (i : Fin d) (m : ℕ) (x : Site d n) : Label i m n := ⟨addr i m x,x,rfl⟩

theorem label_eq {x y : Site d n} : label i m x = label i m y ↔
    ((x i).val / m = (y i).val / m ∧ ∀ j, j ≠ i → x j = y j) := by
  constructor
  · intro h
    have he : addr i m x = addr i m y := congrArg Subtype.val h
    exact ⟨by simpa [addr] using congrFun he i, fun j hj =>
      Fin.ext (by simpa [addr,hj] using congrFun he j)⟩
  · rintro ⟨he,hs⟩
    apply Subtype.ext
    change addr i m x = addr i m y
    funext j
    by_cases e : j = i
    · subst j; simpa [addr] using he
    · simp [addr,e,hs j e]

def digit (i : Fin d) (hm : 0 < m) (x : Site d n) : Fin m :=
  ⟨(x i).val % m,Nat.mod_lt _ hm⟩

theorem split_injective (i : Fin d) (hm : 0 < m) :
    Function.Injective (fun x : Site d n => (label i m x,digit i hm x)) := by
  intro x y he
  obtain ⟨ha,hb⟩ := label_eq.mp (congrArg Prod.fst he)
  have hc : (x i).val % m = (y i).val % m := congrArg (fun p => p.2.val) he
  funext j
  by_cases e : j = i
  · subst j
    apply Fin.ext
    exact (Nat.mod_add_div (x i).val m).symm.trans (by rw [ha,hc,Nat.mod_add_div])
  exact hb j e

theorem split_surjective (i : Fin d) (hm : 0 < m) (hn : m ∣ n) :
    Function.Surjective (fun x : Site d n => (label i m x,digit i hm x)) := by
  rintro ⟨⟨_,⟨x,rfl⟩⟩,a⟩
  have hx : (x i).val / m < n / m := by
    obtain ⟨l,hl⟩ := hn
    have hl' : n/m = l := by rw [hl,Nat.mul_div_cancel_left _ hm]
    rw [hl',Nat.div_lt_iff_lt_mul hm,mul_comm,← hl]
    exact (x i).isLt
  let z := a.val + m * ((x i).val / m)
  have hz : z < n := calc
    z < m + m * ((x i).val / m) := Nat.add_lt_add_right a.isLt _
    _ = m * ((x i).val / m + 1) := by rw [Nat.mul_add,mul_one,add_comm]
    _ ≤ m * (n/m) := Nat.mul_le_mul_left m hx
    _ = n := Nat.mul_div_cancel' hn
  let y : Site d n := Function.update x i ⟨z,hz⟩
  have hi : (y i).val = z := by simp [y]
  refine ⟨y,Prod.ext ?_ ?_⟩
  · change label i m y = label i m x
    rw [label_eq]
    constructor
    · rw [hi]
      unfold z
      rw [Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt a.isLt,zero_add]
    · intro j hj
      simp [y,hj]
  · change digit i hm y = a
    apply Fin.ext
    change (y i).val % m = a.val
    rw [hi]
    simp [z,Nat.mod_eq_of_lt a.isLt]

def splitSite (i : Fin d) (hm : 0 < m) (hn : m ∣ n) :
    Site d n ≃ Label i m n × Fin m :=
  Equiv.ofBijective (fun x => (label i m x,digit i hm x))
    ⟨split_injective i hm,split_surjective i hm hn⟩

theorem split_card (i : Fin d) (hm : 0 < m) (hn : m ∣ n) :
    Fintype.card (Label i m n) * m = n^d := by
  simpa [Site,Fintype.card_fun] using (Fintype.card_congr (splitSite i hm hn)).symm

theorem fiber_count (i : Fin d) (hm : 0 < m) (hn : m ∣ n) (y : Label i m n) :
    (univ.filter fun x => label i m x = y).card = m := by
  let e := splitSite i hm hn
  have he : (∑ x : Site d n, if label i m x = y then 1 else 0 : ℕ) =
      ∑ p : Label i m n × Fin m, if p.1 = y then 1 else 0 :=
    e.sum_comp (fun p => if p.1 = y then (1:ℕ) else 0)
  rw [Fintype.sum_prod_type] at he
  have heq : (∑ p : Label i m n, ∑ _ : Fin m, if p = y then 1 else 0 : ℕ) = m := by
    rw [sum_eq_single y]
    · simp
    · intro z _ h; simp [h]
    · simp
  simpa [← sum_filter] using he.trans heq

#print axioms label_eq
#print axioms split_injective
#print axioms split_surjective
#print axioms split_card
#print axioms fiber_count
end Paper1.RankPhase
end
