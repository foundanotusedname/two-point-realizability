import Std

namespace TP

/-- A law is used through its unnormalised integral. Only FiniteLaw values are
accepted as witnesses. Their syntax is a finite nonnegative sum of Dirac masses. -/
abbrev Law (α : Type) := (α → Int) → Int

inductive FiniteLaw {α : Type} : Law α → Prop where
  | atom (x : α) : FiniteLaw (fun f => f x)
  | add {u v : Law α} (hu : FiniteLaw u) (hv : FiniteLaw v) :
      FiniteLaw (fun f => u f + v f)
  | scale (z : Int) (hz : 0 ≤ z) {u : Law α} (hu : FiniteLaw u) :
      FiniteLaw (fun f => z * u f)

variable {α β : Type} {m : Law α}

theorem FiniteLaw.map (hm : FiniteLaw m) (g : α → β) :
    FiniteLaw (fun f : β → Int => m (fun x => f (g x))) := by
  induction hm with
  | atom x => exact .atom (g x)
  | add _ _ hu hv => exact .add hu hv
  | scale z h _ ih => exact .scale z h ih

theorem FiniteLaw.bind (hm : FiniteLaw m) (g : α → Law β) (hg : ∀ x, FiniteLaw (g x)) :
    FiniteLaw (fun f => m (fun x => g x f)) := by
  induction hm with
  | atom x => exact hg x
  | add _ _ hu hv => exact .add hu hv
  | scale z h _ ih => exact .scale z h ih

def mass (u : Law α) := u (fun _ => 1)

theorem FiniteLaw.mul (hm : FiniteLaw m) (z : Int) (f : α → Int) :
    m (fun x => z * f x) = z * m f := by
  induction hm with
  | atom _ => rfl
  | add _ _ hu hv => simp only [hu, hv, Int.mul_add]
  | scale a _ _ ih => simp only [ih, Int.mul_left_comm]

theorem FiniteLaw.plus (hm : FiniteLaw m) (f g : α → Int) :
    m (fun x => f x + g x) = m f + m g := by
  induction hm with
  | atom _ => rfl
  | add _ _ hu hv => simp only [hu,hv]; omega
  | scale a _ _ ih => simp only [ih, Int.mul_add]

theorem FiniteLaw.mono (hm : FiniteLaw m) (f g : α → Int) (h : ∀ x, f x ≤ g x) :
    m f ≤ m g := by
  induction hm with
  | atom x => exact h x
  | add _ _ hu hv => exact Int.add_le_add hu hv
  | scale _ ha _ ih => exact Int.mul_le_mul_of_nonneg_left ih ha

theorem FiniteLaw.const (hm : FiniteLaw m) (z : Int) :
    m (fun _ => z) = z * mass m := by
  simpa only [Int.mul_one, mass] using hm.mul z (fun _ => 1)

/-- Each fraction is (numerator, positive denominator), not necessarily reduced. -/
abbrev Kernel (ι : Type) := ι → ι → Int × Int
def bit (x : Bool) : Int := if x then 1 else 0
def event {ι : Type} (i j : ι) (x : ι → Bool) := bit (x i) * bit (x j)
def RealizableOn (W : Type) (S : Kernel W) : Prop :=
  ∃ m : Law (W → Bool), FiniteLaw m ∧ 0 < mass m ∧
    ∀ i j, 0 < (S i j).2 ∧ (S i j).2 * m (event i j) = mass m * (S i j).1

theorem pullback {S : Kernel α} (h : RealizableOn α S) (c : β → α) :
    RealizableOn β (fun i j => S (c i) (c j)) := by
  obtain ⟨m,hm,hp,he⟩ := h
  exact ⟨_, hm.map (fun x i => x (c i)), hp, fun i j => he (c i) (c j)⟩

theorem twice (x : Int) : 2*x = x+x := by omega
theorem four (x : Int) : 4*x = x+x+(x+x) := by omega
macro "ipoly" : tactic => `(tactic|
  (simp only [twice, four, Int.pow_zero, Int.pow_succ, Int.mul_sub, Int.sub_mul,
    Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.zero_mul,
    Int.mul_zero, Int.mul_one, Int.one_mul, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm] at * <;> omega))

end TP
