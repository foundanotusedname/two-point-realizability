import Pilot.Paper2Full.WordLimit
import Pilot.Paper2Full.PairExclusion

/-! Finite-volume binary Gibbs laws. A product of one test per edge can
pick out each individual interior word. The right-hand r+1 prescribed
spins are included with their weights, so all interactions crossing the
cut are counted. Exterior-only weights are constant under conditioning. -/
open MeasureTheory Finset Filter Topology
noncomputable section
namespace Paper2.Lattice.Interval
variable {r : ℕ}
abbrev Config := ℤ → Bool
abbrev Weight (r : ℕ) := Word (r+1) → Bool → ℝ

def block (r : ℕ) (t : ℤ) (ω : Config) : Word (r+1) := fun i => ω (t - r + i.val)

def translate (t : ℤ) (ω : Config) : Config := fun i => ω (t+i)

def stationary (μ : Measure Config) := ∀ t, MeasurePreserving (translate t) μ μ

def outside (t : ℤ) (n : ℕ) (E : Set Config) :=
  MeasurableSet E ∧ ∀ ω ω' : Config, (∀ i : ℤ, i ≤ t ∨ t+n < i → ω i = ω' i) →
    (ω ∈ E ↔ ω' ∈ E)

def payoff : List (Weight r) → ℤ → Config → ℝ
  | [], _, _ => 1
  | f :: l, t, ω => f (block r t ω) (ω (t+1)) * payoff l (t+1) ω

def part (a : Weight r) : List (Weight r) → (Word (r+1) → ℝ) → Word (r+1) → ℝ
  | [], g => g
  | f :: l, g => step (fun w b => a w b * f w b) (part a l g)

def terminal (v w : Word (r+1)) : ℝ := if w = v then 1 else 0

def boundary (r : ℕ) (t : ℤ) (n : ℕ) (x v : Word (r+1)) :=
  {ω : Config | block r t ω = x ∧ block r (t+n+(r+1:ℕ)) ω = v}

/-- The conditional law on (t,t+n], tested against every product of local
functions, on every exterior event refined by the two boundary words.
For the all-one test the identity also prohibits zero normalizers on
positive-mass boundary events. -/
def DLR (μ : Measure Config) (a : Weight r) : Prop :=
  ∀ (t : ℤ) (l : List (Weight r)), l ≠ [] → ∀ E, outside t l.length E →
    ∀ x v : Word (r+1),
    let C := E ∩ boundary r t l.length x v
    (∫ ω in C, payoff l t ω ∂μ) = μ.real C *
      (part a l ((step a)^[r+1] (terminal v)) x /
       ((step a)^[l.length+(r+1)] (terminal v)) x)

def pairWeight (u : Bool → ℝ) (J : Fin (r+1) → Bool → Bool → ℝ) : Weight r :=
  fun w b => u b * ∏ i, J i (w i) b

def pairLaw (μ : Measure Config) (r : ℕ) := stationary μ ∧
  ∃ (u : Bool → ℝ) (J : Fin (r+1) → Bool → Bool → ℝ),
    (∀ b, 0 ≤ u b) ∧ (∀ i a b, 0 ≤ J i a b) ∧ DLR μ (pairWeight u J)

theorem block_measurable (r : ℕ) (t : ℤ) : Measurable (block r t) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

theorem block_end (r : ℕ) (t : ℤ) (ω : Config) : block r t ω (Fin.last r) = ω t := by
  simp [block]

theorem block_next (r : ℕ) (t : ℤ) (ω : Config) :
    block r (t+1) ω = advance (block r t ω) (ω (t+1)) := by
  ext i
  cases i using Fin.lastCases with
  | last => rw [block_end]; simp [advance,back]
  | cast j =>
    unfold advance back
    rw [Fin.snoc_castSucc]
    change ω _ = block r t ω j.succ
    simp only [block,Fin.coe_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    congr 1
    ring

theorem boundary_measurable (t : ℤ) (n : ℕ) (x v : Word (r+1)) :
    MeasurableSet (boundary r t n x v) :=
  (measurableSet_eq_fun (block_measurable _ _) measurable_const).inter
    (measurableSet_eq_fun (block_measurable _ _) measurable_const)

theorem outside_univ (t : ℤ) (n : ℕ) : outside t n Set.univ :=
  ⟨MeasurableSet.univ,fun _ _ _ => Iff.rfl⟩

theorem part_ones (a : Weight r) (n : ℕ) (g : Word (r+1) → ℝ) :
    part a (List.replicate n 1) g = (step a)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,part,ih,Function.iterate_succ_apply']

theorem payoff_ones (n : ℕ) (t : ℤ) (ω : Config) :
    payoff (r := r) (List.replicate n 1) t ω = 1 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,payoff,ih]

def probe (k n : ℕ) (f : Word (r+1) → ℝ) : List (Weight r) :=
  List.replicate k (1 : Weight r) ++ (fun w (_ : Bool) => f w) :: List.replicate n (1 : Weight r)

theorem probe_len (k n : ℕ) (f : Word (r+1) → ℝ) : (probe k n f).length = k+(n+1) := by
  simp [probe]

theorem probe_payoff (k n : ℕ) (f : Word (r+1) → ℝ) (t : ℤ) (ω : Config) :
    payoff (probe k n f) t ω = f (block r (t+k) ω) := by
  induction k generalizing t with
  | zero => simp [probe,payoff,payoff_ones]
  | succ k ih =>
    rw [show probe (k+1) n f = 1 :: probe k n f by simp [probe,List.replicate_succ],payoff,ih]
    simp [show t+1+(k:ℤ) = t+↑(k+1) by omega]

theorem probe_part (a : Weight r) (k n : ℕ) (f g : Word (r+1) → ℝ) :
    part a (probe k n f) g = (step a)^[k] (fun w => f w * ((step a)^[n+1] g) w) := by
  induction k with
  | zero =>
    funext w
    simp only [probe,List.replicate_zero,List.nil_append,part,part_ones,
      Function.iterate_zero_apply,Function.iterate_succ_apply']
    change a w false * f w * _ + a w true * f w * _ = f w * (a w false * _ + a w true * _)
    ring
  | succ k ih =>
    rw [show probe (k+1) n f = 1 :: probe k n f by simp [probe,List.replicate_succ],part,ih]
    simp only [Pi.one_apply,mul_one,Function.iterate_succ_apply' (step a) k]

variable {a q : Weight r} {d : ℝ} {v : Word (r+1) → ℝ}

theorem part_append (a : Weight r) (l l' : List (Weight r)) (g : Word (r+1) → ℝ) :
    part a (l ++ l') g = part a l (part a l' g) := by
  induction l with
  | nil => rfl
  | cons f l ih => rw [List.cons_append,part,ih,part]

theorem change_weight (hd : 0 < d) (hv : ∀ w, 0 < v w)
    (hq : ∀ w b, q w b = a w b * v (advance w b) / (d * v w))
    (l : List (Weight r)) (z x : Word (r+1)) :
    part q l (terminal z) x = part a l (terminal z) x * v z / (d^l.length * v x) := by
  induction l generalizing x with
  | nil =>
    by_cases h : x = z
    · subst x
      simp [part,terminal,(hv z).ne']
    · simp [part,terminal,h]
  | cons f l ih =>
    simp only [part,List.length_cons,step,binaryTransfer,LinearMap.coe_mk,AddHom.coe_mk,hq,ih]
    have hx := hv x
    have hf := hv (advance x false)
    have ht := hv (advance x true)
    rw [pow_succ]
    field_simp
    ring

theorem normalize_DLR {μ : Measure Config} (h : DLR μ a) (hd : 0 < d) (hv : ∀ w, 0 < v w)
    (hq : ∀ w b, q w b = a w b * v (advance w b) / (d * v w)) : DLR μ q := by
  intro t l hl E he x z
  dsimp only
  rw [h t l hl E he x z]
  congr 1
  have u := change_weight hd hv hq (l ++ List.replicate (r+1) 1) z x
  have b := change_weight hd hv hq (List.replicate (l.length+(r+1)) 1) z x
  simp only [part_append,part_ones,List.length_append,List.length_replicate] at u b
  rw [u,b,div_div_div_cancel_right₀ (mul_pos (pow_pos hd _) (hv x)).ne',
    mul_div_mul_right _ _ (hv z).ne']

theorem conditional_probe {μ : Measure Config} (h : DLR μ q)
    (k n : ℕ) (f : Word (r+1) → ℝ) (x z : Word (r+1)) :
    (∫ ω in boundary r 0 (k+(n+1)) x z, f (block r k ω) ∂μ) =
      μ.real (boundary r 0 (k+(n+1)) x z) *
      (((step q)^[k] (fun w => f w * ((step q)^[n+1+(r+1)] (terminal z)) w)) x /
        ((step q)^[k+(n+1+(r+1))] (terminal z)) x) := by
  have hn : probe k n f ≠ [] := by
    intro he
    have ht := probe_len k n f
    rw [he,List.length_nil] at ht
    omega
  have hb := h 0 (probe k n f) hn Set.univ (outside_univ _ _) x z
  simp only [Set.univ_inter,probe_len,probe_payoff,zero_add,probe_part,
    ← Function.iterate_add_apply,add_assoc] at hb ⊢
  exact hb

/-- With one spin excluded, the constant configuration gives an actual
infinite-volume stationary solution, including every exterior event. -/
def frozen : Config := fun _ => true

def lockWeight (r : ℕ) : Weight r := fun _ b => if b then 1 else 0

theorem frozen_next (r : ℕ) : advance (block r 0 frozen) true = block r 0 frozen := by
  exact (block_next r 0 frozen).symm

theorem frozen_part (l : List (Weight r)) (g : Word (r+1) → ℝ) (t : ℤ) :
    part (lockWeight r) l g (block r 0 frozen) = payoff l t frozen * g (block r 0 frozen) := by
  induction l generalizing t with
  | nil => simp [part,payoff]
  | cons f l ih =>
    rw [part,payoff]
    change 0 * f _ false * _ + 1 * f (block r 0 frozen) true * part (lockWeight r) l g
      (advance (block r 0 frozen) true) = f (block r 0 frozen) true * payoff l (t+1) frozen * _
    rw [frozen_next,ih (t+1),zero_mul,zero_mul,zero_add,one_mul,mul_assoc]

theorem frozen_DLR (r : ℕ) : DLR (Measure.dirac frozen) (lockWeight r) := by
  intro t l hl E he x z
  let C := E ∩ boundary r t l.length x z
  have hc : MeasurableSet C := he.1.inter (boundary_measurable _ _ _ _)
  dsimp only
  by_cases hm : frozen ∈ C
  · have hx : block r 0 frozen = x := hm.2.1
    have hz : block r 0 frozen = z := hm.2.2
    subst x z
    have hh (m : ℕ) : ((step (lockWeight r))^[m] (terminal (block r 0 frozen))) (block r 0 frozen) = 1 := by
      rw [← part_ones,frozen_part _ _ 0,payoff_ones]
      simp [terminal]
    rw [frozen_part l _ t,hh,hh,← integral_indicator hc,integral_dirac,Set.indicator_of_mem hm]
    rw [measureReal_def,Measure.dirac_apply' _ hc,Set.indicator_of_mem hm]
    simp
  · rw [← integral_indicator hc,integral_dirac,Set.indicator_of_not_mem hm]
    rw [measureReal_def,Measure.dirac_apply' _ hc,Set.indicator_of_not_mem hm]
    simp

theorem frozen_pairLaw (r : ℕ) : pairLaw (Measure.dirac frozen) r := by
  refine ⟨fun t => ⟨measurable_pi_lambda _ (fun _ => measurable_pi_apply _),?_⟩,
    fun b => if b then 1 else 0, fun _ _ _ => 1,?_,fun _ _ _ => zero_le_one,?_⟩
  · have ht : Measurable (translate t) := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
    rw [Measure.map_dirac ht]
    rfl
  · intro b
    cases b <;> norm_num
  · have he : pairWeight (fun b => if b then 1 else 0) (fun (_ : Fin (r+1)) _ _ => 1) = lockWeight r := by
      funext w b
      simp [pairWeight,lockWeight]
    rw [he]
    exact frozen_DLR r

#print axioms block_measurable
#print axioms block_end
#print axioms block_next
#print axioms boundary_measurable
#print axioms outside_univ
#print axioms part_ones
#print axioms payoff_ones
#print axioms probe_len
#print axioms probe_payoff
#print axioms probe_part
#print axioms part_append
#print axioms change_weight
#print axioms normalize_DLR
#print axioms conditional_probe
#print axioms frozen_next
#print axioms frozen_part
#print axioms frozen_DLR
#print axioms frozen_pairLaw
end Paper2.Lattice.Interval
end
