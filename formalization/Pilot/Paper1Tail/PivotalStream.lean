import Pilot.Paper1Tail.PivotalLocal
import Pilot.Paper1Tail.PivotalRead
import Pilot.Paper1Tail.PivotalFresh
import Pilot.Paper1Tail.PivotalMoments
import Pilot.Paper1Full.TorusCoupling

/-! A single iid label at each site supplies the entire sequence of stages. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation Paper1Full.RiskSummability
open Paper1Phase.FluxReal
noncomputable section
namespace Paper1Tail.Pivotal
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {d : ℕ}

def scale (k : ℕ) := 2^(k+1)
theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

abbrev Layer (d k : ℕ) := ℝ × Tape d (scale k)
abbrev Label (d : ℕ) := (k : ℕ) → Layer d k
abbrev Field (d : ℕ) := Grid d → Label d
abbrev layerLaw (d k : ℕ) : Measure (Layer d k) :=
  uniform.prod (tape (Fintype.card (cube d (scale k))))
abbrev siteLaw (d : ℕ) := Measure.infinitePi (layerLaw d)
abbrev source (d : ℕ) := iid (siteLaw d) (Grid d)

def marks (ω : Field d) (k : ℕ) (x : Grid d) := (ω x k).1
def coins (ω : Field d) (k : ℕ) (x : Grid d) := (ω x k).2

def loads (φ : ℝ) (ω : Field d) : ℕ → Grid d → ℝ
  | 0 => fun _ => φ
  | k+1 => stage (scale_pos k) (marks ω k) (loads φ ω k) (coins ω k)

theorem marks_measurable (k : ℕ) : Measurable (fun ω : Field d => marks ω k) :=
  measurable_pi_lambda _ fun x => ((measurable_pi_apply k).comp (measurable_pi_apply x)).fst

theorem coins_measurable (k : ℕ) : Measurable (fun ω : Field d => coins ω k) :=
  measurable_pi_lambda _ fun x => ((measurable_pi_apply k).comp (measurable_pi_apply x)).snd

theorem loads_measurable (φ : ℝ) (k : ℕ) : Measurable (fun ω : Field d => loads φ ω k) := by
  induction k with
  | zero => simp only [loads]; exact measurable_const
  | succ k ih =>
    simp only [loads]
    exact stage_measurable _ (marks_measurable k) ih (coins_measurable k)

theorem loads_range {φ : ℝ} (hφ : 0 ≤ φ ∧ φ ≤ 1) (ω : Field d) (k : ℕ) (x : Grid d) :
    0 ≤ loads φ ω k x ∧ loads φ ω k x ≤ 1 := by
  induction k generalizing x with
  | zero => exact hφ
  | succ k ih => exact stage_range (scale_pos k) (marks ω k) ih (coins ω k) x

theorem loads_shift (φ : ℝ) (ω : Field d) (k : ℕ) (x b : Grid d) :
    loads φ ω k (b+x) = loads φ (shift b ω) k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have he : shift b (loads φ ω k) = loads φ (shift b ω) k := funext ih
    rw [loads,stage_shift,he]
    rfl

theorem loads_frozen {φ : ℝ} (hφ : 0 ≤ φ ∧ φ ≤ 1) (ω : Field d) {k m : ℕ} (h : k ≤ m)
    (x : Grid d) (hx : binary (loads φ ω k x)) : loads φ ω m x = loads φ ω k x := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    have hb : binary (loads φ ω n x) := ih.symm ▸ hx
    exact (stage_frozen (scale_pos n) (marks ω n) (loads_range hφ ω n) (coins ω n) x hb).trans ih

theorem loads_past (φ : ℝ) (ω : Field d) (n : ℕ) (u : Grid d → Layer d n) {k : ℕ} (hk : k ≤ n) :
    loads φ (refreshField n (ω,u)) k = loads φ ω k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hne : k ≠ n := by omega
    have he (x : Grid d) : refreshField n (ω,u) x k = ω x k := Function.update_of_ne hne _ _
    have hw : marks (refreshField n (ω,u)) k = marks ω k := funext fun x => congrArg Prod.fst (he x)
    have ht : coins (refreshField n (ω,u)) k = coins ω k := funext fun x => congrArg Prod.snd (he x)
    rw [loads,loads,hw,ht,ih (by omega)]

theorem loads_local (φ : ℝ) (ω ω' : Field d) (k : ℕ) (x : Grid d)
    (h : ∀ u ∈ box d (4*2^k), ω (x+u) = ω' (x+u)) : loads φ ω k x = loads φ ω' k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have ha : 2*scale k ≤ 4*2^(k+1) := by unfold scale; omega
    have hb : scale k ≤ 4*2^(k+1) := by omega
    have hc : scale k + 4*2^k ≤ 4*2^(k+1) := by unfold scale;rw [pow_succ];omega
    simp only [loads]
    apply stage_local
    · intro u hu
      rw [marks,marks,h _ (box_mono ha hu)]
    · intro u hu
      apply ih
      intro v hv
      rw [add_assoc]
      exact h _ (box_mono hc (Paper1Full.TorusCoupling.box_add hu hv))
    · intro u hu
      rw [coins,coins,h _ (box_mono hb hu)]

#print axioms scale_pos
#print axioms marks_measurable
#print axioms coins_measurable
#print axioms loads_measurable
#print axioms loads_range
#print axioms loads_shift
#print axioms loads_frozen
#print axioms loads_past
#print axioms loads_local
end Paper1Tail.Pivotal
end
