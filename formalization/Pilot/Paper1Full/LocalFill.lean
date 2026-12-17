import Pilot.Paper1Full.AnchorDensity
import Pilot.Paper1Full.CellRound
import Pilot.Paper1Full.CellTransport

/-! A single local rule for the infinite lattice and its finite quotients.
Each site finds its anchor and then checks every possible member of that cell.
The relative displacements determine the ranks used by the rounding rule. -/
open MeasureTheory Finset
open Paper1Full.Resampling Paper1Full.AnchorDensity Paper1Full.CellRound
noncomputable section
namespace Paper1Full.LocalFill
variable {d l : ℕ}

abbrev Window (d l : ℕ) := box d (2*l) → ℝ × ℝ

def behind (a : cube d l) : box d (2*l) :=
  ⟨-a.val,by
    rw [box_mem]
    intro i
    have ha := (cube_mem _ _).mp a.property i
    simp only [Pi.neg_apply]
    omega⟩

def nearby (a j k : cube d l) : box d (2*l) :=
  ⟨-a.val + j.val - k.val,by
    rw [box_mem]
    intro i
    have ha := (cube_mem _ _).mp a.property i
    have hj := (cube_mem _ _).mp j.property i
    have hk := (cube_mem _ _).mp k.property i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply]
    omega⟩

def home (hl : 0 < l) (x : Window d l) : cube d l :=
  displacement d hl (fun k => (x (behind k)).1)

def scan (hl : 0 < l) (x : Window d l) (a j : cube d l) : cube d l :=
  displacement d hl (fun k => (x (nearby a j k)).1)

def members (t : cube d l → cube d l) : Finset (cube d l) := univ.filter (fun j => t j = j)

def rule (φ : ℝ) (hl : 0 < l) (x : Window d l) : Bool :=
  fill φ (members (scan hl x (home hl x))) (home hl x) (x (behind (home hl x))).2

theorem select_meas {A B D E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace D] [MeasurableSpace E] [Countable D] [MeasurableSingletonClass D]
    {idx : A → D} {dataFn : A → B} (g : B → D → E)
    (hidx : Measurable idx) (hdata : Measurable dataFn) (hg : ∀ j, Measurable (fun b => g b j)) :
    Measurable (fun x => g (dataFn x) (idx x)) := by
  have h : Measurable (fun z : B × D => g z.1 z.2) := measurable_from_prod_countable hg
  exact h.comp (hdata.prodMk hidx)

set_option maxHeartbeats 1000000 in
theorem rule_meas (φ : ℝ) (hl : 0 < l) : Measurable (rule (d := d) φ hl) := by
  have hdisp : Measurable (displacement d hl) := (Classical.choose_spec (displacement_exists d hl)).1
  have hhome : Measurable (home (d := d) hl) :=
    hdisp.comp (measurable_pi_lambda _ (fun k => (measurable_pi_apply (behind k)).fst))
  have hscan (a : cube d l) : Measurable (fun x : Window d l => scan hl x a) := by
    apply measurable_pi_lambda
    intro j
    exact hdisp.comp (measurable_pi_lambda _ (fun k => (measurable_pi_apply (nearby a j k)).fst))
  refine select_meas (idx := home hl) (dataFn := fun x : Window d l => x)
    (fun x a => fill φ (members (scan hl x a)) a (x (behind a)).2) hhome measurable_id ?_
  intro a
  have hbit : Measurable (fun x : Window d l => (x (behind a)).2) :=
    (measurable_pi_apply (behind a)).snd
  exact select_meas (idx := fun x : Window d l => scan hl x a) (dataFn := fun x => (x (behind a)).2)
    (fun u t => fill φ (members t) a u) (hscan a) hbit (fun t => fill_meas φ (members t) a)

/-- An injective embedding of the single cell cube suffices.  No injectivity
is needed on the larger observation box. -/
theorem rule_map {I : Type} [AddCommGroup I] [DecidableEq I] (φ : ℝ) (hl : 0 < l)
    (m : Grid d →+ I) (he : Function.Injective (fun j : cube d l => m j.val))
    (i : I) (w u : I → ℝ) :
    let e : cube d l → I := fun j => m j.val
    let p := fun y : I => displacement d hl (fun k => w (y - e k))
    rule φ hl (fun j => (w (i + m j.val),u (i + m j.val))) =
      CellTransport.draw φ e p i (u (CellTransport.root e p i)) := by
  intro e p
  let x : Window d l := fun j => (w (i + m j.val),u (i + m j.val))
  have hbehind (a : cube d l) : i + m (behind a).val = i - e a := by
    simp only [behind,map_neg,sub_eq_add_neg,e]
  have hhome : home hl x = p i := by
    unfold home p
    congr 1
    funext k
    simp only [x,hbehind]
  let z := CellTransport.root e p i
  have hnear (j k : cube d l) : i + m (nearby (p i) j k).val = z + e j - e k := by
    simp only [nearby,map_sub,map_add,map_neg,z,CellTransport.root,e]
    abel
  have hscan (j : cube d l) : scan hl x (p i) j = p (z + e j) := by
    unfold scan
    change displacement d hl _ = displacement d hl (fun k => w (z + e j - e k))
    congr 1
    funext k
    simp only [x,hnear]
  have hmembers : members (scan hl x (p i)) = CellTransport.offsets e p z := by
    ext j
    simp only [members,CellTransport.offsets,mem_filter,mem_univ,true_and,hscan,
      CellTransport.root,sub_eq_iff_eq_add,add_right_inj]
    exact ⟨fun h => congrArg e h.symm,fun h => (he h).symm⟩
  change rule φ hl x = _
  rw [rule,hhome,hmembers]
  simp only [x,hbehind]
  rfl

theorem rule_torus (φ : ℝ) (hl : 0 < l) (n : ℕ → ℕ)
    (he : Function.Injective (fun j : cube d l => modMap n j.val))
    (i : Torus d n) (w u : Torus d n → ℝ) :
    let e : cube d l → Torus d n := fun j => modMap n j.val
    let p := fun y : Torus d n => displacement d hl (fun k => w (y - e k))
    rule φ hl (fun j => (w (torusWindow n i j),u (torusWindow n i j))) =
      CellTransport.draw φ e p i (u (CellTransport.root e p i)) :=
  rule_map φ hl (modMap n) he i w u

theorem rule_grid (φ : ℝ) (hl : 0 < l) (i : Grid d) (w u : Grid d → ℝ) :
    let e : cube d l → Grid d := fun j => j.val
    let p := fun y : Grid d => displacement d hl (fun k => w (y - e k))
    rule φ hl (fun j => (w (i + j.val),u (i + j.val))) =
      CellTransport.draw φ e p i (u (anchor hl i w)) :=
  rule_map φ hl (AddMonoidHom.id (Grid d)) (fun _ _ h => Subtype.ext h) i w u

#print axioms select_meas
#print axioms rule_meas
#print axioms rule_map
#print axioms rule_torus
#print axioms rule_grid
end Paper1Full.LocalFill
end
