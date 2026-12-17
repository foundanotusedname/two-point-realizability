import Pilot.Paper1Boxes.ArrowExtinct
import Pilot.Paper1Boxes.CellBalance
import Pilot.Paper1Boxes.FiniteRead

/-! The outgoing residue is defined on all inputs. On the probability-one
extinction event it is certified by finite exploration and has divergence one. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Boxes.Balance
  Paper1.Boxes.ShellGroups
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Arrow
set_option maxHeartbeats 1600000
variable {d q : ℕ} {u v x y : Grid d} {w : Grid d → Bool}

def flow (q : ℕ) (u v : Grid d) (w : Grid d → Bool) (x y : Grid d) : ZMod q :=
  (if y = x+u then (if w x then (ancestors u v w x : ZMod q) else 0) else 0) +
  (if y = x+v then (if w x then 0 else (ancestors u v w x : ZMod q)) else 0)

theorem divergence (q : ℕ) (hu : u ∈ square d 1) (hv : v ∈ square d 1)
    (hd : ∀ y, ¬ alive u v w y) : unitDivergence (flow q u v w) := by
  constructor
  · intro x y hn
    have h1 : y ≠ x+u := fun he => hn (by rw [he]; simpa using hu)
    have h2 : y ≠ x+v := fun he => hn (by rw [he]; simpa using hv)
    simp [flow,h1,h2]
  · intro x
    have h1 : x+u ∈ ball x (square d 1) := (ball_iff _ _ _).mpr (by simpa using hu)
    have h2 : x+v ∈ ball x (square d 1) := (ball_iff _ _ _).mpr (by simpa using hv)
    have h3 : x-u ∈ ball x (square d 1) := (ball_iff _ _ _).mpr (by simpa using square_neg hu)
    have h4 : x-v ∈ ball x (square d 1) := (ball_iff _ _ _).mpr (by simpa using square_neg hv)
    have he (z y : Grid d) : x = y+z ↔ y = x-z := by rw [eq_sub_iff_add_eq]; exact eq_comm
    rw [sum_sub_distrib]
    unfold flow
    rw [sum_add_distrib,sum_add_distrib]
    simp only [he u,he v,Finset.sum_ite_eq',h1,h2,h3,h4,ite_true]
    rw [recursion hd x]
    cases h : w x <;> cases ha : w (x-u) <;> cases hb : w (x-v) <;>
      simp [h,ha,hb]

theorem flow_shift (q : ℕ) (u v z : Grid d) (w : Grid d → Bool) (x y : Grid d) :
    flow q u v (translate z w) x y = flow q u v w (z+x) (z+y) := by
  simp only [flow,ancestors_shift,add_assoc,add_right_inj,translate]

theorem level_read (u v : Grid d) (n : ℕ) (x : Grid d) (w : Grid d → Bool) :
    Determined (fun w => level u v w n x) w := by
  induction n generalizing x with
  | zero => exact ⟨∅,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨S,hS⟩ := ih (x-u)
    obtain ⟨T,hT⟩ := ih (x-v)
    refine ⟨insert (x-u) (insert (x-v) (S ∪ T)),?_⟩
    intro w' h
    have ha := h (x-u) (by simp)
    have hb := h (x-v) (by simp)
    have hs := hS w' (fun i hi => h i (by simp [hi]))
    have ht := hT w' (fun i hi => h i (by simp [hi]))
    simp only [level,ha,hb,hs,ht]

theorem ancestors_read (hx : ¬ alive u v w x) : Determined (fun w => ancestors u v w x) w := by
  unfold alive at hx
  push_neg at hx
  obtain ⟨n,hn⟩ := hx
  choose s hs using fun m => level_read u v m x w
  refine ⟨(range (n+1)).biUnion s,?_⟩
  intro w' h
  have he (m : ℕ) (hm : m ≤ n) : level u v w m x = level u v w' m x :=
    hs m w' (fun j hj => h j (mem_biUnion.mpr ⟨m,mem_range.mpr (Nat.lt_succ_of_le hm),hj⟩))
  dsimp only
  rw [stable hn,stable ((he n le_rfl).symm.trans hn)]
  exact sum_congr rfl (fun m hm => he m (mem_range.mp hm).le)

theorem ancestors_meas (u v x : Grid d) : Measurable (fun w => ancestors u v w x) := by
  have hm (m : ℕ) : Measurable (fun w => partialCount u v w m x) :=
    Finset.measurable_sum _ (fun j _ => level_meas _ _ _ _)
  apply measurable_to_countable'
  intro a
  change MeasurableSet {w | ancestors u v w x = a}
  have he : {w | ancestors u v w x = a} = ({w | alive u v w x} ∩ {w | (0:ℕ) = a}) ∪
      ⋃ n, {w | level u v w n x = 0} ∩ {w | partialCount u v w n x = a} := by
    ext w
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_iUnion,Set.mem_setOf_eq]
    by_cases ha : alive u v w x
    · have hn : ¬ ∃ n, level u v w n x = 0 := not_exists.mpr ha
      rw [ancestors,dif_neg hn]
      exact ⟨fun h => Or.inl ⟨ha,h⟩,fun h => h.elim And.right (fun ⟨n,hh,_⟩ => (ha n hh).elim)⟩
    · unfold alive at ha
      push_neg at ha
      obtain ⟨n,hn⟩ := ha
      refine ⟨fun h => Or.inr ⟨n,hn,(stable hn).symm.trans h⟩,?_⟩
      rintro (⟨h,_⟩|⟨m,h1,h2⟩)
      · exact (h n hn).elim
      · exact (stable h1).trans h2
  rw [he]
  exact ((alive_meas u v x).inter (by by_cases h : 0 = a <;> simp [h])).union
    (MeasurableSet.iUnion (fun n => ((level_meas u v n x) (measurableSet_singleton 0)).inter
      ((hm n) (measurableSet_singleton a))))

theorem flow_read (q : ℕ) (L : Grid d →+ ℤ) (hu : L u = 1) (hv : L v = 1)
    (hne : u ≠ v) (x y : Grid d) : Readable (law d) (fun w => flow q u v w x y) := by
  have ha : Readable (law d) (fun w => ancestors u v w x) := by
    refine ⟨fun a => (ancestors_meas u v x) (measurableSet_singleton a),?_⟩
    filter_upwards [extinction L hu hv hne] with w hw
    exact ancestors_read (hw x)
  have hb : Readable (law d) (fun w => w x) := by
    refine ⟨fun b => (show Measurable (fun w : Grid d → Bool => w x) from measurable_pi_apply x) (measurableSet_singleton b),?_⟩
    exact Filter.Eventually.of_forall fun w => ⟨{x},fun _ h => h x (mem_singleton_self _)⟩
  exact hb.bind (fun b w =>
    (if y = x+u then (if b then (ancestors u v w x : ZMod q) else 0) else 0) +
    (if y = x+v then (if b then 0 else (ancestors u v w x : ZMod q)) else 0))
    (fun b => ha.map (fun a =>
      (if y = x+u then (if b then (a : ZMod q) else 0) else 0) +
      (if y = x+v then (if b then 0 else (a : ZMod q)) else 0)))

theorem flow_ae (q : ℕ) (L : Grid d →+ ℤ) (hu : L u = 1) (hv : L v = 1)
    (hne : u ≠ v) (ha : u ∈ square d 1) (hb : v ∈ square d 1) :
    ∀ᵐ w ∂law d, unitDivergence (flow q u v w) := by
  filter_upwards [extinction L hu hv hne] with w hw
  exact divergence q ha hb hw

#print axioms flow_read
#print axioms flow_ae
#print axioms flow
#print axioms divergence
#print axioms flow_shift
#print axioms level_read
#print axioms ancestors_read
#print axioms ancestors_meas
end Paper1.Boxes.Arrow
end
