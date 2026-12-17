import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic

/-! Greedy thinning in a fixed graph, restricted to the previous level's
centers. A failed decreasing-path search is a finite certificate. -/
open MeasureTheory Set
noncomputable section
namespace Paper1Tail.Planar
variable {I : Type} (E : I → I → Prop) (A : I → Prop) (r : I → ℝ)

def earlier (x y : I) := E x y ∧ A y ∧ r y < r x

def descends : ℕ → I → Prop
  | 0, x => A x
  | n+1, x => A x ∧ ∃ y, earlier E A r x y ∧ descends n y

def trial : ℕ → I → Prop
  | 0, _ => False
  | n+1, x => A x ∧ ∀ y, earlier E A r x y → ¬trial n y

def chosen (x : I) := ∃ n, ¬descends E A r n x ∧ trial E A r n x

theorem trial_mem (n : ℕ) (x : I) (h : trial E A r n x) : A x := by
  cases n with
  | zero => exact False.elim h
  | succ n => exact h.1

theorem chosen_mem (x : I) (h : chosen E A r x) : A x := by
  obtain ⟨n,-,hn⟩ := h
  exact trial_mem E A r n x hn

theorem no_earlier_path {n : ℕ} {x y : I} (hx : A x) (h : ¬descends E A r (n+1) x)
    (hy : earlier E A r x y) : ¬descends E A r n y := fun hh => h ⟨hx,y,hy,hh⟩

theorem trial_stable (n m : ℕ) (x : I) (h : ¬descends E A r n x) (hl : n ≤ m) :
    trial E A r n x ↔ trial E A r m x := by
  induction n generalizing x m with
  | zero => exact iff_of_false id (fun hh => h (trial_mem _ _ _ m x hh))
  | succ n ih =>
    obtain _|m := m
    · omega
    rw [trial,trial]
    apply and_congr_right
    intro hx
    exact forall_congr' fun y => imp_congr_right fun hy =>
      not_congr (ih m y (no_earlier_path E A r hx h hy) (by omega))

theorem chosen_iff {n : ℕ} {x : I} (h : ¬descends E A r n x) :
    chosen E A r x ↔ trial E A r n x := by
  constructor
  · rintro ⟨m,hm,he⟩
    exact (trial_stable E A r n (max n m) x h (le_max_left _ _)).mpr
      ((trial_stable E A r m _ x hm (le_max_right _ _)).mp he)
  · exact fun he => ⟨n,h,he⟩

theorem greedy_rule {x : I} (h : ∃ n, ¬descends E A r n x) :
    chosen E A r x ↔ A x ∧ ∀ y, earlier E A r x y → ¬chosen E A r y := by
  obtain ⟨_|n,hn⟩ := h
  · exact iff_of_false (fun he => hn (chosen_mem _ _ _ x he)) (fun he => hn he.1)
  rw [chosen_iff E A r hn,trial]
  apply and_congr_right
  intro hx
  exact forall_congr' fun y => imp_congr_right fun hy =>
    not_congr (chosen_iff E A r (no_earlier_path E A r hx hn hy)).symm

theorem greedy_separated (hs : ∀ x y, E x y → E y x) (hr : Function.Injective r)
    {x y : I} (hx : chosen E A r x) (hy : chosen E A r y) (hn : x ≠ y) : ¬E x y := by
  intro he
  have ht (z : I) (hz : chosen E A r z) : ∃ n, ¬descends E A r n z := by
    obtain ⟨n,h,-⟩ := hz
    exact ⟨n,h⟩
  have ha := (greedy_rule E A r (ht x hx)).mp hx
  have hb := (greedy_rule E A r (ht y hy)).mp hy
  rcases lt_or_gt_of_ne (hr.ne hn) with h|h
  · exact hb.2 x ⟨hs _ _ he,ha.1,h⟩ hx
  · exact ha.2 y ⟨he,hb.1,h⟩ hy

theorem greedy_cover {x : I} (hx : A x) (h : ∃ n, ¬descends E A r n x) :
    chosen E A r x ∨ ∃ y, E x y ∧ chosen E A r y := by
  by_cases hc : chosen E A r x
  · exact Or.inl hc
  right
  by_contra! hn
  exact hc ((greedy_rule E A r h).mpr ⟨hx,fun y hy => hn y hy.1⟩)

theorem chosen_meas [Countable I] {Ω : Type*} [MeasurableSpace Ω] (V : Ω → I → Prop)
    (R : Ω → I → ℝ) (hV : ∀ x, MeasurableSet {ω | V ω x}) (hR : ∀ x, Measurable (fun ω => R ω x))
    (x : I) : MeasurableSet {ω | chosen E (V ω) (R ω) x} := by
  have hm (x y) : MeasurableSet {ω | earlier E (V ω) (R ω) x y} := by
    by_cases h : E x y
    · simpa [earlier,h,Set.setOf_and] using (hV y).inter (measurableSet_lt (hR y) (hR x))
    · simp [earlier,h]
  have h (n : ℕ) (y : I) : MeasurableSet {ω | descends E (V ω) (R ω) n y} ∧
      MeasurableSet {ω | trial E (V ω) (R ω) n y} := by
    induction n generalizing y with
    | zero => simp [descends,trial,hV]
    | succ n ih =>
      simp only [descends,trial,imp_iff_not_or,Set.setOf_and,Set.setOf_exists,
        Set.setOf_forall,Set.setOf_or]
      exact ⟨(hV y).inter (MeasurableSet.iUnion fun z => (hm y z).inter (ih z).1),
        (hV y).inter (MeasurableSet.iInter fun z => (hm y z).compl.union (ih z).2.compl)⟩
  simp only [chosen,Set.setOf_exists,Set.setOf_and]
  exact MeasurableSet.iUnion fun n => (h n x).1.compl.inter (h n x).2

#print axioms trial_mem
#print axioms chosen_mem
#print axioms no_earlier_path
#print axioms trial_stable
#print axioms chosen_iff
#print axioms greedy_rule
#print axioms greedy_separated
#print axioms greedy_cover
#print axioms chosen_meas
end Paper1Tail.Planar
end
