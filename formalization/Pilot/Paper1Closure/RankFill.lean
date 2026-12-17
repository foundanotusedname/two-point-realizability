import Pilot.Paper1Closure.JoinedInput

/-! A single Boolean rule for a fixed finite set. The offsets from the chosen
center identify each cell with a finite set, independently of the root. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
open scoped Classical
noncomputable section
namespace Paper1.Closure.JoinedInput
variable {d : ℕ}
local instance rankFillValueSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance rankFillValueSingle (N : ℕ) : MeasurableSingletonClass (Finset (Fin N)) := AllMarks.valueSingle N

def rank (c : Grid d) (A : Finset (Grid d)) (x : Grid d) (hx : x ∈ A) : Fin A.card :=
  ⟨(A.filter fun y => toLex (y-c) < toLex (x-c)).card,by
    apply card_lt_card
    refine ⟨filter_subset _ _,?_⟩
    intro h
    exact (lt_irrefl _ (mem_filter.mp (h hx)).2)⟩

theorem rank_injective (c : Grid d) (A : Finset (Grid d)) :
    Function.Injective (fun x : A => rank c A x x.property) := by
  have hlt (x y : A) (h : toLex (x.val-c) < toLex (y.val-c)) :
      rank c A x x.property < rank c A y y.property := by
    apply Fin.mk_lt_mk.mpr
    apply card_lt_card
    refine ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans h⟩,?_⟩
    intro hsub
    exact lt_irrefl _ (mem_filter.mp (hsub (mem_filter.mpr ⟨x.property,h⟩))).2
  intro x y he
  rcases lt_trichotomy (toLex (x.val-c)) (toLex (y.val-c)) with h|h|h
  · exact False.elim ((hlt x y h).ne he)
  · exact Subtype.ext (sub_left_inj.mp (congrArg ofLex h))
  · exact False.elim ((hlt y x h).ne he.symm)

def draw (c : Grid d) (A : Finset (Grid d)) (x : Grid d) (k : Fin (A.card+1))
    (w : Grid d → Label) : Bool :=
  if h : x ∈ A then decide (rank c A x h ∈ (w c).2 ⟨A.card,k⟩) else false

theorem draw_read (c : Grid d) (A : Finset (Grid d)) (x : Grid d) (k : Fin (A.card+1)) :
    Readable (iid law (Grid d)) (draw c A x k) := by
  constructor
  · have hm : Measurable (draw c A x k) := by
      by_cases hx : x ∈ A
      · let f := fun X : Finset (Fin A.card) => decide (rank c A x hx ∈ X)
        have he : draw c A x k = fun w => f ((w c).2 ⟨A.card,k⟩) := by
          funext w
          rw [draw,dif_pos hx]
        rw [he]
        exact (measurable_of_finite f).comp ((measurable_pi_apply _).comp
          (measurable_snd.comp (measurable_pi_apply c)))
      · unfold draw
        simp only [dif_neg hx]
        exact measurable_const
    exact fun b => hm (measurableSet_singleton b)
  · refine Filter.Eventually.of_forall fun w => ⟨{c},fun w' h => ?_⟩
    simp only [draw,h c (mem_singleton_self c)]

def fillAt (φ : ℝ) (c : Grid d) (A : Finset (Grid d)) (x : Grid d) (w : Grid d → Label) : Bool :=
  draw c A x (FlowInput.ticket φ A (fun i => (w i).1.2)) w

theorem fillAt_read (hd : 2 ≤ d) (φ : ℝ) (c : Grid d) (A : Finset (Grid d)) (x : Grid d) :
    Readable (iid law (Grid d)) (fillAt φ c A x) :=
  (OldGroups.pull (base_projection d) (base_count hd φ A)).bind (draw c A x) (draw_read c A x)

#print axioms rank
#print axioms rank_injective
#print axioms draw
#print axioms draw_read
#print axioms fillAt
#print axioms fillAt_read
end Paper1.Closure.JoinedInput
end
