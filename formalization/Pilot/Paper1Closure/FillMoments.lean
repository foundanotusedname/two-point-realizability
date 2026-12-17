import Pilot.Paper1Boxes.Averaging
import Pilot.Paper1Closure.JoinedAverage
import Pilot.Paper1Closure.TicketCross
import Pilot.Paper1Closure.RankFill
import Pilot.Paper1Closure.CapacitySize
import Pilot.Paper1Closure.InsideRow

/-! The conditional moments of the actual Boolean rule after integrating out
site marks and the common continuous face tape. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy Paper1.Boxes.Mixed
open Paper1.Boxes.OldGroups Paper1.Closure.Flow
open scoped Classical
noncomputable section
namespace Paper1.Closure.JoinedInput
variable {d : ℕ} {φ : ℝ} {x y c c' : Grid d} {A B : Finset (Grid d)}
local instance fillMomentsValueSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance fillMomentsUniform : IsProbabilityMeasure Paper1Phase.FluxReal.uniform := Paper1Phase.FluxReal.uniform_prob

theorem fill_bit (φ : ℝ) (c : Grid d) (hx : x ∈ A) (w : Tape d) (a : Grid d → Bool)
    (U : Grid d → ℝ) (m : Grid d → AllMarks.Label) :
    realBit (fillAt φ c A x) (combine w a U m) =
      occ (rank c A x hx) (m c ⟨A.card,FlowInput.ticket φ A (Layers.join (a,U))⟩) := by
  have ht : (fun z => (combine w a U m z).1.2) = Layers.join (a,U) := rfl
  have hm : (combine w a U m c).2 = m c := rfl
  rw [realBit,fillAt,draw,dif_pos hx,ht,hm]
  simp only [decide_eq_true_eq,occ]

theorem fill_mean (hd : 2 ≤ d) (c : Grid d) (hx : x ∈ A) (ha : FlowInput.feasible φ A)
    (w : Tape d) : ∀ᵐ a ∂Arrow.law d,
    (∫ U, ∫ m, realBit (fillAt φ c A x) (combine w a U m)
      ∂iid AllMarks.source (Grid d) ∂iid Paper1Phase.FluxReal.uniform (Grid d)) = φ := by
  filter_upwards [FlowInput.share_mean hd ha ⟨x,hx⟩] with a h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  refine Eq.trans ?_ (AllMarks.mean c ⟨A.card,FlowInput.ticket φ A (Layers.join (a,U))⟩ (rank c A x hx))
  exact integral_congr_ae (Filter.Eventually.of_forall fun m => fill_bit φ c hx w a U m)

theorem fill_same (hd : 2 ≤ d) (c : Grid d) (hx : x ∈ A) (hy : y ∈ A)
    (ha : FlowInput.feasible φ A) (w : Tape d) : ∀ᵐ a ∂Arrow.law d,
    (∫ U, ∫ m, realBit (fillAt φ c A x) (combine w a U m) * realBit (fillAt φ c A y) (combine w a U m)
      ∂iid AllMarks.source (Grid d) ∂iid Paper1Phase.FluxReal.uniform (Grid d)) - φ^2 =
    inside (axis d 0) (axis d 1) φ A x y := by
  have hn := feasible_card hd ⟨x,hx⟩ ha
  filter_upwards [FlowInput.share_same hd ha hn (rank c A x hx) (rank c A y hy)] with a h
  have hr : rank c A x hx = rank c A y hy ↔ y = x := by
    constructor
    · intro he
      have heq : (⟨x,hx⟩ : A) = ⟨y,hy⟩ := rank_injective c A he
      exact (congrArg Subtype.val heq).symm
    · rintro rfl
      rfl
  simp only [hr] at h
  rw [inside,if_pos hy]
  refine Eq.trans ?_ h
  refine congrArg (fun z : ℝ => z - φ^2) ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  refine Eq.trans ?_ (AllMarks.same c ⟨A.card,FlowInput.ticket φ A (Layers.join (a,U))⟩
    (rank c A x hx) (rank c A y hy))
  exact integral_congr_ae (Filter.Eventually.of_forall fun m =>
    congrArg₂ (· * ·) (fill_bit φ c hx w a U m) (fill_bit φ c hy w a U m))

theorem fill_different (hd : 2 ≤ d) (hne : c ≠ c') (hx : x ∈ A) (hy : y ∈ B)
    (ha : FlowInput.feasible φ A) (hb : FlowInput.feasible φ B) (hab : Disjoint A B)
    (w : Tape d) : ∀ᵐ a ∂Arrow.law d,
    (∫ U, ∫ m, realBit (fillAt φ c A x) (combine w a U m) * realBit (fillAt φ c' B y) (combine w a U m)
      ∂iid AllMarks.source (Grid d) ∂iid Paper1Phase.FluxReal.uniform (Grid d)) - φ^2 =
    -((between (axis d 0) (axis d 1) A B).card:ℝ)/(12*A.card*B.card) := by
  filter_upwards [FlowInput.share_raw hd ha hb ⟨x,hx⟩ ⟨y,hy⟩ hab] with a h
  refine Eq.trans ?_ h
  refine congrArg (fun z : ℝ => z - φ^2) ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  refine Eq.trans ?_ (AllMarks.distinct hne ⟨A.card,FlowInput.ticket φ A (Layers.join (a,U))⟩
    ⟨B.card,FlowInput.ticket φ B (Layers.join (a,U))⟩ (rank c A x hx) (rank c' B y hy))
  exact integral_congr_ae (Filter.Eventually.of_forall fun m =>
    congrArg₂ (· * ·) (fill_bit φ c hx w a U m) (fill_bit φ c' hy w a U m))

#print axioms fill_bit
#print axioms fill_mean
#print axioms fill_same
#print axioms fill_different
end Paper1.Closure.JoinedInput
end
