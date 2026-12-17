import Pilot.Paper2Full.PeriodLocalTest
import Pilot.Paper2Full.PeriodTuple

/-!
# Simple counting measures and the ordered one-point statistic

The point sets used during sampling live in coordinates. They define locally
finite counting measures in Euclidean space. The one-point statistic on the
coordinate set agrees with the integral in the local configuration topology.
-/

open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2800000
variable {d : ℕ}

theorem locally_countable {E : Type} [MetricSpace E] [ProperSpace E] [Nonempty E]
    {X : Set E} (hx : ∀ K : Set E, IsCompact K → (X ∩ K).Finite) : X.Countable := by
  classical
  let a : E := Classical.arbitrary E
  apply (Set.countable_iUnion (fun n : ℕ => (hx _ (isCompact_closedBall a (n : ℝ))).countable)).mono
  intro x h
  obtain ⟨n,hn⟩ := exists_nat_gt (dist x a)
  exact Set.mem_iUnion.mpr ⟨n,h,Metric.mem_closedBall.mpr hn.le⟩

theorem counting_locally_finite (X : Set (Space d))
    (hx : ∀ K : Set (Space d), IsCompact K → (X ∩ K).Finite) :
    IsLocallyFiniteMeasure (Measure.count.restrict X) := by
  constructor
  intro a
  refine ⟨Metric.closedBall a 1,Metric.closedBall_mem_nhds a zero_lt_one,?_⟩
  rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,inter_comm]
  exact Measure.count_apply_lt_top.mpr (hx _ (isCompact_closedBall a _))

def asConfig (X : Set (Space d)) (hx : ∀ K : Set (Space d), IsCompact K → (X ∩ K).Finite) :
    LocalConfig d := ⟨Measure.count.restrict X,counting_locally_finite X hx⟩

theorem count_integral (X : Set (Space d)) (hx : ∀ K : Set (Space d), IsCompact K → (X ∩ K).Finite)
    {f : Space d → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    localIntegral (asConfig X hx) f = ∑' x : X, f x := by
  have hi : IntegrableOn f X Measure.count := local_test_integrable (asConfig X hx) hc hs
  change (∫ x in X, f x ∂Measure.count) = _
  rw [integral_countable f (locally_countable hx) hi]
  simp [measureReal_def]

theorem observable_one (X : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) :
    observable (fun y : Fin 1 → Fin d → ℝ => f (y 0)) X = ∑' x : X, f x := by
  classical
  let e : (Fin 1 → Fin d → ℝ) ≃ (Fin d → ℝ) := {
    toFun := fun y => y 0
    invFun := fun x _ => x
    left_inv := fun y => funext fun i => congrArg y (Subsingleton.elim 0 i)
    right_inv := fun _ => rfl }
  let G (x : Fin d → ℝ) := if x ∈ X then f x else 0
  have he : observable (fun y : Fin 1 → Fin d → ℝ => f (y 0)) X = ∑' x, G x := by
    rw [← e.tsum_eq G]
    unfold observable
    apply tsum_congr
    intro y
    have hi : Function.Injective y := fun _ _ _ => Subsingleton.elim _ _
    have hm : (∀ i, y i ∈ X) ↔ y 0 ∈ X := ⟨fun h => h 0,fun h i => by
      rw [Subsingleton.elim i 0]; exact h⟩
    simp only [hi,true_and,hm]
    rfl
  have hsup : Function.support G ⊆ X := fun x hx => Classical.byContradiction fun hn => hx (if_neg hn)
  rw [he,← tsum_subtype_eq_of_support_subset hsup]
  exact tsum_congr fun x => if_pos x.property

theorem euclidean_finite (X : Set (Fin d → ℝ))
    (hx : ∀ K : Set (Fin d → ℝ), IsCompact K → (X ∩ K).Finite) :
    ∀ K : Set (Space d), IsCompact K → (((EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' X) ∩ K).Finite := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  intro K hK
  apply ((hx _ (hK.image e.continuous)).image e.symm).subset
  rintro x ⟨hx',hk⟩
  exact ⟨e x,⟨hx',mem_image_of_mem e hk⟩,e.symm_apply_apply _⟩

def coordinateConfig (X : Set (Fin d → ℝ))
    (hx : ∀ K : Set (Fin d → ℝ), IsCompact K → (X ∩ K).Finite) : LocalConfig d :=
  asConfig _ (euclidean_finite X hx)

theorem coordinate_integral (X : Set (Fin d → ℝ))
    (hx : ∀ K : Set (Fin d → ℝ), IsCompact K → (X ∩ K).Finite)
    {f : Space d → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    localIntegral (coordinateConfig X hx) f =
      observable (fun y : Fin 1 → Fin d → ℝ => f ((EuclideanSpace.equiv (Fin d) ℝ).symm (y 0))) X := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let E : ↥(e ⁻¹' X) ≃ ↥X := {
    toFun := fun x => ⟨e x.val,x.property⟩
    invFun := fun y => ⟨e.symm y.val,show e (e.symm y.val) ∈ X by rw [e.apply_symm_apply]; exact y.property⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  rw [coordinateConfig,count_integral _ _ hc hs,observable_one X (fun y => f (e.symm y)),
    ← E.tsum_eq (fun x => f (e.symm x.val))]
  apply tsum_congr
  intro x
  exact congrArg f (e.symm_apply_apply x.val).symm

#print axioms locally_countable
#print axioms counting_locally_finite
#print axioms asConfig
#print axioms count_integral
#print axioms observable_one
#print axioms euclidean_finite
#print axioms coordinateConfig
#print axioms coordinate_integral

end Paper2.Period
