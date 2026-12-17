import Pilot.Paper2Full.RareClusterMixing
import Pilot.Paper2Full.RareClusterDependence

/-! Passing from finite dependence to mixing of all orders for stationary
random measures. The test events may involve the entire configuration. -/
open MeasureTheory ProbabilityTheory Set Filter Paper3.PoissonMarked
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Rare.Cox
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 18000
variable {d : ℕ} {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {Z : Ω → Measure (Space d)} {r : ℝ}

def shiftMeasure (v : Space d) (μ : Measure (Space d)) := μ.map (fun x => v+x)

theorem shiftMeasure_meas (v : Space d) : Measurable (shiftMeasure v) :=
  Measure.measurable_map _ (measurable_const.add measurable_id)

theorem shiftMeasure_window (v : Space d) (μ : Measure (Space d)) {B : Set (Space d)}
    (hb : MeasurableSet B) :
    (shiftMeasure v μ).restrict B = shiftMeasure v (μ.restrict ((fun x => v+x) ⁻¹' B)) := by
  have hv : Measurable (fun x => v+x) := measurable_const.add measurable_id
  ext A ha
  rw [shiftMeasure,shiftMeasure,Measure.restrict_apply ha,Measure.map_apply hv (ha.inter hb),
    Measure.map_apply hv ha,Measure.restrict_apply (hv ha),preimage_inter]

theorem shifted_law (hz : Measurable Z) (hstat : ∀ v, P.map (shiftMeasure v ∘ Z) = P.map Z)
    (v : Space d) {S : Set (Measure (Space d))} (hs : MeasurableSet S) :
    P.real ((shiftMeasure v ∘ Z) ⁻¹' S) = (P.map Z).real S := by
  rw [measureReal_def,measureReal_def,← Measure.map_apply ((shiftMeasure_meas v).comp hz) hs,hstat]

theorem shifted_window_product [Fintype ι] (hz : Measurable Z)
    (hstat : ∀ v, P.map (shiftMeasure v ∘ Z) = P.map Z)
    (v : ι → Space d) (B : ι → Set (Space d)) (hb : ∀ i, MeasurableSet (B i))
    (hi : iIndepFun (fun i ω => (Z ω).restrict ((fun x => v i+x) ⁻¹' B i)) P)
    (W S : ι → Set (Measure (Space d))) (hs : ∀ i, MeasurableSet (S i))
    (he : ∀ i, W i = (fun μ : Measure (Space d) => μ.restrict (B i)) ⁻¹' S i) :
    P.real (⋂ i, (shiftMeasure (v i) ∘ Z) ⁻¹' W i) = ∏ i, (P.map Z).real (W i) := by
  let U := fun i => shiftMeasure (v i) ⁻¹' S i
  have hU (i : ι) : MeasurableSet (U i) := shiftMeasure_meas _ (hs i)
  have hW (i : ι) : MeasurableSet (W i) := by rw [he i]; exact window_map (hb i) (hs i)
  have heq (i : ι) : (shiftMeasure (v i) ∘ Z) ⁻¹' W i =
      (fun ω => (Z ω).restrict ((fun x => v i+x) ⁻¹' B i)) ⁻¹' U i := by
    ext ω
    simp only [he i,U,mem_preimage,Function.comp_apply,shiftMeasure_window _ _ (hb i)]
  have hind := hi.measure_inter_preimage_eq_mul Finset.univ (sets:=U) (fun i _ => hU i)
  simp only [Finset.mem_univ,iInter_true,← heq] at hind
  rw [measureReal_def,hind,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => shifted_law hz hstat _ (hW i)

theorem shift_separation {u v x y : Space d} {a b : ℝ}
    (h : a+b+2*r < dist u v) (hx : u+x ∈ Metric.ball (0 : Space d) a)
    (hy : v+y ∈ Metric.ball (0 : Space d) b) : 2*r < dist x y := by
  have h1 : dist (-u) x < a := by
    rw [dist_comm,dist_eq_norm,sub_neg_eq_add,add_comm]
    simpa only [Metric.mem_ball,dist_zero_right] using hx
  have h2 : dist y (-v) < b := by
    rw [dist_eq_norm,sub_neg_eq_add,add_comm]
    simpa only [Metric.mem_ball,dist_zero_right] using hy
  have h3 := dist_triangle (-u) x (-v)
  rw [dist_neg_neg] at h3
  linarith [dist_triangle x y (-v)]

variable [IsProbabilityMeasure P]

theorem all_orders [Fintype ι] (hz : Measurable Z)
    (hstat : ∀ v, P.map (shiftMeasure v ∘ Z) = P.map Z)
    (hind : ∀ D : ι → Set (Space d), (∀ i, MeasurableSet (D i)) →
      Pairwise (fun i j => ∀ x ∈ D i, ∀ y ∈ D j, 2*r < dist x y) →
      iIndepFun (fun i ω => (Z ω).restrict (D i)) P)
    (v : ℕ → ι → Space d)
    (hdiv : Pairwise (fun i j => Tendsto (fun n => dist (v n i) (v n j)) atTop atTop))
    (A : ι → Set (Measure (Space d))) (ha : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun n => P.real (⋂ i, (shiftMeasure (v n i) ∘ Z) ⁻¹' A i)) atTop
      (𝓝 (∏ i, (P.map Z).real (A i))) := by
  let B := fun n : ℕ => Metric.ball (0 : Space d) (n:ℝ)
  have hm (i : ℕ) : MeasurableSet (B i) := Metric.isOpen_ball.measurableSet
  have hb : Monotone B := fun _ _ h => Metric.ball_subset_ball (Nat.cast_le.mpr h)
  have hu : (⋃ i, B i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := exists_nat_gt (dist x (0 : Space d))
    exact mem_iUnion.mpr ⟨i,Metric.mem_ball.mpr hi⟩
  haveI : IsProbabilityMeasure (P.map Z) := isProbabilityMeasure_map hz.aemeasurable
  refine mixing_from_local hm hb hu (fun n i => shiftMeasure (v n i) ∘ Z)
    (fun _ _ _ hs => shifted_law hz hstat _ hs) ?_ A ha
  intro W hw
  have hex (i : ι) : ∃ j : ℕ, ∃ S : Set (Measure (Space d)), MeasurableSet S ∧
      W i = (fun μ : Measure (Space d) => μ.restrict (B j)) ⁻¹' S := hw i
  choose j S hs he using hex
  have hlarge : ∀ᶠ n in atTop, ∀ i l, i ≠ l →
      (j i:ℝ)+(j l:ℝ)+2*r < dist (v n i) (v n l) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro l
    by_cases h : i = l
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · exact ((hdiv h).eventually (eventually_gt_atTop _)).mono fun _ hlt _ => hlt
  filter_upwards [hlarge] with n hn
  refine shifted_window_product hz hstat (v n) (fun i => B (j i)) (fun _ => hm _) ?_ W S hs he
  refine hind _ (fun i => (measurable_const.add measurable_id) (hm _)) ?_
  intro i l hil x hx y hy
  exact shift_separation (hn i l hil) hx hy

#print axioms shiftMeasure
#print axioms shiftMeasure_meas
#print axioms shiftMeasure_window
#print axioms shifted_law
#print axioms shifted_window_product
#print axioms shift_separation
#print axioms all_orders
end Paper2.Rare.Cox
end
