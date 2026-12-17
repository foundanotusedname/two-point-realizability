import Pilot.Paper3Full.PoissonProjection
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Paper 3, independent blocking. For each fixed proposal table use only
marks at occupied slots. Enumerations need not extend to permutations of
all keys. The equality below is an equality of laws of random measures. -/
open MeasureTheory Paper3.PoissonSweep Paper3.PoissonSimple Set
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonMarked
variable {E D X ι : Type} [MeasurableSpace X]

def eventAt (p : ι → ℝ) (g : ι → ι → ℝ) (i : ι) : Set (Option ι × ι → ℝ) :=
  {u | 1 - p i ≤ u (none,i) ∧ ∀ j, 1 - g i j ≤ u (some j,i)}

theorem eventAt_meas [Countable ι] (p : ι → ℝ) (g : ι → ι → ℝ) (i : ι) :
    MeasurableSet (eventAt p g i) := by
  change MeasurableSet ({u : Option ι × ι → ℝ | 1 - p i ≤ u (none,i)} ∩
    {u | ∀ j, 1 - g i j ≤ u (some j,i)})
  rw [Set.setOf_forall]
  exact ((measurable_pi_apply (none,i)) measurableSet_Ici).inter
    (MeasurableSet.iInter fun j => (measurable_pi_apply (some j,i)) measurableSet_Ici)

def indexedProjection (x : ι → X) (p : ι → ℝ) (g : ι → ι → ℝ)
    (u : Option ι × ι → ℝ) : Measure X :=
  Measure.sum fun i => (eventAt p g i).indicator (fun _ => (1 : ℝ≥0∞)) u • Measure.dirac (x i)

theorem indexedProjection_meas [Countable ι] (x : ι → X) (p : ι → ℝ) (g : ι → ι → ℝ) :
    Measurable (indexedProjection x p g) := by
  refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
  simp only [indexedProjection, Measure.sum_apply _ hA, Measure.smul_apply, smul_eq_mul]
  exact Measurable.ennreal_tsum fun i =>
    (measurable_const.indicator (eventAt_meas p g i)).mul measurable_const

def restrictMarks (k : ι → Key) (u : Marks) (a : Option ι × ι) : ℝ :=
  u (Option.map k a.1, k a.2)

theorem restrictMarks_preserving {k : ι → Key} (hk : Function.Injective k) :
    MeasurePreserving (restrictMarks k) marks (PoissonEdges.law (Option ι × ι)) := by
  let j := fun a : Option ι × ι => (Option.map k a.1, k a.2)
  have hj : Function.Injective j := fun _ _ h => Prod.ext
    (Option.map_injective hk (congrArg Prod.fst h)) (hk (congrArg Prod.snd h))
  exact PoissonEdges.reindex j hj

theorem projected_indexed (π : E → X) (p : E → ℝ) (g : E → E → ℝ)
    (ω : Table E) (e : ι ≃ Slot ω) :
    (fun u => projected π p g (ω,u)) =
      indexedProjection (fun i => π (point ω (e i))) (fun i => p (point ω (e i)))
        (fun i j => g (point ω (e i)) (point ω (e j))) ∘ restrictMarks (fun i => key (e i)) := by
  classical
  funext u
  ext A hA
  simp only [Function.comp_apply, projected, indexedProjection, Measure.sum_apply _ hA]
  symm
  refine Eq.trans ?_ (e.tsum_eq (fun s => (kept p g ω s u • Measure.dirac (π (point ω s))) A))
  apply tsum_congr
  intro i
  have he : restrictMarks (fun j => key (e j)) u ∈
      eventAt (fun j => p (point ω (e j))) (fun j k => g (point ω (e j)) (point ω (e k))) i ↔
      test p g ω (e i) u := by
    exact and_congr_right fun _ => ⟨fun h s => by
      obtain ⟨j,rfl⟩ := e.surjective s
      exact h j, fun h j => h (e j)⟩
  simp only [kept, Set.indicator_apply, Set.mem_setOf_eq, he]

theorem projected_fixed_meas (π : E → X) (p : E → ℝ) (g : E → E → ℝ) (ω : Table E) :
    Measurable (fun u => projected π p g (ω,u)) := by
  rw [projected_indexed π p g ω (Equiv.refl _)]
  exact (indexedProjection_meas _ _ _).comp (restrictMarks_preserving (key_inj ω)).measurable

theorem projected_indexed_law [Countable ι] (π : E → X) (p : E → ℝ) (g : E → E → ℝ)
    (ω : Table E) (e : ι ≃ Slot ω) :
    marks.map (fun u => projected π p g (ω,u)) =
      (PoissonEdges.law (Option ι × ι)).map
        (indexedProjection (fun i => π (point ω (e i))) (fun i => p (point ω (e i)))
          (fun i j => g (point ω (e i)) (point ω (e j)))) := by
  have h := restrictMarks_preserving (k:=fun i => key (e i)) ((key_inj ω).comp e.injective)
  rw [projected_indexed π p g ω e, ← Measure.map_map (indexedProjection_meas _ _ _) h.measurable,
    h.map_eq]

/-- Two fixed tables may have different types and different numbers of slots
per window. Only projected points and the two families of test values matter. -/
theorem projected_relabel {π : E → X} {π' : D → X} {p : E → ℝ} {p' : D → ℝ}
    {g : E → E → ℝ} {g' : D → D → ℝ} {ω : Table E} {τ : Table D}
    (e : Slot ω ≃ Slot τ) (hx : ∀ i, π (point ω i) = π' (point τ (e i)))
    (hp : ∀ i, p (point ω i) = p' (point τ (e i)))
    (hg : ∀ i j, g (point ω i) (point ω j) = g' (point τ (e i)) (point τ (e j))) :
    marks.map (fun u => projected π p g (ω,u)) = marks.map (fun u => projected π' p' g' (τ,u)) := by
  rw [projected_indexed_law π p g ω (Equiv.refl _), projected_indexed_law π' p' g' τ e]
  simp only [Equiv.refl_apply, hx, hp, hg]

theorem lintegral_projected_relabel {π : E → X} {π' : D → X} {p : E → ℝ} {p' : D → ℝ}
    {g : E → E → ℝ} {g' : D → D → ℝ} {ω : Table E} {τ : Table D}
    (e : Slot ω ≃ Slot τ) (hx : ∀ i, π (point ω i) = π' (point τ (e i)))
    (hp : ∀ i, p (point ω i) = p' (point τ (e i)))
    (hg : ∀ i j, g (point ω i) (point ω j) = g' (point τ (e i)) (point τ (e j)))
    {F : Measure X → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, F (projected π p g (ω,u)) ∂marks) = ∫⁻ u, F (projected π' p' g' (τ,u)) ∂marks := by
  rw [← lintegral_map hF (projected_fixed_meas π p g ω), projected_relabel e hx hp hg,
    lintegral_map hF (projected_fixed_meas π' p' g' τ)]

#print axioms eventAt
#print axioms eventAt_meas
#print axioms indexedProjection
#print axioms indexedProjection_meas
#print axioms restrictMarks
#print axioms restrictMarks_preserving
#print axioms projected_indexed
#print axioms projected_fixed_meas
#print axioms projected_indexed_law
#print axioms projected_relabel
#print axioms lintegral_projected_relabel
end Paper3.PoissonMarked
end
