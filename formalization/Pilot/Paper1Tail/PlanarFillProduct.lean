import Pilot.Paper1Tail.PlanarFillIID
import Pilot.Paper1Tail.PlanarFillKernel

/-! Disintegrate the iid site law into the geometry, the marks used by
the counts and the uniform subset marks. The product law below is for
the input marks and does not encode any covariance information. -/
open MeasureTheory Paper1Full.Resampling Paper1.Boxes Paper1.Closure
open Paper1Full.Conservation (corr shift)
open Paper1Full.LocalFill (select_meas)
open Paper1.Closure.Tiling (tr)
open Paper1.Boxes.Mixed (realBit kernel)
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 2000000
local instance prodSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance cellSpaceP (d : ℕ) : MeasurableSpace (Finset (Grid d)) := ⊤
local instance cellSingleP (d : ℕ) : MeasurableSingletonClass (Finset (Grid d)) := ⟨fun _ => trivial⟩
variable {d : ℕ} {B G Ω : Type} [MeasurableSpace B] [MeasurableSpace G] [MeasurableSpace Ω]
  {ν : Measure B} [IsProbabilityMeasure ν] {γ : Measure G} [IsProbabilityMeasure γ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {read : (Grid d → B) → G × Ω}
  {owner : G → Grid d → Grid d} {cell : G → Grid d → Finset (Grid d)}
  {M : G → Ω → Grid d → ℝ} {H : G → Grid d → Grid d → ℝ} {φ : ℝ}

def sample (read : (Grid d → B) → G × Ω) (w : Input d B) :=
  (read (Prod.fst ∘ w),Prod.snd ∘ w)

omit [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] in
theorem sample_law (hp : MeasurePreserving read (iid ν (Grid d)) (γ.prod μ)) :
    MeasurePreserving (sample read) (iid (source ν) (Grid d)) ((γ.prod μ).prod (law d)) :=
  (hp.prod (MeasurePreserving.id (law d))).comp (split ν d)

theorem three_integrals (hp : MeasurePreserving read (iid ν (Grid d)) (γ.prod μ))
    (f : (G × Ω) × Marks d → ℝ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1) :
    (∫ w, f (sample read w) ∂iid (source ν) (Grid d)) =
      (∫ g, ∫ ω, ∫ v, f ((g,ω),v) ∂law d ∂μ ∂γ) ∧
    Integrable (fun g => ∫ ω, ∫ v, f ((g,ω),v) ∂law d ∂μ) γ := by
  have h := sample_law hp
  have hmap := integral_map (μ:=iid (source ν) (Grid d)) h.measurable.aemeasurable hf.aestronglyMeasurable
  rw [h.map_eq] at hmap
  have hi : Integrable f ((γ.prod μ).prod (law d)) :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hb z)
  refine ⟨hmap.symm.trans ?_,hi.integral_prod_left.integral_prod_left⟩
  rw [integral_prod _ hi,integral_prod _ hi.integral_prod_left]

def draw (owner : G → Grid d → Grid d) (cell : G → Grid d → Finset (Grid d))
    (M : G → Ω → Grid d → ℝ) (x : Grid d) (z : (G × Ω) × Marks d) :=
  filled (owner z.1.1) (cell z.1.1) (M z.1.1) x z.1.2 z.2

theorem draw_meas (ho : ∀ x, Measurable (fun g => owner g x))
    (ha : ∀ a, Measurable (fun g => cell g a)) (hm : ∀ a, Measurable (fun z : G × Ω => M z.1 z.2 a))
    (x : Grid d) : Measurable (draw owner cell M x) := by
  have hg : Measurable (fun z : (G × Ω) × Marks d => z.1.1) := measurable_fst.comp measurable_fst
  have hc := (ho x).comp hg
  exact value_measurable x measurable_snd hc (select_meas cell hc hg ha)
    (select_meas (fun z : G × Ω => M z.1 z.2) hc measurable_fst hm)

omit [MeasurableSpace G] [MeasurableSpace Ω] in
theorem draw_bound (owner : G → Grid d → Grid d) (cell : G → Grid d → Finset (Grid d))
    (M : G → Ω → Grid d → ℝ) (x : Grid d) (z : (G × Ω) × Marks d) : |draw owner cell M x z| ≤ 1 := by
  unfold draw filled value
  split <;> norm_num

#print axioms sample_law
#print axioms three_integrals
#print axioms draw_meas
#print axioms draw_bound
end Paper1Tail.PlanarFill
end
