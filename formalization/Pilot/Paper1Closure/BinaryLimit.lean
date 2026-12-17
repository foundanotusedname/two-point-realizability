import Pilot.Paper1Closure.WeakLimit
import Pilot.Paper1Full.Conservation

/-! Stationary binary fields and their weak limits at fixed density. -/
open MeasureTheory Filter Topology Paper1Full.Resampling Paper1Full.Conservation
noncomputable section
namespace Paper1.Closure
variable {d : ℕ} {φ : ℝ} {C : Grid d → ℝ}

abbrev Field (d : ℕ) := Grid d → Bool

def readAt (i : Grid d) (x : Field d) : ℝ := if x i then 1 else 0

theorem read_continuous (i : Grid d) : Continuous (readAt i) :=
  (continuous_of_discreteTopology (f:=fun b : Bool => if b then (1:ℝ) else 0)).comp
    (continuous_apply i)

theorem shift_continuous (i : Grid d) : Continuous (shift (A:=Bool) i) :=
  continuous_pi fun j => continuous_apply (i+j)

def BinaryLaw (φ : ℝ) (C : Grid d → ℝ) (μ : Measure (Field d)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ u, MeasurePreserving (shift u) μ μ) ∧
    (∀ i, (∫ x, readAt i x ∂μ) = φ) ∧
    (∀ i j, (∫ x, readAt i x * readAt j x ∂μ) - φ^2 = C (j-i))

def Hyperuniform (φ : ℝ) (C : Grid d → ℝ) : Prop :=
  Summable C ∧ (∑' h, C h) = 0 ∧ ∃ μ : Measure (Field d), BinaryLaw φ C μ

theorem binary_limit (D : ℕ → Grid d → ℝ) (μ : ℕ → Measure (Field d))
    (hμ : ∀ n, BinaryLaw φ (D n) (μ n))
    (hc : ∀ z, Tendsto (fun n => D n z) atTop (𝓝 (C z))) :
    ∃ ν, BinaryLaw φ C ν := by
  letI : ∀ n, IsProbabilityMeasure (μ n) := fun n => (hμ n).1
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ν,hν,hl⟩ := compact_probability_limit u μ
  letI := hν
  refine ⟨ν,hν,?_,?_,?_⟩
  · intro k
    refine ⟨shift_meas k,?_⟩
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map (shift_meas k).aemeasurable f.continuous.aestronglyMeasurable]
    apply tendsto_nhds_unique (hl (fun x => f (shift k x)) (f.continuous.comp (shift_continuous k)))
    have he (n : ℕ) : (∫ x, f (shift k x) ∂μ n) = ∫ x, f x ∂μ n := by
      rw [← integral_map (shift_meas k).aemeasurable f.continuous.aestronglyMeasurable,
        ((hμ n).2.1 k).map_eq]
    simp_rw [he]
    exact hl f f.continuous
  · intro i
    apply tendsto_nhds_unique (hl _ (read_continuous i))
    simp_rw [fun n => (hμ n).2.2.1 i]
    exact tendsto_const_nhds
  · intro i j
    have h := hl _ ((read_continuous i).mul (read_continuous j))
    apply tendsto_nhds_unique (h.sub (tendsto_const_nhds (x:=φ^2)))
    change Tendsto (fun n => (∫ x, readAt i x * readAt j x ∂μ n) - φ^2) _ _
    simp_rw [fun n => (hμ n).2.2.2 i j]
    exact (hc _).mono_left hu

#print axioms readAt
#print axioms read_continuous
#print axioms shift_continuous
#print axioms BinaryLaw
#print axioms Hyperuniform
#print axioms binary_limit
end Paper1.Closure
end
