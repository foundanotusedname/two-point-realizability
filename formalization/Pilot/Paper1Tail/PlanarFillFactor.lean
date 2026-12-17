import Pilot.Paper1Tail.PlanarFillProduct

/-! The complete first and second moments of the iid output, after
integrating over any random geometry and genuine count process. -/
open MeasureTheory Paper1Full.Resampling Paper1.Boxes Paper1.Closure
open Paper1Full.Conservation (corr shift)
open Paper1.Closure.Tiling (tr)
open Paper1.Boxes.Mixed (realBit kernel)
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 2200000
local instance facSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance cellSpaceF (d : ℕ) : MeasurableSpace (Finset (Grid d)) := ⊤
variable {d : ℕ} {B G Ω : Type} [MeasurableSpace B] [MeasurableSpace G] [MeasurableSpace Ω]
  {ν : Measure B} [IsProbabilityMeasure ν] {γ : Measure G} [IsProbabilityMeasure γ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {read : (Grid d → B) → G × Ω}
  {owner : G → Grid d → Grid d} {cell : G → Grid d → Finset (Grid d)}
  {M : G → Ω → Grid d → ℝ} {H : G → Grid d → Grid d → ℝ} {φ : ℝ}

def process (read : (Grid d → B) → G × Ω) (owner : G → Grid d → Grid d)
    (cell : G → Grid d → Finset (Grid d)) (M : G → Ω → Grid d → ℝ) :=
  output (fun u => owner (read u).1) (fun u => cell (read u).1) (fun u => M (read u).1 (read u).2)

variable (hp : MeasurePreserving read (iid ν (Grid d)) (γ.prod μ))
  (ho : ∀ x, Measurable (fun g => owner g x))
  (ha : ∀ a, Measurable (fun g => cell g a)) (hm : ∀ a, Measurable (fun z : G × Ω => M z.1 z.2 a))
  (hc : ∀ᵐ g ∂γ, ∀ x a, x ∈ cell g a ↔ owner g x = a)
  (hf : ∀ᵐ g ∂γ, ∀ a, (cell g a).Nonempty → ∀ᵐ ω ∂μ, Feasible (cell g a).card (M g ω a))
  (hz : ∀ᵐ g ∂γ, ∀ a, (cell g a).Nonempty → (∫ ω, M g ω a - φ*(cell g a).card ∂μ) = 0)
  (hv : ∀ᵐ g ∂γ, ∀ a b, (cell g a).Nonempty → (cell g b).Nonempty →
    (∫ ω, (M g ω a - φ*(cell g a).card)*(M g ω b - φ*(cell g b).card) ∂μ) = H g a b)
include hp ho ha hm hc hf hz

theorem process_mean (x : Grid d) :
    (∫ w, realBit (process read owner cell M x) w ∂iid (source ν) (Grid d)) = φ := by
  have hx := (three_integrals hp _ (draw_meas ho ha hm x) (draw_bound owner cell M x)).1
  refine hx.trans ?_
  have he : (∫ _g, φ ∂γ) = φ := by simp [Measure.real]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [hc,hf,hz] with g h₁ h₂ h₃
  exact filled_mean h₁ (fun a => (hm a).comp (measurable_const.prodMk measurable_id)) h₂ h₃ x

include hv in
theorem process_cross (x y : Grid d) :
    (∫ w, realBit (process read owner cell M x) w * realBit (process read owner cell M y) w
      ∂iid (source ν) (Grid d)) - φ^2 = (∫ g, entry φ (owner g) (cell g) (H g) x y ∂γ) ∧
    Integrable (fun g => entry φ (owner g) (cell g) (H g) x y) γ := by
  let f := fun z => draw owner cell M x z * draw owner cell M y z
  have hb (z) : |f z| ≤ 1 := by
    unfold f
    rw [abs_mul]
    exact mul_le_one₀ (draw_bound _ _ _ _ _) (abs_nonneg _) (draw_bound _ _ _ _ _)
  obtain ⟨he,hi⟩ := three_integrals hp f ((draw_meas ho ha hm x).mul (draw_meas ho ha hm y)) hb
  have hh : (fun g => (∫ ω, ∫ v, f ((g,ω),v) ∂law d ∂μ) - φ^2) =ᵐ[γ]
      (fun g => entry φ (owner g) (cell g) (H g) x y) := by
    filter_upwards [hc,hf,hz,hv] with g h₁ h₂ h₃ h₄
    exact filled_covariance h₁ (fun a => (hm a).comp (measurable_const.prodMk measurable_id)) h₂ h₃ h₄ x y
  refine ⟨?_,(hi.sub (integrable_const _)).congr hh⟩
  refine Eq.trans ?_ (integral_congr_ae hh)
  rw [integral_sub hi (integrable_const _),integral_const,show γ.real Set.univ = 1 by simp [Measure.real],one_smul]
  exact congrArg (fun a : ℝ => a-φ^2) he

include hv in
theorem process_kernel
    (ho' : ∀ u b x, owner (read u).1 (b+x) = b + owner (read (shift b u)).1 x)
    (ha' : ∀ u b c, cell (read u).1 (b+c) = tr b (cell (read (shift b u)).1 c))
    (hm' : ∀ u b c, M (read u).1 (read u).2 (b+c) = M (read (shift b u)).1 (read (shift b u)).2 c) :
    kernel (source ν) (process read owner cell M 0) φ =
      fun y => ∫ g, entry φ (owner g) (cell g) (H g) 0 y ∂γ := by
  funext y
  have h (w : Input d B) : process read owner cell M y w = process read owner cell M 0 (shift y w) := by
    simpa only [process,add_zero] using output_shift (owner:=fun u => owner (read u).1)
      (cell:=fun u => cell (read u).1) (total:=fun u => M (read u).1 (read u).2) ho' ha' hm' y 0 w
  have ht := (process_cross hp ho ha hm hc hf hz hv 0 y).1
  simp only [realBit,h] at ht
  exact ht

#print axioms process_mean
#print axioms process_cross
#print axioms process_kernel
end Paper1Tail.PlanarFill
end
