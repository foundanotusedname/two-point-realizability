import Pilot.Paper1Tail.QuartetGroup
import Pilot.Paper1Tail.QuartetSpinCorrelation

/-! Exact intensity expansion of the reserved contribution, for the actual
field of retained requests. The active event only concerns the origin. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Request Paper1Tail.Pairing
open Paper1Tail.QuartetSpin Paper1Tail.QuartetSwitch
noncomputable section
namespace Paper1Tail.Square
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 240000
variable {d K : ℕ} {i j : Fin d} {A L : ℝ} {P : Grid d → ℝ}

def active (i j : Fin d) : Set (Fields d) := {ω | ¬free (tiles i j) ω.1.1 0}

theorem active_meas (hij : i ≠ j) : MeasurableSet (active i j) := by
  simp only [active,← locate_none]
  exact (((locate_meas hij 0).comp (measurable_fst.comp measurable_fst))
    (measurableSet_singleton none)).compl

theorem root_probability (hl : 0 ≤ L) (i j : Fin d) (K : ℕ) (A : ℝ) (P : Grid d → ℝ)
    (g : Kind d) (x : Grid d) : (source d).real (root i j K A L P g x) =
      (source d).real (root i j K A L P g 0) := by
  have h := root_shift hl i j K A P g 0 x
  rw [add_zero] at h
  rw [h,(source_shift x).measureReal_preimage (root_meas _ _ _ _ _ _ _ _).nullMeasurableSet]

variable (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L) (hp : ∀ u, P u ≠ 0 → L ≤ ‖u‖)
include hd hij hl hp

theorem root_cover (K : ℕ) (A : ℝ) (ω : Fields d) :
    Covers (root i j K A L P) (sites i j) 0 (active i j) ω := by
  refine covers_of_roots (key:=fun w x => (allocation i j K A L P w x).1) ?_
    (fun _ _ _ => root_unique hd hij hl hp) (fun _ _ => key_class hd hij hl hp)
  constructor
  · exact root_exists hd hij hl hp
  · rintro ⟨g,hg⟩ hf
    exact root_covered hd hij hl hp hg ((allocation_covered hd hij hl hp K A ω 0).mpr hf)

def reservedPair (i j : Fin d) (K : ℕ) (A L : ℝ) (P : Grid d → ℝ) (y : Grid d) :=
  signedPair (fun w x => (allocation i j K A L P w x).1) (fun w x => (allocation i j K A L P w x).2) 0 y

theorem reserved_integrable (K : ℕ) (A : ℝ) (y : Grid d) :
    Integrable (reservedPair i j K A L P y) (source d) := by
  haveI : IsProbabilityMeasure (inputs d) := by infer_instance
  haveI : IsProbabilityMeasure (source d) := by infer_instance
  exact signedPair_integrable (source d) (measurable_pi_lambda _ fun x => (allocation_meas hd hij hl hp K A x).fst)
    (measurable_pi_lambda _ fun x => (allocation_meas hd hij hl hp K A x).snd)
    (allocation_sign i j K A L P) 0 y

theorem reserved_intensity (K : ℕ) (A : ℝ) (y : Grid d) :
    HasSum (fun g => (source d).real (root i j K A L P g 0) * orderedWeight (sites i j g) (charge g) y)
      (∫ ω in active i j, reservedPair i j K A L P y ω ∂source d) := by
  haveI : IsProbabilityMeasure (inputs d) := by infer_instance
  haveI : IsProbabilityMeasure (source d) := by infer_instance
  refine group_origin (key:=fun w x => (allocation i j K A L P w x).1)
    (sign:=fun w x => (allocation i j K A L P w x).2) (color:=charge) (T:=sites i j)
    (active_meas hij) (root_meas i j K A L P) (root_probability (by linarith : 0 ≤ L) i j K A P)
    (Filter.Eventually.of_forall (root_cover hd hij hl hp K A))
    (measurable_pi_lambda _ fun x => (allocation_meas hd hij hl hp K A x).fst)
    (measurable_pi_lambda _ fun x => (allocation_meas hd hij hl hp K A x).snd)
    (allocation_sign i j K A L P) ?_ y
  filter_upwards with ω
  intro g z hg
  refine ⟨fun a ha => congrArg Prod.snd (all_members hd hij hl hp hg ha).2,?_⟩
  intro a ha b
  rw [((key_class hd hij hl hp hg a).mpr ha),eq_comm,key_class hd hij hl hp hg]

#print axioms active_meas
#print axioms root_probability
#print axioms root_cover
#print axioms reserved_integrable
#print axioms reserved_intensity
end Paper1Tail.Square
end
