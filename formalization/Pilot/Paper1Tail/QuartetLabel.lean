import Pilot.Paper1Tail.QuartetStage
import Pilot.Paper1Tail.QuartetIndependence
import Pilot.Paper1Tail.PivotalStream
import Mathlib.Probability.Distributions.Uniform

/-! An iid source with a reservation mark, independent scale marks, and
independent uniform nominations on each finite displacement cube. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.AnchorDensity Paper1Full.RiskSummability Paper1Tail.Reserve
open Paper1Tail.Pivotal (scale scale_pos)
noncomputable section
namespace Paper1Tail.Pairing
variable {d : ℕ}

abbrev Choices (d : ℕ) := (k : ℕ) → Pick d (scale k)
abbrev Input (d : ℕ) := ℝ × (ℕ → ℝ) × Choices d
abbrev Sample (d : ℕ) := Grid d → Input d

def originPick (d k : ℕ) : Pick d (scale k) :=
  (⟨0,cube_zero d (scale_pos k)⟩,⟨0,cube_zero d (scale_pos k)⟩)

instance input_nonempty (d : ℕ) : Nonempty (Input d) := ⟨(0,fun _ => 0,originPick d)⟩

abbrev pickLaw (d k : ℕ) : Measure (Pick d (scale k)) :=
  letI : Nonempty (Pick d (scale k)) := ⟨originPick d k⟩
  (PMF.uniformOfFintype (Pick d (scale k))).toMeasure

abbrev labelLaw (d : ℕ) := uniformMark.prod ((iid uniformMark ℕ).prod (Measure.infinitePi (pickLaw d)))
abbrev law (d : ℕ) := iid (labelLaw d) (Grid d)

def seed (ω : Sample d) (x : Grid d) := (ω x).1
def ranking (ω : Sample d) (k : ℕ) (x : Grid d) := (ω x).2.1 k
def nominees (ω : Sample d) (k : ℕ) (x : Grid d) := (ω x).2.2 k

theorem seed_meas : Measurable (seed (d:=d)) :=
  measurable_pi_lambda _ fun x => (measurable_pi_apply x).fst

theorem nominees_meas (k : ℕ) : Measurable (fun ω : Sample d => nominees ω k) :=
  measurable_pi_lambda _ fun x => (measurable_pi_apply k).comp (measurable_pi_apply x).snd.snd

theorem ranking_law (d k : ℕ) : MeasurePreserving (fun ω : Sample d => ranking ω k)
    (law d) (iid uniformMark (Grid d)) := by
  have h1 : MeasurePreserving (fun a : Input d => a.2) (labelLaw d)
      ((iid uniformMark ℕ).prod (Measure.infinitePi (pickLaw d))) :=
    ⟨measurable_snd,by rw [labelLaw,Measure.map_snd_prod,measure_univ,one_smul]⟩
  have h2 : MeasurePreserving Prod.fst ((iid uniformMark ℕ).prod (Measure.infinitePi (pickLaw d)))
      (iid uniformMark ℕ) := ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have h3 : MeasurePreserving (fun a : ℕ → ℝ => a k) (iid uniformMark ℕ) uniformMark :=
    ⟨measurable_pi_apply _,eval_law _ _⟩
  exact iid_action (labelLaw d) uniformMark (fun _ : Grid d => fun a => a.2.1 k)
    (fun _ => h3.comp (h2.comp h1))

theorem sample_shift (b : Grid d) : MeasurePreserving (shift b) (law d) (law d) :=
  ⟨shift_meas b,injective_law (labelLaw d) (fun i => b+i) (fun _ _ h => add_left_cancel h)⟩

#print axioms seed_meas
#print axioms nominees_meas
#print axioms ranking_law
#print axioms sample_shift
end Paper1Tail.Pairing
end
