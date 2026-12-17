import Pilot.Paper1Boxes.GreedyLaw
import Pilot.Paper1Boxes.IndependentLayers
import Pilot.Paper1Full.Conservation

/-! Independent fair signs indexed by the absolute group representative.
The grouping may depend on the entire base sample, independently of these signs. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1.Boxes.Greedy
noncomputable section
namespace Paper1Tail.QuartetSpin
set_option maxHeartbeats 1200000
variable {d : ℕ} {Ω : Type}

abbrev Coins (d : ℕ) := Grid d → Bool
abbrev coins (d : ℕ) := iid fair (Grid d)

def spin (b : Bool) : ℝ := if b then 1 else -1

theorem spin_meas : Measurable spin := measurable_of_countable _

theorem spin_square (b : Bool) : spin b * spin b = 1 := by cases b <;> norm_num [spin]

theorem spin_mean (x : Grid d) : (∫ w, spin (w x) ∂coins d) = 0 := by
  have hi : Integrable spin fair := by
    apply (integrable_const (1:ℝ)).mono' spin_meas.aestronglyMeasurable
    exact ae_of_all _ fun b => by cases b <;> norm_num [spin]
  have he : (∫ b, spin b ∂fair) = 0 := by
    rw [integral_fintype _ hi, Fintype.sum_bool]
    simp [Measure.real,bit_prob,spin]
  have h := integral_map (μ:=coins d) (measurable_pi_apply x).aemeasurable
    spin_meas.aestronglyMeasurable
  rw [eval_law] at h
  exact h.symm.trans he

theorem spin_product (x y : Grid d) :
    (∫ w, spin (w x) * spin (w y) ∂coins d) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    simp [spin_square,Measure.real]
  · have he := disjoint_integral fair (fun _ : Unit => x) (fun _ : Unit => y)
      (fun _ _ => h) (fun z => spin (z ())) (spin_meas.comp (measurable_pi_apply ()))
    rw [if_neg h]
    exact he.trans (by rw [spin_mean,zero_mul])

def centered (key : Ω → Grid d → Grid d) (sign : Ω → Grid d → ℝ)
    (z : Ω × Coins d) (x : Grid d) : ℝ := sign z.1 x * spin (z.2 (key z.1 x)) / 2

def output (key : Ω → Grid d → Grid d) (sign : Ω → Grid d → ℝ)
    (z : Ω × Coins d) (x : Grid d) : ℝ := 1/2 + centered key sign z x

def signedPair (key : Ω → Grid d → Grid d) (sign : Ω → Grid d → ℝ)
    (x y : Grid d) (ω : Ω) : ℝ := if key ω x = key ω y then sign ω x * sign ω y else 0

variable {key : Ω → Grid d → Grid d} {sign : Ω → Grid d → ℝ}

theorem output_binary (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1)
    (z : Ω × Coins d) (x : Grid d) : output key sign z x = 0 ∨ output key sign z x = 1 := by
  rcases hs z.1 x with h|h <;> cases hc : z.2 (key z.1 x) <;> norm_num [output,centered,h,hc,spin]

theorem centered_bound (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1)
    (z : Ω × Coins d) (x : Grid d) : ‖centered key sign z x‖ ≤ 1 := by
  rcases hs z.1 x with h|h <;> cases hc : z.2 (key z.1 x) <;> norm_num [centered,h,hc,spin]

variable [MeasurableSpace Ω]

theorem centered_meas (hk : Measurable key) (hs : Measurable sign) (x : Grid d) :
    Measurable (fun z => centered key sign z x) := by
  have h : Measurable (fun p : Coins d × Grid d => p.1 p.2) :=
    measurable_from_prod_countable fun i => measurable_pi_apply i
  have hu : Measurable (fun z : Ω × Coins d => z.2 (key z.1 x)) :=
    h.comp (measurable_snd.prodMk ((measurable_pi_apply x).comp (hk.comp measurable_fst)))
  exact (((measurable_pi_apply x).comp (hs.comp measurable_fst)).mul (spin_meas.comp hu)).div_const _

theorem output_meas (hk : Measurable key) (hs : Measurable sign) :
    Measurable (output key sign) :=
  measurable_pi_lambda _ fun x => measurable_const.add (centered_meas hk hs x)

#print axioms spin_meas
#print axioms spin_square
#print axioms spin_mean
#print axioms spin_product
#print axioms output_binary
#print axioms centered_bound
#print axioms centered_meas
#print axioms output_meas
end Paper1Tail.QuartetSpin
end
