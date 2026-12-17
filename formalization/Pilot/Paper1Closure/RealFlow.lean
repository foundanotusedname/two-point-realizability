import Pilot.Paper1Boxes.PlanePartition
import Pilot.Paper1Phase.FluxReal

/-! The two flows on each coordinate plane are built on the same arrow
field. Their signed divergence is the density, even at irrational density.
Adding the curl and reducing gives an integral discrepancy at every site. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Arrow Paper1.Boxes.OldGroups
open Paper1Phase.FluxReal
noncomputable section
namespace Paper1.Closure.Flow
variable {d : ℕ} {u v : Grid d} {w : Grid d → Bool}

abbrev Edge (d : ℕ) := Grid d × Bool

def raw (u v : Grid d) (φ : ℝ) (w : Grid d → Bool) (x : Grid d) (b : Bool) : ℝ :=
  if w x = b then φ * (ancestors u v w x : ℝ) else 0

def masked (u v : Grid d) (φ : ℝ) (w : Grid d → Bool) (U : Grid d → ℝ) (e : Edge d) : ℝ :=
  center (raw u v φ w e.1 e.2 +
    if e.2 then U e.1 - U (e.1-v) else U (e.1-u) - U e.1)

def div (u v : Grid d) (F : Edge d → ℝ) (x : Grid d) : ℝ :=
  F (x,true) + F (x,false) - F (x-u,true) - F (x-v,false)

theorem raw_div (φ : ℝ) (hd : ∀ y, ¬ alive u v w y) (x : Grid d) :
    raw u v φ w x true + raw u v φ w x false - raw u v φ w (x-u) true -
      raw u v φ w (x-v) false = φ := by
  have hx : raw u v φ w x true + raw u v φ w x false = φ * (ancestors u v w x : ℝ) := by
    cases h : w x <;> simp [raw,h]
  rw [hx,recursion hd x]
  cases ha : w (x-u) <;> cases hb : w (x-v) <;> simp [raw,ha,hb] <;> ring

theorem integral_site (φ : ℝ) (hd : ∀ y, ¬ alive u v w y) (U : Grid d → ℝ) (x : Grid d) :
    ∃ k : ℤ, φ - div u v (masked u v φ w U) x = k := by
  have he := curl_lift _ _ _ _ (U x) (U (x-v)) (U (x-u)) (U (x-u-v)) φ (raw_div φ hd x)
  simpa only [div,masked,if_true,Bool.false_eq_true,if_false,show x-v-u = x-u-v by abel] using he

theorem all_integral (hd : 2 ≤ d) (φ : ℝ) :
    ∀ᵐ w ∂law d, ∀ U : Grid d → ℝ, ∀ x : Grid d, ∃ k : ℤ,
      φ - div (axis d 0) (axis d 1) (masked (axis d 0) (axis d 1) φ w U) x = k := by
  have he := extinction (height hd) (u:=axis d 0) (v:=axis d 1)
    (by norm_num [height,axis]) (by norm_num [height,axis]) (axes_ne hd)
  filter_upwards [he] with a ha
  exact integral_site φ ha

theorem mask_bound (u v : Grid d) (φ : ℝ) (w : Grid d → Bool) (U : Grid d → ℝ) (e : Edge d) :
    |masked u v φ w U e| ≤ 1/2 := center_bound _

theorem mask_shift (u v : Grid d) (φ : ℝ) (w : Grid d → Bool) (U : Grid d → ℝ)
    (z x : Grid d) (b : Bool) :
    masked u v φ (translate z w) (fun i => U (z+i)) (x,b) = masked u v φ w U (z+x,b) := by
  simp only [masked,raw,ancestors_shift,translate,add_sub_assoc]

#print axioms raw
#print axioms masked
#print axioms div
#print axioms raw_div
#print axioms integral_site
#print axioms all_integral
#print axioms mask_bound
#print axioms mask_shift
end Paper1.Closure.Flow
end
