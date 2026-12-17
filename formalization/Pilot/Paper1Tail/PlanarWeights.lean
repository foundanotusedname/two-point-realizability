import Pilot.Paper1Tail.PlanarLower

/-! Bounds on the weights before normalizing a table. The area factors
of one source and three recipients cancel the full eighth radial power. -/
open MeasureTheory Set Metric Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar

def exitWeight (a b : ℝ) := a/(1-a/b)

theorem exitWeight_range {a b : ℝ} (ha : 0 < a) (hb : 2*a ≤ b) :
    a ≤ exitWeight a b ∧ exitWeight a b ≤ 2*a := by
  have hb' : 0 < b := by linarith
  have ht : a/b ≤ 1/2 := (div_le_iff₀ hb').mpr (by linarith)
  have hq : 0 ≤ a/b := by positivity
  have hp : 0 < 1-a/b := by linarith
  rw [exitWeight,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> nlinarith

theorem exitWeight_cancel {a b : ℝ} (ha : 0 < a) (hb : 2*a ≤ b) :
    (1-a/b)*exitWeight a b*a⁻¹ = 1 := by
  have hb' : 0 < b := by linarith
  have ht : a/b ≤ 1/2 := (div_le_iff₀ hb').mpr (by linarith)
  have hp : 0 < 1-a/b := by linarith
  rw [exitWeight,mul_div_cancel₀ _ hp.ne',mul_inv_cancel₀ ha.ne']

def mass4 (w : ℝ) (v : Fin 3 → ℝ) := w * ∏ i, v i

theorem mass4_bounds {s c C w : ℝ} {v : Fin 3 → ℝ} (hc : 0 < c)
    (ha : c*s^2 ≤ w ∧ w ≤ C*s^2)
    (hb : ∀ i, c*(100*s)^2 ≤ v i ∧ v i ≤ C*(100*s)^2) :
    (c^4*100^6)*s^8 ≤ mass4 w v ∧ mass4 w v ≤ (C^4*100^6)*s^8 := by
  have hw := (show 0 ≤ c*s^2 by positivity).trans ha.1
  have hv (i) := (show 0 ≤ c*(100*s)^2 by positivity).trans (hb i).1
  have h₁ : (c*(100*s)^2)^3 ≤ ∏ i, v i := by
    simpa using Finset.prod_le_prod (s:=Finset.univ) (f:=fun _ : Fin 3 => c*(100*s)^2)
      (g:=v) (fun _ _ => by positivity) (fun i _ => (hb i).1)
  have h₂ : (∏ i, v i) ≤ (C*(100*s)^2)^3 := by
    simpa using Finset.prod_le_prod (s:=Finset.univ) (g:=fun _ : Fin 3 => C*(100*s)^2)
      (f:=v) (fun i _ => hv i) (fun i _ => (hb i).2)
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul ha.1 h₁ (by positivity) hw)
    ring
  · refine le_trans (mul_le_mul ha.2 h₂ (Finset.prod_nonneg (fun i _ => hv i)) (hw.trans ha.2)) (le_of_eq ?_)
    ring

theorem scaled_upper {s J C w ε : ℝ} {x : Plane} {y : Triangle} (hs : 0 < s) (hj : 0 < J)
    (hw : w ≤ C*s^8) (hw' : 0 ≤ w) :
    0 ≤ w * candidate ε (J*s) x y ∧ w * candidate ε (J*s) x y ≤ 99*C*height ε/J^8 := by
  have h := candidate_bounds ε (mul_pos hj hs) x y
  refine ⟨mul_nonneg hw' h.1,(mul_le_mul hw h.2 h.1 (hw'.trans hw)).trans_eq ?_⟩
  field_simp
  ring

theorem scaled_lower {s J c w ε δ : ℝ} {x : Plane} {y : Triangle} (hs : 0 < s) (hj : 0 < J)
    (hc : 0 < c) (hw : c*s^8 ≤ w) (hd : 0 < δ) (hd' : δ ≤ 1) (he : δ ≤ ε)
    (hy : ∀ i, dist (y i) (x + (2*(J*s)) • equilateral i) ≤ δ * (J*s)) :
    c * δ * height ε / (3^9 * J^8) ≤ w * candidate ε (J*s) x y := by
  have h := candidate_lower (mul_pos hj hs) hd hd' he hy
  have hh : 0 ≤ height ε := by unfold height; positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul hw h (by positivity) ((by positivity : 0 ≤ c*s^8).trans hw))
  field_simp
  ring

#print axioms exitWeight_range
#print axioms exitWeight_cancel
#print axioms mass4_bounds
#print axioms scaled_upper
#print axioms scaled_lower
end Paper1Tail.Planar
end
