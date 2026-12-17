import Pilot.Paper1Closure.RigidityCut
import Pilot.Paper1Closure.RigidityEnergy

/-! Summed energy of the separated cutoffs in dimension two. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.RiskSummability
open scoped Classical
noncomputable section
namespace Paper1.Closure.Rigidity
variable {n b r : ℕ} {x h : Grid 2}

theorem annulus_energy (T : Finset (Grid 2)) (hh : height h ≤ b) (hr : b < r) :
    (∑ x ∈ T, (cutoff r (x+h) - cutoff r x)^2) ≤ 49*(b:ℝ)^2 := by
  let D := box 2 (3*r)
  let g (x : Grid 2) := (cutoff r (x+h) - cutoff r x)^2
  have h0 : 0 < r := by omega
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast h0
  have h2 : (D.card:ℝ) ≤ 49*(r:ℝ)^2 := by
    rw [show D = box 2 (3*r) from rfl,box_card]
    push_cast
    nlinarith [sq_nonneg ((r:ℝ)-1)]
  calc
    _ = ∑ x ∈ T ∩ D, g x := by
      symm
      refine sum_subset inter_subset_left fun x hx hxd => ?_
      have hx' : 3*r < height x := by
        by_contra! hn
        exact hxd (mem_inter.mpr ⟨hx,(height_box x (3*r)).mpr hn⟩)
      obtain ⟨ha,hb⟩ := cutoff_far hh hr.le hx'
      simp [g,ha,hb]
    _ ≤ ∑ x ∈ D, g x := sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => sq_nonneg _
    _ ≤ ∑ _x ∈ D, ((b:ℝ)/r)^2 := by
      refine sum_le_sum fun x _ => ?_
      unfold g
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (cutoff_lipschitz x hh h0) 2
    _ = (D.card:ℝ) * ((b:ℝ)/r)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 49*(r:ℝ)^2 * ((b:ℝ)/r)^2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = _ := by field_simp; ring

def averagedCut (b n : ℕ) (x : Grid 2) := (∑ i ∈ range n, cutoff (scale b i) x) / n

def cover (b n : ℕ) := box 2 (3*scale b n)

theorem cut_one (hn : 0 < n) (hx : height x ≤ b) : averagedCut b n x = 1 := by
  have he (i : ℕ) : cutoff (scale b i) x = 1 := by
    have hi := scale_large b i
    exact cutoff_plateau (by omega) (by omega)
  simp only [averagedCut,he,sum_const,card_range,nsmul_eq_mul,mul_one,div_self (by positivity : (n:ℝ) ≠ 0)]

theorem cut_beyond (hx : x ∉ cover b n) (hh : height h ≤ b) :
    averagedCut b n (x+h) = 0 ∧ averagedCut b n x = 0 := by
  have hf : 3*scale b n < height x := lt_of_not_ge (mt (height_box x _).mpr hx)
  have he (i : ℕ) (hi : i ∈ range n) : cutoff (scale b i) (x+h) = 0 ∧ cutoff (scale b i) x = 0 := by
    have hg := scale_growth b (mem_range.mp hi)
    exact cutoff_far hh (scale_large b i).le (by omega)
  constructor
  · rw [averagedCut,sum_eq_zero (fun i hi => (he i hi).1),zero_div]
  · rw [averagedCut,sum_eq_zero (fun i hi => (he i hi).2),zero_div]

theorem cut_energy (T : Finset (Grid 2)) (hn : 0 < n) (hh : height h ≤ b) :
    (∑ x ∈ T, (averagedCut b n (x+h) - averagedCut b n x)^2) ≤ 49*(b:ℝ)^2 / n := by
  simp only [averagedCut,← sub_div,← sum_sub_distrib,div_pow,gradient_sum_sq hh]
  rw [← sum_div,sum_comm]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ => annulus_energy T hh (scale_large b i))
    (sq_nonneg (n:ℝ))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)

#print axioms annulus_energy
#print axioms averagedCut
#print axioms cover
#print axioms cut_one
#print axioms cut_beyond
#print axioms cut_energy
end Paper1.Closure.Rigidity
end
