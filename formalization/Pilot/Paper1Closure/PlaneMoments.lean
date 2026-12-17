import Pilot.Paper1Closure.Faces
import Pilot.Paper1Closure.FluxCount

/-! Edge moments at fixed arrows in the full infinite field of face marks. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.OldGroups Paper1Phase.FluxReal
noncomputable section
namespace Paper1.Closure.Flow
variable {d : ℕ} {u v : Grid d} {e f : Edge d}
local instance : IsProbabilityMeasure uniform := uniform_prob

def positive (u : Grid d) (e : Edge d) := if e.2 then e.1 else e.1-u

def negative (v : Grid d) (e : Edge d) := if e.2 then e.1-v else e.1

theorem face_diff (u v : Grid d) (e : Edge d) :
    positive u e - negative v e = if e.2 then v else -u := by
  rcases e with ⟨x,b⟩
  cases b <;> simp [positive,negative]

theorem diff_ne (L : Grid d →+ ℤ) (hu : L u = 1) (hv : L v = 1) (e : Edge d) :
    positive u e ≠ negative v e := by
  intro h
  have he := congrArg L (face_diff u v e)
  rw [h,sub_self,map_zero] at he
  split at he <;> simp [hu,hv] at he

theorem pair_distinct (L : Grid d →+ ℤ) (hu : L u = 1) (hv : L v = 1) (hne : u ≠ v)
    (h : e ≠ f) : ¬ (positive u e = positive u f ∧ negative v e = negative v f) ∧
    ¬ (positive u e = negative v f ∧ negative v e = positive u f) := by
  constructor
  · rintro ⟨hp,hn⟩
    have hh := face_diff u v e
    rw [hp,hn,face_diff] at hh
    have he := congrArg L hh
    rcases e with ⟨x,b⟩
    rcases f with ⟨y,c⟩
    cases b <;> cases c <;> simp [positive,negative,hu,hv] at hp hn he h <;> aesop
  · rintro ⟨hp,hn⟩
    have hh := face_diff u v e
    rw [hp,hn,← neg_sub,face_diff] at hh
    have he := congrArg L hh
    rcases e with ⟨x,b⟩
    rcases f with ⟨y,c⟩
    cases b <;> cases c <;> simp [hu,hv] at hh he <;> aesop

theorem edge_formula (u v : Grid d) (φ : ℝ) (w : Grid d → Bool) (U : Grid d → ℝ) (e : Edge d) :
    masked u v φ w U e = Faces.edge (raw u v φ w e.1 e.2) (positive u e) (negative v e) U := by
  rcases e with ⟨x,b⟩
  cases b <;> rfl

theorem mask_meas (u v : Grid d) (φ : ℝ) (w : Grid d → Bool) (e : Edge d) :
    Measurable (fun U => masked u v φ w U e) := by
  simp_rw [edge_formula]
  exact Faces.edge_meas _ _ _

theorem mean_zero (L : Grid d →+ ℤ) (hu : L u = 1) (hv : L v = 1)
    (φ : ℝ) (w : Grid d → Bool) (e : Edge d) :
    (∫ U, masked u v φ w U e ∂iid uniform (Grid d)) = 0 := by
  simp_rw [edge_formula]
  exact Faces.edge_mean _ (diff_ne L hu hv _)

theorem pair_moment (L : Grid d →+ ℤ) (hu : L u = 1) (hv : L v = 1) (hne : u ≠ v)
    (φ : ℝ) (w : Grid d → Bool) (e f : Edge d) :
    (∫ U, masked u v φ w U e * masked u v φ w U f ∂iid uniform (Grid d)) =
      (if e = f then 1 else 0 : ℝ) / 12 := by
  simp_rw [edge_formula]
  by_cases he : e = f
  · subst f
    rw [if_pos rfl]
    simp_rw [← sq]
    exact Faces.edge_second _ (diff_ne L hu hv e)
  · rw [if_neg he,zero_div]
    obtain ⟨hp,hq⟩ := pair_distinct L hu hv hne he
    exact Faces.edge_orthogonal _ _ (diff_ne L hu hv e) hp hq

theorem weighted_moment (hd : 2 ≤ d) (φ : ℝ) (w : Grid d → Bool) (S : Finset (Edge d))
    (a b : Edge d → ℝ) :
    let F := masked (axis d 0) (axis d 1) φ w
    (∫ U, (∑ e ∈ S, a e * F U e) * (∑ f ∈ S, b f * F U f) ∂iid uniform (Grid d)) =
      (∑ e ∈ S, a e * b e)/12 := by
  intro F
  apply flux_covariance (μ:=iid uniform (Grid d)) S (fun e U => F U e) a b
  · intro i _ j _
    apply (integrable_const (1:ℝ)).mono'
    · exact ((mask_meas _ _ _ _ i).mul (mask_meas _ _ _ _ j)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun U => ?_
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (mask_bound _ _ _ _ U i) (mask_bound _ _ _ _ U j) (abs_nonneg _)
        (by norm_num)).trans (by norm_num)
  · intro i _ j _
    exact pair_moment (height hd) (by norm_num [height,axis]) (by norm_num [height,axis])
      (axes_ne hd) φ w i j

#print axioms positive
#print axioms negative
#print axioms face_diff
#print axioms diff_ne
#print axioms pair_distinct
#print axioms edge_formula
#print axioms mask_meas
#print axioms mean_zero
#print axioms pair_moment
#print axioms weighted_moment
end Paper1.Closure.Flow
end
