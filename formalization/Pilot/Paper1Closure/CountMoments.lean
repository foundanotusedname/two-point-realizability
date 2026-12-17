import Pilot.Paper1Closure.PlaneMoments

/-! Conditional count covariance given the arrows. The estimates are
uniform in the arrows and depend only on the geometry of the two sets. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.OldGroups Paper1Phase.FluxReal
noncomputable section
namespace Paper1.Closure.Flow
variable {d : ℕ}
local instance : IsProbabilityMeasure uniform := uniform_prob

def weight (u v : Grid d) (A : Finset (Grid d)) (e : Edge d) : ℝ :=
  if e ∈ edges u v A then sign A Prod.fst (target u v) e else 0

theorem count_diff (u v : Grid d) (A : Finset (Grid d)) (φ : ℝ) (F : Edge d → ℝ)
    {S : Finset (Edge d)} (hs : edges u v A ⊆ S) :
    fluxCount u v φ A F - φ*A.card = -(∑ e ∈ S, weight u v A e * F e) := by
  have he : (∑ e ∈ S, weight u v A e * F e) = net (edges u v A) A Prod.fst (target u v) F := by
    rw [← sum_subset hs (fun e _ h => by simp [weight,h])]
    exact sum_congr rfl (fun e h => by rw [weight,if_pos h])
  rw [he,fluxCount]
  ring

def between (u v : Grid d) (A B : Finset (Grid d)) :=
  (edges u v A ∪ edges u v B).filter fun e =>
    (e.1 ∈ A ∧ target u v e ∈ B) ∨ (e.1 ∈ B ∧ target u v e ∈ A)

theorem sign_off (u v : Grid d) (A : Finset (Grid d)) (e : Edge d) :
    weight u v A e = sign A Prod.fst (target u v) e := by
  unfold weight
  split
  next => rfl
  next he =>
    have hx : e.1 ∉ A := fun h => he (incident A h e.2).1
    have hy : target u v e ∉ A := by
      intro h
      have hm := (incident (u:=u) (v:=v) A h e.2).2
      apply he
      simpa only [target,add_sub_cancel_right,Prod.mk.eta] using hm
    simp [sign,hx,hy]

theorem weight_cross (u v : Grid d) {A B : Finset (Grid d)} (h : Disjoint A B) :
    (∑ e ∈ edges u v A ∪ edges u v B, weight u v A e * weight u v B e) =
      -((between u v A B).card:ℝ) := by
  unfold between
  rw [← sum_boole,← sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [sign_off,sign_off]
  have hx : e.1 ∈ A → e.1 ∉ B := fun ha => disjoint_left.mp h ha
  have hy : target u v e ∈ A → target u v e ∉ B := fun ha => disjoint_left.mp h ha
  unfold sign
  split_ifs <;> norm_num <;> tauto

theorem weight_self (u v : Grid d) (A : Finset (Grid d)) :
    (∑ e ∈ edges u v A, weight u v A e * weight u v A e) = (boundarySize u v A:ℝ) := by
  unfold boundarySize boundary
  rw [← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  rw [sign_off]
  unfold sign
  by_cases hx : e.1 ∈ A <;> by_cases hy : target u v e ∈ A <;> norm_num [hx,hy]

theorem count_covariance (hd : 2 ≤ d) (φ : ℝ) (w : Grid d → Bool)
    (A B : Finset (Grid d)) {S : Finset (Edge d)}
    (ha : edges (axis d 0) (axis d 1) A ⊆ S) (hb : edges (axis d 0) (axis d 1) B ⊆ S) :
    let u := axis d 0
    let v := axis d 1
    let K := fun D U => fluxCount u v φ D (masked u v φ w U)
    (∫ U, (K A U - φ*A.card)*(K B U - φ*B.card) ∂iid uniform (Grid d)) =
      (∑ e ∈ S, weight u v A e * weight u v B e)/12 := by
  intro u v K
  refine Eq.trans ?_ (weighted_moment hd φ w S (weight u v A) (weight u v B))
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  exact (congrArg₂ (fun x y : ℝ => x*y) (count_diff u v A φ (masked u v φ w U) ha)
    (count_diff u v B φ (masked u v φ w U) hb)).trans (neg_mul_neg _ _)

theorem count_variance (hd : 2 ≤ d) (φ : ℝ) (w : Grid d → Bool) (A : Finset (Grid d)) :
    let u := axis d 0
    let v := axis d 1
    (∫ U, (fluxCount u v φ A (masked u v φ w U) - φ*A.card)^2 ∂iid uniform (Grid d)) =
      (boundarySize u v A:ℝ)/12 := by
  intro u v
  have hh := count_covariance hd φ w A A (S:=edges u v A) (Subset.refl _) (Subset.refl _)
  simpa only [u,v,sq,weight_self] using hh

theorem count_cross (hd : 2 ≤ d) (φ : ℝ) (w : Grid d → Bool) {A B : Finset (Grid d)}
    (h : Disjoint A B) :
    let u := axis d 0
    let v := axis d 1
    let K := fun D U => fluxCount u v φ D (masked u v φ w U)
    (∫ U, (K A U - φ*A.card)*(K B U - φ*B.card) ∂iid uniform (Grid d)) =
      -((between u v A B).card:ℝ)/12 := by
  intro u v K
  have hh := count_covariance hd φ w A B (S:=edges u v A ∪ edges u v B)
    (subset_union_left) (subset_union_right)
  simpa only [u,v,K,weight_cross _ _ h] using hh

theorem count_mean (hd : 2 ≤ d) (φ : ℝ) (w : Grid d → Bool) (A : Finset (Grid d)) :
    let u := axis d 0
    let v := axis d 1
    (∫ U, fluxCount u v φ A (masked u v φ w U) ∂iid uniform (Grid d)) = φ*A.card := by
  intro u v
  let F := masked u v φ w
  let μ := iid uniform (Grid d)
  let g := fun e U => sign A Prod.fst (target u v) e * F U e
  have hi (e : Edge d) : Integrable (g e) μ := by
    apply Integrable.const_mul
    exact (integrable_const (1/2:ℝ)).mono' (mask_meas u v φ w e).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact mask_bound _ _ _ _ _ _)
  have hz (e : Edge d) : (∫ U, g e U ∂μ) = 0 := by
    have he := mean_zero (height hd) (u:=axis d 0) (v:=axis d 1)
      (by norm_num [height,axis]) (by norm_num [height,axis]) φ w e
    change (∫ U, F U e ∂μ) = 0 at he
    unfold g
    rw [integral_const_mul,he,mul_zero]
  change (∫ U, φ*A.card - (∑ e ∈ edges u v A, g e U) ∂μ) = _
  rw [integral_sub (integrable_const _) (integrable_finset_sum _ (fun e _ => hi e)),
    integral_finset_sum _ (fun e _ => hi e)]
  simp [hz]

#print axioms count_mean
#print axioms weight
#print axioms count_diff
#print axioms between
#print axioms sign_off
#print axioms weight_cross
#print axioms weight_self
#print axioms count_covariance
#print axioms count_variance
#print axioms count_cross
end Paper1.Closure.Flow
end
