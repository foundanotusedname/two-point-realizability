import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Relative openness in the probability simplex on displacement classes.
The horizontal representative is `none`, the others have the form `some i`.
The inverse switch probabilities are explicit for every point of the open set. -/
open Set
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {H : Type} [Fintype H]

def coordinates (p : Option H → ℝ) (w t : H → ℝ) : Option H → ℝ
  | none => p none - 4 * ∑ i, w i * t i
  | some i => p (some i) + 4 * w i * t i

theorem coordinates_sum (p : stdSimplex ℝ (Option H)) (w t : H → ℝ) :
    ∑ j, coordinates p.val w t j = 1 := by
  have he := p.property.2
  rw [Fintype.sum_option] at he ⊢
  simp only [coordinates,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  linarith

def region (p : Option H → ℝ) (w : H → ℝ) : Set (stdSimplex ℝ (Option H)) :=
  {q | 0 < q.val none ∧ ∀ i, q.val (some i) ∈ Ioo (p (some i)) (p (some i)+4*w i)}

theorem region_open (p : Option H → ℝ) (w : H → ℝ) : IsOpen (region p w) := by
  let f := fun i : Option H => fun q : stdSimplex ℝ (Option H) => q.val i
  have hc (i : Option H) : Continuous (f i) := (continuous_apply i).comp continuous_subtype_val
  have he : region p w = (f none ⁻¹' Ioi 0) ∩
      ⋂ i, f (some i) ⁻¹' Ioo (p (some i)) (p (some i)+4*w i) := by
    ext q; simp [region,f]
  rw [he]
  exact (isOpen_Ioi.preimage (hc _)).inter
    (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (hc (some i)))

theorem region_nonempty (p : stdSimplex ℝ (Option H)) (hp : 0 < p.val none)
    (w : H → ℝ) (hw : ∀ i, 0 < w i) : (region p.val w).Nonempty := by
  let s := ∑ i, w i
  have hs : 0 ≤ s := Finset.sum_nonneg (fun i _ => (hw i).le)
  let a := p.val none / (p.val none + 4*s)
  let t := fun _ : H => a / 2
  have ha : 0 < a := by unfold a; positivity
  have hb : a ≤ 1 := (div_le_one (by positivity : 0 < p.val none + 4*s)).mpr (by linarith)
  have hc : a*(p.val none + 4*s) = p.val none := div_mul_cancel₀ _ (by positivity)
  have h₀ : 0 < coordinates p.val w t none := by
    simp only [coordinates,t,← Finset.sum_mul]
    change 0 < p.val none - 4 * (s * (a/2))
    nlinarith [mul_pos hp ha]
  have h₁ (i : H) : coordinates p.val w t (some i) ∈ Ioo (p.val (some i)) (p.val (some i)+4*w i) := by
    change p.val (some i) < p.val (some i) + 4*w i*(a/2) ∧ _
    constructor
    · exact lt_add_of_pos_right _ (by have := hw i; positivity)
    · change p.val (some i) + 4*w i*(a/2) < p.val (some i)+4*w i
      exact add_lt_add_left (mul_lt_of_lt_one_right (by have := hw i; positivity) (by linarith)) _
  have hm : coordinates p.val w t ∈ stdSimplex ℝ (Option H) := by
    refine ⟨?_,coordinates_sum p w t⟩
    rintro (_|i)
    · exact h₀.le
    · exact (p.property.1 (some i)).trans (h₁ i).1.le
  exact ⟨⟨_,hm⟩,h₀,h₁⟩

theorem switch_open (p : stdSimplex ℝ (Option H)) (hp : 0 < p.val none)
    (w : H → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ U : Set (stdSimplex ℝ (Option H)), IsOpen U ∧ U.Nonempty ∧ ∀ q ∈ U,
      (∀ j, 0 < q.val j) ∧ ∃ t : H → ℝ, (∀ i, t i ∈ Ioo (0:ℝ) 1) ∧
        q.val none = p.val none - 4 * ∑ i, w i * t i ∧
        ∀ i, q.val (some i) = p.val (some i) + 4 * w i * t i := by
  refine ⟨region p.val w,region_open _ _,region_nonempty p hp w hw,?_⟩
  intro q hq
  let t := fun i => (q.val (some i)-p.val (some i))/(4*w i)
  have ht (i) : t i ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨a,b⟩ := hq.2 i
    have hi := hw i
    exact ⟨div_pos (sub_pos.mpr a) (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩
  have he (i) : q.val (some i) = coordinates p.val w t (some i) := by
    have hn : 4*w i ≠ 0 := by have := hw i; positivity
    simp only [coordinates,t,mul_div_cancel₀ _ hn,add_sub_cancel]
  refine ⟨?_,t,ht,?_,he⟩
  · rintro (_|i)
    · exact hq.1
    · exact (p.property.1 (some i)).trans_lt (hq.2 i).1
  · have h := q.property.2.trans (coordinates_sum p w t).symm
    rw [Fintype.sum_option,Fintype.sum_option] at h
    simp_rw [he] at h
    exact add_right_cancel h

#print axioms coordinates
#print axioms coordinates_sum
#print axioms region
#print axioms region_open
#print axioms region_nonempty
#print axioms switch_open
end Paper1Tail.QuartetSwitch
end
