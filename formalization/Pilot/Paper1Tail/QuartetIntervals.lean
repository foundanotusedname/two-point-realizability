import Pilot.Paper1Full.AnchorDensity

/-! Disjoint role intervals for a single independent uniform mark. Each
colour has five subintervals for the two types of ordered requests. -/
open MeasureTheory Paper1Full.AnchorDensity
noncomputable section
namespace Paper1Tail.Request
variable {K : ℕ} {p q t : ℝ}

def block {K : ℕ} (c : Fin K) (p : ℝ) := ((K:ℝ) + c.val) * (5*p)
def colour {K : ℕ} (c : Fin K) (p : ℝ) := Set.Ico (block c p) (block c p + 5*p)
def role {K : ℕ} (c : Fin K) (p : ℝ) (i : Fin 5) :=
  Set.Ico (block c p + i.val*p) (block c p + i.val*p + p)

theorem role_colour (c : Fin K) (i : Fin 5) (hp : 0 ≤ p) : role c p i ⊆ colour c p := by
  have h : (i.val:ℝ)+1 ≤ 5 := by exact_mod_cast i.isLt
  exact Set.Ico_subset_Ico (le_add_of_nonneg_right (by positivity)) (by nlinarith)

theorem colour_range (c : Fin K) (hp : 0 ≤ p) : colour c p ⊆ Set.Ico (5*K*p) (10*K*p) := by
  have h : (c.val:ℝ)+1 ≤ K := by exact_mod_cast c.isLt
  unfold colour block
  exact Set.Ico_subset_Ico (by nlinarith [show 0 ≤ (c.val:ℝ)*p by positivity]) (by nlinarith)

theorem separated_colours (c c' : Fin K) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 2*q ≤ p)
    (ht : t ∈ colour c p) (ht' : t ∈ colour c' q) : False := by
  have hl := (colour_range c hp ht).1
  have hu := (colour_range c' hq ht').2
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) K)]

theorem unique_colour {c c' : Fin K} (hp : 0 ≤ p) (ht : t ∈ colour c p)
    (ht' : t ∈ colour c' p) : c = c' := by
  have h (a b : Fin K) (ha : t ∈ colour a p) (hb : t ∈ colour b p) : b ≤ a := by
    by_contra! hl
    have he : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast (show a.val+1 ≤ b.val from hl)
    have h1 := ha.2
    have h2 := hb.1
    unfold block at h1 h2
    nlinarith
  exact le_antisymm (h c' c ht' ht) (h c c' ht ht')

theorem unique_role {c : Fin K} {i j : Fin 5} (hp : 0 ≤ p) (ht : t ∈ role c p i)
    (ht' : t ∈ role c p j) : i = j := by
  have h (a b : Fin 5) (ha : t ∈ role c p a) (hb : t ∈ role c p b) : b ≤ a := by
    by_contra! hl
    have he : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast (show a.val+1 ≤ b.val from hl)
    nlinarith [ha.2,hb.1]
  exact le_antisymm (h j i ht' ht) (h i j ht ht')

theorem interval_prob {a w : ℝ} (hw : 0 ≤ w) (hs : Set.Ico a (a+w) ⊆ Set.Ico (0:ℝ) 1) :
    uniformMark.real (Set.Ico a (a+w)) = w := by
  rw [uniformMark,Measure.real,Measure.restrict_apply measurableSet_Ico,Set.inter_eq_self_of_subset_left hs,
    Real.volume_Ico,add_sub_cancel_left,ENNReal.toReal_ofReal hw]

theorem colour_prob (c : Fin K) (hp : 0 ≤ p) (hb : 10*K*p ≤ 1) :
    uniformMark.real (colour c p) = 5*p := by
  exact interval_prob (by positivity) ((colour_range c hp).trans (Set.Ico_subset_Ico (by positivity) hb))

theorem role_prob (c : Fin K) (i : Fin 5) (hp : 0 ≤ p) (hb : 10*K*p ≤ 1) :
    uniformMark.real (role c p i) = p := by
  exact interval_prob hp ((role_colour c i hp).trans
    ((colour_range c hp).trans (Set.Ico_subset_Ico (by positivity) hb)))

#print axioms role_colour
#print axioms colour_range
#print axioms separated_colours
#print axioms unique_colour
#print axioms unique_role
#print axioms interval_prob
#print axioms colour_prob
#print axioms role_prob
end Paper1Tail.Request
end
