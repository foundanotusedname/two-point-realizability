import Pilot.Paper1Boxes.Filling
import Pilot.Paper1Full.Resampling
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Realize a legal fixed-count law by an iid layer of finite-valued labels.
A group's reference site reads a single random subset. Distinct references
therefore give the product of their marginal means. -/
open MeasureTheory ProbabilityTheory Finset Paper1Full.Resampling
open scoped Classical ENNReal
noncomputable section
namespace Paper1.Boxes.RandomFilling
set_option maxHeartbeats 1200000
variable {S I : Type} [Fintype S] [DecidableEq S] {k : ℕ} {φ : ℝ} {a : Finset S → ℝ}

theorem mass (ha : Legal k φ a) : ∑ X, ENNReal.ofReal (a X) = 1 := by
  have h : ∑ X, a X = 1 := by simpa [avg] using ha.2.2.1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun X _ => ha.1 X),h,ENNReal.ofReal_one]

def pmf (ha : Legal k φ a) : PMF (Finset S) := PMF.ofFintype _ (mass ha)

variable [MeasurableSpace (Finset S)] [MeasurableSingletonClass (Finset S)]

abbrev law (ha : Legal k φ a) := (pmf ha).toMeasure

theorem law_expect (ha : Legal k φ a) (F : Finset S → ℝ) :
    ∫ X, F X ∂law ha = avg a F := by
  rw [law,PMF.integral_eq_sum,avg]
  exact sum_congr rfl fun X _ => by
    change (ENNReal.ofReal (a X)).toReal • F X = a X * F X
    rw [ENNReal.toReal_ofReal (ha.1 X),smul_eq_mul]

theorem law_count (ha : Legal k φ a) : ∀ᵐ X ∂law ha, X.card = k := by
  rw [ae_iff]
  apply (PMF.toMeasure_apply_eq_zero_iff (pmf ha) _ (Set.to_countable _).measurableSet).mpr
  apply Set.disjoint_left.mpr
  intro X hX hx
  change X.card ≠ k at hx
  change ENNReal.ofReal (a X) ≠ 0 at hX
  apply hX
  rw [ha.2.1 X hx,ENNReal.ofReal_zero]

theorem expect_at (ha : Legal k φ a) (x : I) (F : Finset S → ℝ) :
    (∫ w, F (w x) ∂iid (law ha) I) = avg a F := by
  have h := integral_map (μ:=iid (law ha) I) (measurable_pi_apply x).aemeasurable
    (measurable_of_finite F).aestronglyMeasurable
  rw [eval_law,law_expect] at h
  exact h.symm

theorem one_site (ha : Legal k φ a) (x : I) (i : S) :
    (∫ w, occ i (w x) ∂iid (law ha) I) = φ :=
  (expect_at ha x (occ i)).trans (ha.2.2.2 i)

theorem two_sites (ha : Legal k φ a) (x y : I) (i j : S) :
    (∫ w, occ i (w x) * occ j (w y) ∂iid (law ha) I) - φ^2 =
      if x = y then avg a (fun X => occ i X * occ j X) - φ^2 else 0 := by
  by_cases e : x = y
  · subst y
    rw [if_pos rfl,expect_at ha x (fun X => occ i X * occ j X)]
  rw [if_neg e]
  have h := (independent_labels (law ha) I).indepFun e
  have h' := h.comp (measurable_of_finite (occ i)) (measurable_of_finite (occ j))
  have h1 : Measurable (fun w : I → Finset S => occ i (w x)) :=
    (measurable_of_finite (occ i)).comp (measurable_pi_apply x)
  have h2 : Measurable (fun w : I → Finset S => occ j (w y)) :=
    (measurable_of_finite (occ j)).comp (measurable_pi_apply y)
  have hm : Measurable (fun p : ℝ × ℝ => p.1*p.2) := measurable_fst.mul measurable_snd
  have eq := integral_map (μ:=iid (law ha) I) (h1.prodMk h2).aemeasurable hm.aestronglyMeasurable
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable).mp h'
  rw [hmap,integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x),
    integral_map h1.aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable,
    integral_map h2.aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable] at eq
  change (∫ w, occ i (w x) ∂iid (law ha) I) * (∫ w, occ j (w y) ∂iid (law ha) I) =
    (∫ w, occ i (w x) * occ j (w y) ∂iid (law ha) I) at eq
  rw [← eq,one_site,one_site,pow_two,sub_self]

#print axioms mass
#print axioms pmf
#print axioms law
#print axioms law_expect
#print axioms law_count
#print axioms expect_at
#print axioms one_site
#print axioms two_sites
end Paper1.Boxes.RandomFilling
end
