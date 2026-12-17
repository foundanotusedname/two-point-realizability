import Pilot.Paper1Tail.QuartetLabel
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Finite cylinder with strictly increasing reservation marks and prescribed
first-round nominations. Intervals have positive length at every lattice site. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Tail.Pairing
open Paper1Tail.Pivotal (scale)
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d : ℕ}
set_option maxHeartbeats 1200000

def band (n : ℤ) : ℝ := 1 / (1 + Real.exp (-(n:ℝ)))

theorem band_lt {n m : ℤ} (h : n < m) : band n < band m := by
  unfold band
  apply one_div_lt_one_div_of_lt (by positivity)
  exact add_lt_add_left (Real.exp_lt_exp.mpr (neg_lt_neg (show (n:ℝ) < (m:ℝ) by exact_mod_cast h))) _

theorem mark_mass {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (h : a < b) :
    0 < uniformMark (Set.Ioo a b) := by
  rw [uniformMark, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left (show Set.Ioo a b ⊆ Set.Ico (0:ℝ) 1 from
      fun _ h => ⟨ha.trans h.1.le,h.2.trans_le hb⟩),Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)

theorem first_pick (p : Pick d (scale 0)) :
    0 < Measure.infinitePi (pickLaw d) {z | z 0 = p} := by
  let t := fun k : ℕ => {q : Pick d (scale k) | ∃ h : k = 0, (h ▸ q : Pick d (scale 0)) = p}
  have he : t 0 = {p} := by ext x; simp [t]
  have hm : ∀ k ∈ ({0} : Finset ℕ), MeasurableSet (t k) := by
    intro k hk
    rw [mem_singleton.mp hk,he]
    exact measurableSet_singleton _
  have hc : {z : Choices d | z 0 = p} = Set.pi (↑({0} : Finset ℕ)) t := by
    ext z
    simp [Set.pi,he]
  rw [hc,Measure.infinitePi_pi _ hm,prod_singleton,he]
  letI : Nonempty (Pick d (scale 0)) := ⟨originPick d 0⟩
  change 0 < (PMF.uniformOfFintype (Pick d (scale 0))).toMeasure {p}
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact pos_iff_ne_zero.mpr (PMF.mem_support_uniformOfFintype _)

def markSet (i : Fin d) (B : Finset (Grid d)) (p : Grid d → Pick d (scale 0)) (x : Grid d) :
    Set (Input d) := Set.Ioo (band (x i)) (band (x i+1)) ×ˢ
      ((fun w : ℕ → ℝ => w 0) ⁻¹' (if x ∈ B then Set.Ioo 0 (1/2) else Set.Ioo (1/2) 1)) ×ˢ
        {z : Choices d | z 0 = p x}

theorem mark_meas (i : Fin d) (B : Finset (Grid d)) (p : Grid d → Pick d (scale 0)) (x : Grid d) :
    MeasurableSet (markSet i B p x) := by
  apply measurableSet_Ioo.prod
  apply MeasurableSet.prod
  · apply measurable_pi_apply 0
    split <;> exact measurableSet_Ioo
  · exact measurable_pi_apply 0 (measurableSet_singleton _)

theorem mark_pos (i : Fin d) (B : Finset (Grid d)) (p : Grid d → Pick d (scale 0)) (x : Grid d) :
    0 < labelLaw d (markSet i B p x) := by
  rw [labelLaw,markSet,Measure.prod_prod,Measure.prod_prod]
  apply ENNReal.mul_pos
  · apply ne_of_gt
    exact mark_mass (by unfold band; positivity) (one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_pos (-((x i+1:ℤ):ℝ))] :
        (1:ℝ) ≤ 1+Real.exp (-((x i+1:ℤ):ℝ))) |>.trans (by norm_num)) (band_lt (by omega))
  refine mul_ne_zero ?_ (first_pick (p x)).ne'
  have h : MeasurePreserving (fun w : ℕ → ℝ => w 0) (iid uniformMark ℕ) uniformMark :=
    ⟨measurable_pi_apply _,eval_law _ _⟩
  split <;> rw [h.measure_preimage measurableSet_Ioo.nullMeasurableSet] <;> apply ne_of_gt <;> apply mark_mass <;> norm_num

theorem cylinder_pos (i : Fin d) (B S : Finset (Grid d)) (p : Grid d → Pick d (scale 0)) :
    0 < law d (Set.pi (↑S) (markSet i B p)) := by
  rw [law,iid,Measure.infinitePi_pi _ (fun x _ => mark_meas i B p x)]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun x _ => (mark_pos i B p x).ne')

#print axioms band
#print axioms band_lt
#print axioms mark_mass
#print axioms first_pick
#print axioms markSet
#print axioms mark_meas
#print axioms mark_pos
#print axioms cylinder_pos
end Paper1Tail.QuartetSwitch
end
