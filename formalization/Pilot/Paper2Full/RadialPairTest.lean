import Pilot.Paper2Full.RadialForbidden

/-! An ordered pair of distinct particle indices is one of the terms
in the second factorial statistic, even when particle positions coincide.
The reference measure for the two shifted positions is bounded by the
unrestricted product of Lebesgue measures, independently of the shift. -/
open Set MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2100000
variable {d n : ℕ}

theorem ordered_pair_term {E : Type} (x : Fin n → E) {a b : Fin n} (hab : a ≠ b)
    (f : E × E → ℝ≥0∞) : f (x a, x b) ≤ ordered 2 n (fun y => f (y 0, y 1)) x := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hab.symm
    cases n with
    | zero => exact Fin.elim0 k
    | succ n =>
      have he : x b = rest a x k := congrArg x hk.symm
      simp only [ordered,Fin.cons_zero,Fin.cons_one]
      refine le_trans ?_ (Finset.single_le_sum (f:=fun i => ∑ j, f (x i,rest i x j))
        (fun _ _ => zero_le _) (Finset.mem_univ a))
      rw [he]
      exact Finset.single_le_sum (f:=fun j => f (x a,rest a x j))
        (fun _ _ => zero_le _) (Finset.mem_univ k)

theorem shifted_product_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (hμ : μ ≤ volume) (t : Space d) {f : Space d × Space d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f (y 0-t,y 1-t) ∂tuples μ 2) ≤
      ∫⁻ p, f p ∂(volume.prod volume) := by
  let g : Space d × Space d → ℝ≥0∞ := fun p => f (p.1-t,p.2-t)
  have hg : Measurable g := hf.comp ((measurable_fst.sub measurable_const).prodMk
    (measurable_snd.sub measurable_const))
  have ht := measurePreserving_sub_right (volume : Measure (Space d)) t
  calc
    _ = ∫⁻ p, g p ∂μ.prod μ := (measurePreserving_finTwoArrow μ).lintegral_comp hg
    _ ≤ ∫⁻ p, g p ∂(volume.prod volume) := by
      rw [lintegral_prod _ hg.aemeasurable,lintegral_prod _ hg.aemeasurable]
      exact lintegral_mono' hμ (fun _ => lintegral_mono' hμ le_rfl)
    _ = _ := by
      rw [lintegral_prod _ hg.aemeasurable,lintegral_prod _ hf.aemeasurable]
      refine Eq.trans ?_ (ht.lintegral_comp (hf.lintegral_prod_right' (ν:=volume)))
      apply lintegral_congr
      intro a
      have hfa : Measurable (fun b => f (a-t,b)) := hf.comp (measurable_const.prodMk measurable_id)
      exact ht.lintegral_comp hfa

theorem repulsive_pair_test (μ : Measure (Space d)) [IsFiniteMeasure μ] (hμ : μ ≤ volume)
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) (t : Space d)
    {f : Space d × Space d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ordered 2 x.1 (fun y => f (y 0-t,y 1-t)) x.2 ∂law μ z (fun _ => 1) (repulsion v)) ≤
      z^2 * ∫⁻ p, f p ∂(volume.prod volume) := by
  obtain ⟨hm,hs,hk⟩ := repulsion_data hv hr
  have hF : Measurable (fun y : Fin 2 → Space d => f (y 0-t,y 1-t)) :=
    hf.comp (((measurable_pi_apply 0).sub measurable_const).prodMk
      ((measurable_pi_apply 1).sub measurable_const))
  refine (law_domination μ hz measurable_const hm hs (fun _ => le_rfl) hk 2 hF).trans ?_
  refine mul_le_mul' le_rfl (le_trans (lintegral_mono ?_) (shifted_product_bound μ hμ t hf))
  intro y
  exact mul_le_of_le_one_left' (by simpa [pairs,Fin.prod_univ_two] using hk (y 0) (y 1))

#print axioms ordered_pair_term
#print axioms shifted_product_bound
#print axioms repulsive_pair_test
end Paper2.Selection
end
