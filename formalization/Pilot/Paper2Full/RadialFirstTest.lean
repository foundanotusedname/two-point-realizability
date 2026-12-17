import Pilot.Paper2Full.RadialLocalCount
import Pilot.Paper2Full.RadialForbidden
import Pilot.Paper2Full.RadialOriginAverage
import Pilot.Paper2Full.RadialView

/-! The expected number of particles outside the interior is bounded
by activity times the volume of the omitted layer. The count includes
all indices, even those in a null set outside the physical box. -/
open Set MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ
open scoped Classical ENNReal Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2100000
variable {d n : ℕ}

theorem first_count_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) {B : Set (Space d)} (hB : MeasurableSet B) :
    (∫⁻ x, (localN B x.2:ℝ≥0∞) ∂law μ z (fun _ => 1) (repulsion v)) ≤ z * μ B := by
  obtain ⟨hm,hs,hk⟩ := repulsion_data hv hr
  have h := law_domination μ hz measurable_const hm hs (fun _ => le_rfl) hk 1 (localTest_meas hB 1)
  have hpair (y : Fin 1 → Space d) : pairs (repulsion v) y = 1 := by simp [pairs]
  simp only [local_ordered,Nat.descFactorial_one,pow_one,hpair,one_mul] at h
  have hi : (∫⁻ y, localTest B 1 y ∂tuples μ 1) = μ B := by
    unfold localTest tuples
    rw [lintegral_indicator_one (MeasurableSet.univ_pi fun _ => hB),Measure.pi_pi]
    simp
  rwa [hi] at h

theorem layer_count_bound {S G : Set (Space d)} (hg : MeasurableSet G)
    [IsFiniteMeasure (volume.restrict S)] {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ}
    (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) :
    (∫⁻ x, (localN Gᶜ x.2:ℝ≥0∞) ∂law (volume.restrict S) z (fun _ => 1) (repulsion v)) ≤
      z * volume (S \ G) := by
  have h := first_count_bound (volume.restrict S) hz hv hr hg.compl
  rwa [Measure.restrict_apply hg.compl,inter_comm,← diff_eq] at h

theorem localN_decomposition (G : Set (Space d)) (x : Fin n → Space d) :
    (n:ℝ≥0∞) = (localN G x:ℝ≥0∞) + (localN Gᶜ x:ℝ≥0∞) := by
  have hn : n = localN G x + localN Gᶜ x := by
    unfold localN
    rw [← Finset.sum_add_distrib]
    refine (show n = ∑ _i : Fin n, (1:ℕ) by simp).trans (Finset.sum_congr rfl ?_)
    intro i _
    by_cases hi : x i ∈ G <;> simp [hi]
  exact_mod_cast hn

theorem local_count_measurable {G : Set (Space d)} (hg : MeasurableSet G) :
    Measurable (fun x : Box (Space d) => (localN G x.2:ℝ≥0∞)) := by
  have h := test_meas (G:=fun n x => ordered 1 n (localTest G 1) x)
    (fun n => ordered_section_meas 1 n (localTest_meas hg 1))
  simp only [local_ordered,Nat.descFactorial_one] at h
  exact h

theorem interior_total_bound {S G : Set (Space d)} (hg : MeasurableSet G)
    [IsFiniteMeasure (volume.restrict S)] {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ}
    (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) :
    let P := law (volume.restrict S) z (fun _ => 1) (repulsion v)
    (∫⁻ x, (x.1:ℝ≥0∞) ∂P) ≤ (∫⁻ x, (localN G x.2:ℝ≥0∞) ∂P) + z * volume (S \ G) := by
  intro P
  have he (x : Box (Space d)) : (x.1:ℝ≥0∞) = (localN G x.2:ℝ≥0∞) + (localN Gᶜ x.2:ℝ≥0∞) :=
    localN_decomposition G x.2
  simp_rw [he]
  rw [lintegral_add_left (local_count_measurable hg)]
  exact add_le_add le_rfl (layer_count_bound hg hz hv hr)

#print axioms first_count_bound
#print axioms layer_count_bound
#print axioms localN_decomposition
#print axioms local_count_measurable
#print axioms interior_total_bound
end Paper2.Selection
end
