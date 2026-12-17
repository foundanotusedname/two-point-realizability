import Pilot.Paper2Full.RadialVagueLimit

/-! All translations act on the same subsequential limit. The finite laws
may vary with the size of the box. -/
open Set Metric Filter MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped Classical ENNReal Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1800000
variable {d : ℕ}

theorem shift_observed_lim (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    (P : ℕ → Measure (Box (Space d))) [∀ n, IsProbabilityMeasure (P n)]
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (v : Space d)
    {F : Measure (Space d) → ℝ} (hf : Measurable F) {C : ℝ} (hb : ∀ ξ, |F ξ| ≤ C) :
    Tendsto (fun n => (∫ ξ, F (ξ.map (fun z => v+z)) ∂observedLaw A (ψ n+1) (P (ψ n))) -
      (∫ ξ, F ξ ∂observedLaw A (ψ n+1) (P (ψ n)))) atTop (𝓝 0) := by
  let P' (n : ℕ) := P (n-1)
  haveI : ∀ n, IsProbabilityMeasure (P' n) := fun n => by unfold P'; infer_instance
  have h := observed_stationary A ha P' v hf hb
  have ht : Tendsto (fun n => ψ n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (ψ n)) hψ.tendsto_atTop
  simpa only [Function.comp_def,P',Nat.add_sub_cancel] using h.comp ht

theorem limiting_test_invariant (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    (P : ℕ → Measure (Box (Space d))) [∀ n, IsProbabilityMeasure (P n)]
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {Q : Measure (Measure (Space d))}
    (hw : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂observedLaw A (ψ n+1) (P (ψ n))) atTop (𝓝 (∫ ξ, F ξ ∂Q)))
    (v : Space d) {F : Measure (Space d) → ℝ} (hf : Measurable F)
    (hc : Continuous (fun ξ : LocalConfig d => F ξ.val))
    (hv : Continuous (fun ξ : LocalConfig d => F (ξ.val.map (fun z => v+z))))
    {B : ℝ} (hb : ∀ ξ, |F ξ| ≤ B) :
    (∫ ξ, F (ξ.map (fun z => v+z)) ∂Q) = ∫ ξ, F ξ ∂Q := by
  have hg : Measurable (fun ξ : Measure (Space d) => F (ξ.map (fun z => v+z))) :=
    hf.comp (Measure.measurable_map _ (measurable_const.add measurable_id))
  have hl := hw _ hg hv ⟨B,fun ξ => hb _⟩
  have hr := hw _ hf hc ⟨B,hb⟩
  exact sub_eq_zero.mp (tendsto_nhds_unique (hl.sub hr) (shift_observed_lim A ha P hψ v hf hb))

#print axioms shift_observed_lim
#print axioms limiting_test_invariant
end Paper2.Selection
end
