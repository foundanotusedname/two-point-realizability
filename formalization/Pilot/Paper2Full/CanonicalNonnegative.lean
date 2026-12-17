import Pilot.Paper2Full.CanonicalStratumLower
import Pilot.Paper2Full.CanonicalEntropy
import Pilot.Paper2Full.CanonicalFiniteReference
import Pilot.Paper2Full.DensityControl

/-! Choice of constants is uniform in the window. We compare the same
measurable test on both sides of the canonical equation and derive a
necessary sign condition on the trial interaction. -/
open MeasureTheory Set Filter Real Paper3.PoissonMarked Paper2.PairProcess Paper2.WindowGNZ Paper2.Rare
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2700000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}

theorem eighth_threshold {M : ℝ≥0∞} (hf : M ≠ ∞) :
    ∃ b : ℝ, 0 < b ∧ M ≤ ENNReal.ofReal (b/8) := by
  refine ⟨8 * (M.toReal+1),by positivity,?_⟩
  rw [show 8 * (M.toReal+1) / 8 = M.toReal+1 by ring]
  exact (ENNReal.ofReal_toReal hf).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))

theorem cost_threshold (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) (hiq : (∫⁻ u, q u) ≠ ∞) :
    ∃ L : ℝ, 0 < L ∧ (∫⁻ u, q u * ENNReal.ofReal (ρ^2 * (1+α*targetKernel k u))) ≤ ENNReal.ofReal (L/8) := by
  obtain ⟨_,C,_,hC,hg⟩ := near_target_bounds (g:=fun u => 1+α*targetKernel k u)
    hr ha hs hc hn (δ:=0) (by norm_num) (ae_of_all _ fun _ => by simp)
  apply eighth_threshold
  have hh : (∫⁻ u, q u * ENNReal.ofReal (ρ^2 * (1+α*targetKernel k u))) ≤ ∫⁻ u, C * q u := by
    apply lintegral_mono_ae
    filter_upwards [hg] with u hu
    rw [mul_comm]
    exact mul_le_mul' hu.2 le_rfl
  rw [lintegral_const_mul' _ _ hC] at hh
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hiq) hh

theorem trial_on_cubes (hs : Continuous k) (hc : HasCompactSupport k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      trial k ≤ ENNReal.ofReal C • volume.restrict (cube d ((n:ℝ)+1)) := by
  obtain ⟨R,_,hR⟩ := cube_support hc
  obtain ⟨C,hC,hd⟩ := trial_dominated hs hc (cube_open _).measurableSet hR
  refine ⟨C,hC,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
    (eventually_ge_atTop R)] with n hn
  change R ≤ (n:ℝ) at hn
  have hsub : cube d R ⊆ cube d ((n:ℝ)+1) := by
    intro x hx
    exact Metric.ball_subset_ball (by linarith : R/2 ≤ ((n:ℝ)+1)/2) hx
  refine hd.trans (Measure.le_iff.mpr fun t _ => ?_)
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul' le_rfl (Measure.restrict_mono hsub le_rfl t)

theorem canonical_nonnegative [NeZero d] (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k)
    (hc : HasCompactSupport k) (hn : ∀ x, 0 ≤ k x) (hk : (∫ x, k x) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hep : ∀ x, p (-x) = p x) (heq : ∀ x, q (-x) = q x)
    (hip : (∫⁻ u, p u) ≠ ∞) (hiq : (∫⁻ u, q u) ≠ ∞)
    (hu : ∀ R : ℝ, 0 < R → ∃ M, Specification P Z p q (cube d R) M) :
    0 ≤ ∫ u, signedPotential p q u * targetKernel k u := by
  by_contra! hneg
  let a := -(∫ u, signedPotential p q u * targetKernel k u)
  have hA : 0 < a := neg_pos.mpr hneg
  have he : (∫ u, signedPotential p q u * targetKernel k u) = -a := (neg_neg _).symm
  haveI : IsProbabilityMeasure (trial k) := trial_probability hs hc hn hk
  obtain ⟨B,hB,eB,uB⟩ := trial_exterior_version (Ω:=Ω) (trial k) hp
  obtain ⟨W,hW,eW⟩ := cost_version hq
  obtain ⟨b,hb,ub⟩ := eighth_threshold (ENNReal.mul_ne_top hip (show ENNReal.ofReal ρ ≠ ∞ from ENNReal.ofReal_ne_top))
  obtain ⟨L,hL,uL⟩ := cost_threshold hr ha hs hc hn hiq
  obtain ⟨C,hC,hD⟩ := trial_on_cubes hs hc
  have hr' : 0 < ρ/2 := by positivity
  have hθ : 0 < (ρ/2)^2/8 := by positivity
  have htail := (growing_cubes d).eventually (eventual_ratio hA hr' C b L)
  have hvar := (growing_cubes d).eventually (eventually_ge_atTop ((ρ+ρ^2*α)/((ρ/2)^2/8)))
  obtain ⟨n,hd,⟨hu1,hu2⟩,hv⟩ := (hD.and (htail.and hvar)).exists
  let R := (n:ℝ)+1
  have hR : 0 < R := by unfold R; positivity
  have hS : MeasurableSet (cube d R) := (cube_open _).measurableSet
  obtain ⟨hpos,hfin⟩ := cube_volume (d:=d) hR
  have hsmall : (ρ+ρ^2*α)/(volume (cube d R)).toReal ≤ (ρ/2)^2/8 := by
    rw [div_le_iff₀ (ENNReal.toReal_pos hpos.ne' hfin.ne),mul_comm ((ρ/2)^2/8) _]
    exact (div_le_iff₀ hθ).mp hv
  obtain ⟨N,hN⟩ := hu R hR
  have hvB := (uB _ _ _ _ h (cube d R)).trans ub
  have hlow := stratum_event_lower hr ha.le hs hc hn hk h hS hpos hfin.ne hsmall hN.1
    (hN.2.1.mono fun _ hx => hx.1) hq hB hW eW hb hL hvB uL
  have hhigh := stratum_event_upper hs hc hn hk h hfin hpos hC hd hp hq hep heq hip hiq
    hB hW eB eW hA hr' hL.le hb.le he hu1 hu2 hN
  exact (not_lt_of_ge hhigh) hlow

#print axioms eighth_threshold
#print axioms cost_threshold
#print axioms trial_on_cubes
#print axioms canonical_nonnegative
end Paper2.Canonical
end
