import Pilot.Paper2Full.CanonicalShiftRigidity
import Pilot.Paper2Full.CanonicalIntegrable

/-! The equality case of the insertion comparison would make the mixed
moment with the target kernel independent of the displacement. Its actual
value decays to the uncorrelated value and has strictly positive excess at
zero. This excludes equality without conditioning on an invariant field. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.WindowGNZ Paper2.Rare Real
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2300000
variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {σ : Measure (Measure (Space d))} [IsFiniteMeasure σ]
  {V : Space d × Measure (Space d) → ℝ} {ρ α : ℝ} {k : Space d → ℝ}
  {p q : Space d → ℝ≥0∞}

omit [NeZero d] in
theorem target_mixed_at (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u)) (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (t : Space d) :
    ∀ᵐ a ∂volume, (∫ ξ, exp (-V (a,ξ)) * (energySum
      (fun x => ENNReal.ofReal (targetKernel k x)) (t+a) ξ).toReal ∂σ) =
        ρ^2 * ((∫ u, targetKernel k u) + α * shiftedPair (targetKernel k) k t) := by
  let w := targetKernel k
  let W := fun x => ENNReal.ofReal (w x)
  have hw : Measurable w := (targetKernel_continuous hs hc).measurable
  have hwi : Integrable w volume := targetKernel_integrable (hs.integrable_of_hasCompactSupport hc)
  have hwp : ∀ x, 0 ≤ w x := targetKernel_nonneg hn
  have hW : Measurable W := hw.ennreal_ofReal
  have hfin : (∫⁻ x, W x) ≠ ∞ := by
    unfold W
    rw [← ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ hwp)]
    exact ENNReal.ofReal_ne_top
  obtain ⟨_,C,_,hC,hg⟩ := near_target_bounds (g:=fun u => 1+α*targetKernel k u)
    hr ha hs hc hn (δ:=0) (by norm_num) (ae_of_all _ fun _ => by simp)
  have hpt := translated_weight_finite hW hfin hC (hg.mono fun _ h' => h'.2) t
  let f := fun x => W (t+x)
  have hf : Measurable f := hW.comp (measurable_const.add measurable_id)
  have hj : (∫⁻ u, (0:ℝ≥0∞) * ENNReal.ofReal (ρ^2 * (1+α*targetKernel k u))) ≠ ∞ := by simp
  have he := (weighted_spatial_mean hf (q:=fun _ => 0) measurable_const
    h.corr_measurable h.corr_nonneg hr hpt hj).2
  have eqf (u : Space d) : signedPotential f (fun _ => 0) u = w (t+u) := by
    simp only [signedPotential,f,W,ENNReal.toReal_ofReal (hwp _),ENNReal.toReal_zero,sub_zero]
  simp only [eqf,zero_mul,lintegral_zero,ENNReal.toReal_zero,sub_zero] at he
  rw [mixed_spatial_formula hwi hs hc t α] at he
  filter_upwards [reference_weighted h hv hi hf] with a ha'
  have hU : Measurable (fun ξ => V (a,ξ)) := hv.comp measurable_prodMk_left
  have hb := real_weighted_sub (X:=fun ξ => V (a,ξ))
    (Y:=fun ξ => (energySum f a ξ).toReal) (B:=fun _ => 0) hU
    (energySum_meas hf a) measurable_const (ae_of_all _ fun _ => by simp)
    (fun e => hpt (ha'.symm.trans e)) (by simp)
  have ee (ξ : Measure (Space d)) : energySum W (t+a) ξ = energySum f a ξ := by
    simp only [energySum,f,add_sub_assoc]
  change (∫ ξ, exp (-V (a,ξ)) * (energySum W (t+a) ξ).toReal ∂σ) = _
  simp_rw [ee]
  refine hb.2.trans ?_
  simp only [mul_zero,lintegral_zero,ENNReal.toReal_zero,sub_zero]
  exact (congrArg ENNReal.toReal ha').trans he.symm

theorem strict_shift_sign (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u)) (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    (ev : ∀ a ξ, IsLocallyFiniteMeasure ξ → V (a,ξ) =
      deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ)
    (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1) (hp : Measurable p) (hq : Measurable q)
    (hp' : (∫⁻ u, p u) ≠ ∞) (hq' : (∫⁻ u, q u) ≠ ∞) :
    (∫ x, signedPotential p q x * targetKernel k x) < 0 := by
  rw [← shiftedPair_zero]
  by_contra! hnz
  obtain ⟨u,hu,ht⟩ := distant_comparison (d:=d)
  have hv' := (spatial_mean hp hq hp' hq').1
  have hrgi := shift_rigidity hv (show 0 < ρ^2 * α by positivity)
    (shift_gap h hv hi ev hr ha hs hc hn hp hq hp' hq')
    (shiftedPair_decay hv' hs hc hu) hnz
  have mh := target_mixed_at h hv hi hr ha hs hc hn
  have he (t : Space d) : shiftedPair (targetKernel k) k t = shiftedPair (targetKernel k) k 0 := by
    have hh := hrgi t (shiftedPair_decay hv' hs hc (ht t))
    have hm := (measurePreserving_add_left volume t).quasiMeasurePreserving.ae (mh 0)
    obtain ⟨a,ha1,ha2,ha3⟩ := ((mh t).and (hm.and hh)).exists
    rw [zero_add] at ha2
    have eq : ρ^2 * ((∫ u, targetKernel k u) + α * shiftedPair (targetKernel k) k t) =
        ρ^2 * ((∫ u, targetKernel k u) + α * shiftedPair (targetKernel k) k 0) := by
      refine ha1.symm.trans (Eq.trans (integral_congr_ae ?_) ha2)
      filter_upwards [ha3] with ξ hξ
      change V (a,ξ) = V (t+a,ξ) at hξ
      rw [hξ]
    exact mul_left_cancel₀ ha.ne' (add_left_cancel (mul_left_cancel₀ (pow_ne_zero 2 hr.ne') eq))
  have hw := shiftedPair_decay (targetKernel_integrable (hs.integrable_of_hasCompactSupport hc)) hs hc hu
  have he0 : shiftedPair (targetKernel k) k 0 = 0 := tendsto_nhds_unique
    (tendsto_const_nhds (x:=shiftedPair (targetKernel k) k 0))
    (hw.congr' (Eventually.of_forall fun n => he (u n)))
  rw [shiftedPair_zero] at he0
  have hpos := targetKernel_sq_pos hs hc hk
  simp only [sq] at hpos
  exact hpos.ne' he0

#print axioms target_mixed_at
#print axioms strict_shift_sign
end Paper2.Canonical
end
