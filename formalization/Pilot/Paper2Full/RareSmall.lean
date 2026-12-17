import Pilot.Paper2Full.IntensityVersion

/-! For every tolerance, one and the same measurable intensity field has the
required moments and satisfies a pointwise uniform mean entropy bound. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Rare
set_option maxHeartbeats 1200000
variable {d : ℕ} {ρ α δ : ℝ} {k : Space d → ℝ}

theorem small_field (hd : 0 < d) (hr : 0 < ρ) (ha : 0 < α)
    (hs : Continuous k) (hc : HasCompactSupport k) (hn : ∀ u, 0 ≤ k u)
    (hm : (∫ u, k u) = 1) (hδ : 0 < δ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (L : Ω → Space d → ℝ),
      IsProbabilityMeasure P ∧ Measurable (Function.uncurry L) ∧
      (∀ᵐ z ∂P, ∀ x, 0 < L z x) ∧
      IsPair (P.prod (Cox.law d)) (fun p => Cox.draw (L p.1) p.2) ρ
        (fun x => 1+α*targetKernel k x) ∧
      (∀ x, Integrable (fun z => L z x) P ∧ (∫ z, L z x ∂P) ≤ ρ) ∧
      (∀ x, Integrable (fun z => psi ρ (L z x)) P ∧ (∫ z, psi ρ (L z x) ∂P) ≤ δ) := by
  obtain ⟨T,ht,hl,_,hb⟩ := admissible_scales hr ha
  let K := ρ^2 + α*ρ^2*targetKernel k 0
  have hk : 0 < K := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr)
    (mul_nonneg (by positivity) (targetKernel_nonneg hn 0))
  let ε := δ/(2*K)
  have he : 0 < ε := by unfold ε; positivity
  have hε : ε*K = δ/2 := by unfold ε; field_simp; ring
  let a := fun n => rate α ρ (T n)*T n
  have htend : Tendsto a atTop (𝓝 0) := rare_mass ht hl
  have hu : Tendsto (fun n => a n + 1/(ρ*ε)*a n) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using htend.add (htend.const_mul (1/(ρ*ε)))
  obtain ⟨n,hsmall⟩ := (hu.eventually (gt_mem_nhds (half_pos hδ))).exists
  change a n + 1/(ρ*ε)*a n < δ/2 at hsmall
  let P := Cox.law d
  let Z := Cox.draw (d:=d) (fun _ => rate α ρ (T n))
  have hz : IsPair P Z (rate α ρ (T n)) (fun _ => 1) := by
    apply Cox.parent_pair hd
    unfold rate
    positivity
  have hscl : rate α ρ (T n)*(T n)^2 = ρ^2*α := (rate_scale (ht n)).trans (mul_comm _ _)
  obtain ⟨R,hR,hver,hpair⟩ := Cox.prescribed hd hz hs hc hn hm hr ha (ht n).le (hb n).le hscl
  let L := fun z => R (Z z)
  let V := fun x z => ρ-a n+T n*field Z k x z
  have hV : ∀ᵐ z ∂P, ∀ x, L z x = V x z :=
    hz.locallyFinite.mono fun z h => hver (Z z) h
  refine ⟨Cox.Noise d,inferInstance,P,L,inferInstance,?_,?_,hpair,?_,?_⟩
  · exact hR.comp ((hz.measurable.comp measurable_fst).prodMk measurable_snd)
  · filter_upwards [hV] with z h
    intro x
    rw [h x]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr (hb n)) (mul_nonneg (ht n).le ENNReal.toReal_nonneg)
  · intro x
    have h : (fun z => L z x) =ᵐ[P] V x := hV.mono fun z h => h x
    obtain ⟨hi,heq⟩ := Cox.intensity_mean hz hs hc hn hm ρ (T n) x
    exact ⟨hi.congr h.symm,((integral_congr_ae h).trans heq).le⟩
  · intro x
    have h : (fun z => psi ρ (L z x)) =ᵐ[P] (fun z => psi ρ (V x z)) :=
      hV.mono fun z h => congrArg (psi ρ) (h x)
    have hsq : Integrable (fun z => (V x z)^2) P ∧ (∫ z, (V x z)^2 ∂P) = K := by
      have hv := intensity_pair hz hs hc hn hm x x ρ (T n)
      rw [rate_scale (ht n),sub_self] at hv
      simpa only [sq] using (show _ ∧ _ = K from hv)
    obtain ⟨hf,hmean⟩ := field_mean hz hs hc hn hm x
    have hnon : 0 ≤ a n := by unfold a rate; have := ht n; positivity
    have hmean' : (∫ z, T n * field Z k x z ∂P) = a n := by
      rw [integral_const_mul,hmean,mul_comm]
    obtain ⟨hi,_,hcost⟩ := expectation hr hnon (hb n) he (hf.const_mul (T n))
      (ae_of_all _ fun _ => mul_nonneg (ht n).le ENNReal.toReal_nonneg) hmean' hsq.1
    refine ⟨hi.congr h.symm,(integral_congr_ae h).le.trans (hcost.trans ?_)⟩
    change a n + ε * (∫ z, (V x z)^2 ∂P) + 1/(ρ*ε)*a n ≤ δ
    rw [hsq.2,hε]
    linarith only [hsmall]

#print axioms small_field
end Paper2.Rare
end
