import Pilot.Paper1Tail.PlanarBridgeArea
import Pilot.Paper1Tail.PlanarBridgeWeighted

/-! The real table of candidates at one level and one color. The sum of
absolute values has the same upper bound as in the physical integral. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
open scoped ENNReal Function
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {E F : Set Plane} {ε R : ℝ}
variable {Q P I : Type}
  (p : Q → ℕ → P) (i : Q → ℕ → I) (s : Q → ℕ → Finset I) (w : Q → ℕ → I → ℝ)
  (a : Q → ℕ → ℝ)
set_option maxHeartbeats 1800000

variable [MeasurableSpace I] [MeasurableSingletonClass I] [DecidableEq I] [Countable Q]
    (A : Q → Set Plane) (h : ∀ q, 0 < volume.real (A q))
    (ha : ∀ q k, 0 < a q k) (hi : ∀ q k, i q k ∈ s q k)
    (hw : ∀ q k, ∀ l ∈ s q k, 0 ≤ w q k l) (hx : ∀ q k, w q k (i q k) = a q k)
    (ht : ∀ q k, ∑ l ∈ s q k, w q k l = a q (k+1)) (hzero : ∀ q, a q 0 = volume.real (A q))
    (hm : ∀ q, MeasurableSet (A q)) (hd : Pairwise (Disjoint on A)) (hc : ⋃ q, A q = Set.univ)
    (hb : ∀ q j, 2*a q j ≤ a q (j+1))
include h ha hi hw hx ht hzero hm hd hc hb

theorem shell (he : 0 < ε) (hε : closedBall equilateral ε ⊆ {u | Good u})
    (hr : 0 < R) (hE : MeasurableSet E) (hF : MeasurableSet F) (hv : volume E ≠ ⊤)
    (j : ℕ) (c : Fin 4) :
    let μ := (poolLaw P).prod (locations A h)
    let f := entry p i s w a (weighted ε R E F) j c
    (∀ᵐ z ∂μ, Summable (fun q => ‖f q z‖)) ∧
    (∀ q, Integrable (f q) μ) ∧
    Integrable (fun z => ∑' q, ‖f q z‖) μ ∧
    (∫ z, ∑' q, ‖f q z‖ ∂μ) ≤ 2 * volume.real E / R^2 ∧
    Integrable (fun z => ∑' q, f q z) μ ∧
    (∫ z, ∑' q, f q z ∂μ) = annulus ε R (overlap E F) := by
  intro μ f
  obtain ⟨hg,heq,hb'⟩ := weighted_integral he hε hr hE hF hv
  have hg' := weighted_meas ε R hE hF
  obtain ⟨_,hpos,hval⟩ := area_signed p i s w a A h ha hi hw hx ht hzero hm hd hc hb j c hg' hg
  have habs := area_signed p i s w a A h ha hi hw hx ht hzero hm hd hc hb j c hg'.norm hg.norm
  have hnorm (q) (z) : entry p i s w a (fun x => ‖weighted ε R E F x‖) j c q z = ‖f q z‖ := by
    simp only [f,entry,norm_mul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  simp only [hnorm] at habs
  obtain ⟨hs,habs,hint⟩ := habs
  refine ⟨hs,?_,habs,hint.trans_le hb',hpos,hval.trans heq⟩
  intro q
  have hmeas : Measurable (f q) :=
    (((atoms4_meas p i s w a (levels j c) q).comp measurable_fst).ennreal_toReal).mul
      (hg'.comp ((select c).measurable.comp ((positions4_meas q).comp measurable_snd)))
  refine habs.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hs] with z hz
  exact hz.le_tsum q (fun _ _ => norm_nonneg _)

#print axioms shell
end Paper1Tail.Planar.Bridge
end
