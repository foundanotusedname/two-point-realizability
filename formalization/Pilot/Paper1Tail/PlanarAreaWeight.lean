import Pilot.Paper1Tail.PlanarExitMass
import Pilot.Paper1Tail.PlanarLocations

/-! Paper 1, equation (areaweight), conditional on any fixed geometry.
Use the bottom-cell sum directly. No independence between siblings or
between the survival events of distinct bottom slots is needed. -/
open MeasureTheory Finset Paper1Tail.Kernel Paper1Phase.FluxReal
open scoped ENNReal Function
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {Q P I : Type}
  (p : Q → ℕ → P) (i : Q → ℕ → I) (s : Q → ℕ → Finset I) (w : Q → ℕ → I → ℝ)
  (a : Q → ℕ → ℝ)

def atom (c : Fin 4) (j : ℕ) (q : Q) (u : Pool P) :=
  (leaves (p q) (i q) (s q) (w q) c j).indicator
    (fun _ => ENNReal.ofReal (exitWeight (a q j) (a q (j+1)))) u

def colorSum (c : Fin 4) (j : ℕ) (f : Plane → ℝ≥0∞) (z : Pool P × Positions Q) :=
  ∑' q, atom p i s w a c j q z.1 * f (z.2 (c,q))

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem atom_meas (c : Fin 4) (j : ℕ) (q : Q) : Measurable (atom p i s w a c j q) :=
  measurable_const.indicator (leaves_meas (p q) (i q) (s q) (w q) c j)

theorem colorSum_meas [Countable Q] (c : Fin 4) (j : ℕ) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    Measurable (colorSum p i s w a c j f) := by
  apply Measurable.ennreal_tsum
  intro q
  exact ((atom_meas p i s w a c j q).comp measurable_fst).mul
    (hf.comp ((measurable_pi_apply (c,q)).comp measurable_snd))

variable [DecidableEq I] (A : Q → Set Plane) (h : ∀ q, 0 < volume.real (A q))
    (ha : ∀ q k, 0 < a q k) (hi : ∀ q k, i q k ∈ s q k)
    (hw : ∀ q k, ∀ l ∈ s q k, 0 ≤ w q k l) (hx : ∀ q k, w q k (i q k) = a q k)
    (ht : ∀ q k, ∑ l ∈ s q k, w q k l = a q (k+1)) (hzero : ∀ q, a q 0 = volume.real (A q))
include h ha hi hw hx ht hzero

theorem atom_mean (c : Fin 4) (j : ℕ) (q : Q) (hb : 2*a q j ≤ a q (j+1)) :
    (∫⁻ u, atom p i s w a c j q u ∂poolLaw P) = volume (A q) := by
  unfold atom
  rw [lintegral_indicator_const (leaves_meas (p q) (i q) (s q) (w q) c j),mul_comm,
    leaves_weight (p q) (i q) (s q) (w q) (a q) (ha q) (hi q) (hw q) (hx q) (ht q) c j hb,
    hzero q,ofReal_measureReal (ENNReal.toReal_pos_iff.mp (h q)).2.ne]

theorem areaweight [Countable Q] (hm : ∀ q, MeasurableSet (A q))
    (hd : Pairwise (Disjoint on A)) (hc : ⋃ q, A q = Set.univ)
    (c : Fin 4) (j : ℕ) (hb : ∀ q, 2*a q j ≤ a q (j+1)) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, colorSum p i s w a c j f z ∂(poolLaw P).prod (locations A h)) = ∫⁻ x, f x := by
  have he := lintegral_iUnion (μ:=volume) hm hd f
  rw [hc,Measure.restrict_univ] at he
  unfold colorSum
  rw [he,lintegral_tsum]
  · refine tsum_congr fun q => ?_
    have hf' : Measurable (fun z : Positions Q => f (z (c,q))) := hf.comp (measurable_pi_apply _)
    rw [lintegral_prod_mul (atom_meas p i s w a c j q).aemeasurable hf'.aemeasurable,
      atom_mean p i s w a A h ha hi hw hx ht hzero c j q (hb q),locations_integral A h c q hf]
  · intro q
    exact (((atom_meas p i s w a c j q).comp measurable_fst).mul
      (hf.comp ((measurable_pi_apply (c,q)).comp measurable_snd))).aemeasurable

#print axioms atom_meas
#print axioms colorSum_meas
#print axioms atom_mean
#print axioms areaweight
end Paper1Tail.Planar
end
