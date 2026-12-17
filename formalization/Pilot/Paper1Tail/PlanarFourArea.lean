import Pilot.Paper1Tail.PlanarAreaWeight
import Pilot.Paper1Tail.PlanarFourEvents
import Pilot.Paper1Tail.PlanarFourLocations

/-! The product form of (areaweight), with an independent choice of the
exit level in each color and arbitrary, possibly unbounded, tests. -/
open MeasureTheory Finset Paper1Tail.Kernel Paper1Phase.FluxReal
open scoped ENNReal Function
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {Q P I : Type}
  (p : Q → ℕ → P) (i : Q → ℕ → I) (s : Q → ℕ → Finset I) (w : Q → ℕ → I → ℝ)
  (a : Q → ℕ → ℝ)

def atoms4 (j : Fin 4 → ℕ) (q : Fin 4 → Q) (u : Pool P) :=
  ∏ c, atom p i s w a c (j c) (q c) u

def sum4 (j : Fin 4 → ℕ) (f : Quad → ℝ≥0∞) (z : Pool P × Positions Q) :=
  ∑' q : Fin 4 → Q, atoms4 p i s w a j q z.1 * f (positions4 q z.2)

theorem atoms4_event (j : Fin 4 → ℕ) (q : Fin 4 → Q) :
    atoms4 p i s w a j q =
    (⋂ c, leaves (p (q c)) (i (q c)) (s (q c)) (w (q c)) c (j c)).indicator
      (fun _ => ∏ c, ENNReal.ofReal (exitWeight (a (q c) (j c)) (a (q c) (j c+1)))) := by
  let D (c) := leaves (p (q c)) (i (q c)) (s (q c)) (w (q c)) c (j c)
  funext u
  by_cases h : u ∈ ⋂ c, D c
  · rw [Set.indicator_of_mem h]
    exact prod_congr rfl fun c _ => Set.indicator_of_mem (Set.mem_iInter.mp h c) _
  · rw [Set.indicator_of_not_mem h]
    obtain ⟨c,hc⟩ := not_forall.mp (mt Set.mem_iInter.mpr h)
    exact prod_eq_zero (mem_univ c) (Set.indicator_of_not_mem hc _)

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem atoms4_meas (j : Fin 4 → ℕ) (q : Fin 4 → Q) : Measurable (atoms4 p i s w a j q) := by
  rw [atoms4_event]
  exact measurable_const.indicator (MeasurableSet.iInter fun _ => leaves_meas _ _ _ _ _ _)

theorem sum4_meas [Countable Q] (j : Fin 4 → ℕ) {f : Quad → ℝ≥0∞} (hf : Measurable f) :
    Measurable (sum4 p i s w a j f) := by
  apply Measurable.ennreal_tsum
  intro q
  exact ((atoms4_meas p i s w a j q).comp measurable_fst).mul
    (hf.comp ((positions4_meas q).comp measurable_snd))

variable [DecidableEq I] (A : Q → Set Plane) (h : ∀ q, 0 < volume.real (A q))
    (ha : ∀ q k, 0 < a q k) (hi : ∀ q k, i q k ∈ s q k)
    (hw : ∀ q k, ∀ l ∈ s q k, 0 ≤ w q k l) (hx : ∀ q k, w q k (i q k) = a q k)
    (ht : ∀ q k, ∑ l ∈ s q k, w q k l = a q (k+1)) (hzero : ∀ q, a q 0 = volume.real (A q))
include h ha hi hw hx ht hzero

theorem atoms4_mean (j : Fin 4 → ℕ) (q : Fin 4 → Q) (hb : ∀ c, 2*a (q c) (j c) ≤ a (q c) (j c+1)) :
    (∫⁻ u, atoms4 p i s w a j q u ∂poolLaw P) = ∏ c, volume (A (q c)) := by
  have hm := MeasurableSet.iInter (fun c => leaves_meas (p (q c)) (i (q c))
    (s (q c)) (w (q c)) c (j c))
  rw [atoms4_event,lintegral_indicator_const hm,mul_comm,
    leaves_indep (fun c => p (q c)) (fun c => i (q c)) (fun c => s (q c)) (fun c => w (q c)) j,← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  exact (leaves_weight (p (q c)) (i (q c)) (s (q c)) (w (q c)) (a (q c))
    (ha _) (hi _) (hw _) (hx _) (ht _) c (j c) (hb c)).trans (by
      rw [hzero,ofReal_measureReal (ENNReal.toReal_pos_iff.mp (h (q c))).2.ne])

theorem areaweight4 [Countable Q] (hm : ∀ q, MeasurableSet (A q))
    (hd : Pairwise (Disjoint on A)) (hc : ⋃ q, A q = Set.univ)
    (j : Fin 4 → ℕ) (hb : ∀ c q, 2*a q (j c) ≤ a q (j c+1)) {f : Quad → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, sum4 p i s w a j f z ∂(poolLaw P).prod (locations A h)) = ∫⁻ x, f x := by
  have he := lintegral_iUnion (μ:=volume) (box4_meas A hm) (box4_disjoint A hd) f
  rw [box4_cover A hc,Measure.restrict_univ] at he
  unfold sum4
  rw [he,lintegral_tsum]
  · refine tsum_congr fun q => ?_
    have hf' : Measurable (fun z : Positions Q => f (positions4 q z)) := hf.comp (positions4_meas q)
    rw [lintegral_prod_mul (atoms4_meas p i s w a j q).aemeasurable hf'.aemeasurable,
      atoms4_mean p i s w a A h ha hi hw hx ht hzero j q (fun c => hb c (q c)),positions4_integral A h q hf]
  · intro q
    exact (((atoms4_meas p i s w a j q).comp measurable_fst).mul
      (hf.comp ((positions4_meas q).comp measurable_snd))).aemeasurable

#print axioms atoms4_event
#print axioms atoms4_meas
#print axioms sum4_meas
#print axioms atoms4_mean
#print axioms areaweight4
end Paper1Tail.Planar
end
