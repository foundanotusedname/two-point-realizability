import Pilot.Paper1Tail.PlanarFillLift
import Pilot.Paper1Tail.PlanarFillAlgorithmOutput
import Pilot.Paper1Tail.QuartetTailRealization

/-! Joint realization of critical coding cost, covariance and sign constraints. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1.Boxes Paper1.Closure
open Paper1.Boxes.Mixed (realBit kernel)
open Paper1Tail.Kernel Paper1Tail.Planar.Lattice Paper1Phase.FluxReal
open Paper1Tail.Planar (rows)
open scoped Real
noncomputable section
namespace Paper1Tail.PlanarFill
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
local instance criticalSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
variable {A B J ε φ Λ R : ℝ} {k : ℕ}
local notation "M" => count B J ε φ Λ k
local notation "oB" => bottomOwner B
local notation "cB" => bottomSites B
local notation "γ" => rows Site
local notation "ν" => source streamLaw

theorem algorithm_critical (ha : Algorithm.enlargement J ≤ A) (hJ : 0 < J) (hB : 100 ≤ B) (hφ : 0 < φ) (h₁ : φ < 1)
    (he : 0 < ε) (ht : closedBall Planar.equilateral ε ⊆ {u | Planar.Good u})
    (hl : 0 ≤ Λ)
    (hf : ∀ᵐ g ∂γ, ∀ a, (cB g a).Nonempty → ∀ᵐ ω ∂extraLaw, Feasible (cB g a).card (M g ω a))
    (hz : ∀ᵐ g ∂γ, ∀ a, (cB g a).Nonempty → (∫ ω, M g ω a - φ*(cB g a).card ∂extraLaw) = 0)
    (hv : ∀ᵐ g ∂γ, ∀ a b, (cB g a).Nonempty → (cB g b).Nonempty →
      (∫ ω, (M g ω a - φ*(cB g a).card)*(M g ω b - φ*(cB g b).card) ∂extraLaw) =
        countForm ε (J*B) Λ (cB g) a b)
    (hb : ∀ᵐ g ∂γ, ∀ᵐ ω ∂extraLaw, |M g ω (oB g 0) - φ*(cB g (oB g 0)).card| ≤ R)
    (hR : R^2 < π/16*B^2 * (φ*(1-φ))) :
    let K := averaged γ ε (J*B) Λ φ oB cB
    CriticalFactor φ K ∧ FinitaryCovariance φ K ∧ K 0 = φ*(1-φ) ∧
    (∀ y, 2*(J*B)+8*B < ‖point y‖ → K y = 0) ∧ (∀ y, y ≠ 0 → K y ≤ 0) ∧
    (∀ y, ‖point y‖ = 1 → K y < 0) := by
  obtain ⟨hread,hmean,hkernel,hfin,hd,hf',hz',hout,hneg,hunit,hr,hwin,htail⟩ :=
    algorithm_output (k:=k) ha hJ hB hφ h₁ he ht hl hf hz hv hb hR
  have hy : Measurable (outputAt B J ε φ Λ k 0) := measurable_to_countable' hread.1
  refine ⟨⟨hf',hz',Stream × AllMarks.Label,inferInstance,ν,inferInstance,
    outputAt B J ε φ Λ k 0,outputRadius A B,max 1 (tailCost A B),hy,hr,
    process_shift _,stationary_process _ hy,hwin,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_,
    hmean,hkernel⟩,hfin,hd,hout,hneg,hunit⟩
  exact fun s h => (htail s h).trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem algorithm_exact (hB : 100 ≤ B)
    (hf : ∀ᵐ g ∂γ, ∀ a, (cB g a).Nonempty → ∀ᵐ ω ∂extraLaw, Feasible (cB g a).card (M g ω a)) :
    ∀ᵐ w ∂iid ν Site, ∀ a, let u := decode (Prod.fst ∘ w)
      (cB u.1 a).Nonempty → (∑ x ∈ cB u.1 a, realBit (outputAt B J ε φ Λ k x) w) = M u.1 u.2 a := by
  have hf' : ∀ᵐ z ∂(rows Site).prod extraLaw, ∀ a,
      (cB z.1 a).Nonempty → Feasible (cB z.1 a).card (M z.1 z.2 a) := by
    apply ae_all_iff.mpr
    intro a
    have hm : Measurable (fun z : State => M z.1 z.2 a) := Algorithm.total_meas B J ε φ Λ k a
    have hn : Measurable (fun z : State => (cB z.1 a).card) := by
      have hh : Measurable (fun r => (cB r a).card) :=
        apply_finite (F:=fun r => sites B r 0 a) (sites_event B 0 a) Finset.card
      exact hh.comp measurable_fst
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · filter_upwards [hf] with g hg
      by_cases h : (cB g a).Nonempty
      · exact (hg a h).mono fun _ hw _ => hw
      · exact ae_of_all _ fun _ hh => (h hh).elim
    · have he : MeasurableSet {z : State | Feasible (cB z.1 a).card (M z.1 z.2 a)} :=
        Algorithm.at_level hn (fun z n => Feasible n (M z.1 z.2 a)) (fun n => hm (feasible_set n))
      simp only [← Finset.card_pos,imp_iff_not_or,Set.setOf_or]
      exact (measurableSet_lt measurable_const hn).compl.union he
  exact output_exact (owner:=fun u => oB (decode u).1) (cell:=fun u => cB (decode u).1)
    (total:=fun u => M (decode u).1 (decode u).2)
    (ae_of_all _ fun u => bottom_partition hB (decode u).1) (decode_law.quasiMeasurePreserving.ae hf')

#print axioms algorithm_critical
#print axioms algorithm_exact
end Paper1Tail.PlanarFill
end
