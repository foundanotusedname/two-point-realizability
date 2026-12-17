import Pilot.Paper1Phase.RankPhaseMixing
import Pilot.Paper1Phase.SpectralFilterLattice
import Pilot.Paper1Closure.BinaryBox
import Pilot.Paper1Phase.RankPhaseSupport

/-! Transfer the spectral obstruction to every stationary binary law with
these two-point moments. The mixing predicate tests arbitrary lattice shifts. -/
open MeasureTheory Filter Topology Set Function Real Paper1Phase.Spectral
open Paper1Full.Resampling Paper1Full.Conservation Paper1.Boxes.OldGroups Paper1.Closure
open scoped ENNReal InnerProductSpace
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1200000
variable {d m : ℕ} {φ : ℝ} {C : Grid d → ℝ}

def readInt (x : Paper1.Closure.Field d) : ℤ := if x 0 then 1 else 0

theorem iterate_shift {B : Type} (u : Grid d) (k : ℕ) (x : Grid d → B) :
    (shift u)^[k] x = shift (k • u) x := by
  induction k with
  | zero => funext a; simp [shift]
  | succ k ih => rw [iterate_succ_apply',ih,succ_nsmul]; funext a; simp [shift,add_assoc]

theorem axis_escapes (i : Fin d) : Tendsto (fun k : ℕ => k • axis d i.val) atTop cofinite := by
  have h : Injective (fun k : ℕ => k • axis d i.val) := by
    intro a b hab
    simpa [axis_eval] using congrFun hab i
  rw [← Nat.cofinite_eq_atTop]
  exact h.tendsto_cofinite

theorem binary_lag {μ : Measure (Paper1.Closure.Field d)} (hμ : BinaryLaw φ C μ)
    (u : Grid d) (k : ℕ) :
    (∫ x, ((readInt x:ℝ) - φ) * ((readInt ((shift u)^[k] x):ℝ) - φ) ∂μ) = C (k • u) := by
  have he (x : Paper1.Closure.Field d) (z : Grid d) : (readInt (shift z x):ℝ) = readAt z x := by
    simp [readInt,readAt,shift,apply_ite]
  have hz (x : Paper1.Closure.Field d) : (readInt x:ℝ) = readAt 0 x := by
    simp [readInt,readAt,apply_ite]
  simp_rw [iterate_shift,he,hz]
  simpa only [deviation,sub_zero] using second_deviation hμ 0 (k • u)

def LineMoments (i : Fin d) (C : Grid d → ℝ) (s : ℝ → ℝ) : Prop :=
  Continuous s ∧ (∀ t, 0 ≤ s t) ∧ ∀ k : ℕ, C (k • axis d i.val) =
    ∫ t in Ioc (-π) π, s t / (2 * π) * ⟪(1:ℂ), frequency t ^ k⟫_ℝ

theorem obstruction (i : Fin d) (hm : 1 < m) (hp : 0 < φ) (hq : φ < 1)
    {s : ℝ → ℝ} (hs : LineMoments i C s) (he : inverseEnergy m s = ENNReal.ofReal (φ*(1-φ)/m)) :
    ¬ MixingCovariance φ C := by
  rintro ⟨μ,hμ,hM⟩
  letI := hμ.1
  let u := axis d i.val
  have hX : Measurable (readInt (d:=d)) :=
    (measurable_of_countable (fun b : Bool => if b then (1:ℤ) else 0)).comp (measurable_pi_apply _)
  have hb : ∀ᵐ x ∂μ, readInt x = 0 ∨ readInt x = 1 := ae_of_all _ fun x => by
    unfold readInt; split <;> simp
  obtain ⟨⟨A,ha,hbad⟩,_⟩ := lattice_spectral_equality shift u hμ.2.1
    (fun z x => by funext a; simp [shift,add_assoc]) hm hp hq hX hb hs.1.measurable hs.2.1
    (hs.1.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun k => (binary_lag hμ u k).trans (hs.2.2 k)) he
  apply hbad
  have ht := hM A A ha ha
  unfold Decorrelates at ht
  have hi (k : ℕ) : (shift u : Paper1.Closure.Field d → _)^[k] = shift (k • u) :=
    funext (iterate_shift u k)
  simp_rw [hi]
  exact ht.comp (axis_escapes i)

#print axioms iterate_shift
#print axioms axis_escapes
#print axioms binary_lag
#print axioms obstruction
end Paper1.RankPhase
end
