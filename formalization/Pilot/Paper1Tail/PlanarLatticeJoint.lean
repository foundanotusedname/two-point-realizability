import Pilot.Paper1Tail.PlanarLatticeTransfer
import Pilot.Paper1Tail.PlanarLatticeFeasible
import Pilot.Paper1Tail.PlanarBridgeSiteMean
import Pilot.Paper1Tail.PlanarFillAlgorithmMeas
import Pilot.Paper1Tail.PlanarFillLift
import Pilot.Paper1Tail.PlanarFillGeometry

/-! Conditional on any regular hierarchy, the actual algorithm on the
entire lattice has feasible counts, centered deviations, and the prescribed
covariance. Only centers with nonempty territory are used. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Finset Paper1Phase.FluxReal
open Paper1Tail.PlanarFill (Feasible countLaw lift_mean lift_valid lift_cross countForm bottomSites bottom_size)
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice.Algorithm
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 300000
variable {B J δ ε φ : ℝ} {r : Priorities} {k : ℕ}

abbrev jointLaw := marksLaw.prod (countLaw Post)

def joint (B J ε φ Λ : ℝ) (k : ℕ) (r : Priorities) (a : Site) (v : Marks × Aux) :=
  total B J ε φ Λ r v.1 k v.2 a

theorem slice_meas (F : Priorities → Marks → Aux → ℝ)
    (hm : Measurable (fun z : Priorities × Marks × Aux => F z.1 z.2.1 z.2.2)) (r : Priorities) :
    Measurable (fun v : Marks × Aux => F r v.1 v.2) := by
  have hp : Measurable (fun v : Marks × Aux => (r,v)) := measurable_const.prodMk measurable_id
  exact hm.comp hp

theorem joint_meas (B J ε φ Λ : ℝ) (k : ℕ) (r : Priorities) (a : Site) :
    Measurable (joint B J ε φ Λ k r a) := by
  unfold joint
  exact slice_meas (fun g w v => total B J ε φ Λ g w k v a) (total_meas B J ε φ Λ k a) r

variable (hr : regular B r) (hB : 100 ≤ B)
include hr hB in
theorem occupied {a : Site} (ha : (bottomSites B r a).Nonempty) : mesh point B r 1 a := by
  obtain ⟨x,hx⟩ := ha
  have he : ancestor B r 1 x = a := (sites_mem r hB (j:=0)).mp hx
  exact he ▸ ancestor_mem hr 1 x

variable (h : calibrated J δ ε k) (hφ : 0 < φ) (h₁ : φ < 1)
  (hn : margin k J + 1 < min φ (1-φ) * (π/16*B^2))
include hr hB h hφ h₁ hn
local notation "M" => joint B J ε φ (1/low J δ ε) k r
local notation "sites0" => bottomSites B r

theorem joint_valid (a : Site) (ha : (sites0 a).Nonempty) :
    ∀ᵐ v ∂jointLaw, Feasible (sites0 a).card (M a v) ∧ |M a v - φ*(sites0 a).card| ≤ margin k J := by
  refine lift_valid (ν:=marksLaw) (μ:=countLaw Post) (joint_meas B J ε φ (1/low J δ ε) k r a) ?_
  filter_upwards [scene_ae hr hB] with w hw
  exact valid_count hr hB h hw a (hn.trans_le (mul_le_mul_of_nonneg_left (bottom_size hB hr a ha)
    (le_min hφ.le (sub_nonneg.mpr h₁.le))))

theorem joint_mean (a : Site) (ha : (sites0 a).Nonempty) :
    (∫ v, M a v - φ*(sites0 a).card ∂jointLaw) = 0 := by
  refine lift_mean (ν:=marksLaw) (μ:=countLaw Post) (joint_meas B J ε φ (1/low J δ ε) k r a)
    ((joint_valid hr hB h hφ h₁ hn a ha).mono fun _ hv => hv.1) ?_
  filter_upwards [scene_ae hr hB] with w hw
  obtain ⟨hv,hp,_⟩ := valid_rows hr hB h hw
  simp only [joint,total_site]
  exact Bridge.site_mean (z:=scene B r w) (Y:=X B r w) J ε k 0 (1/low J δ ε) (baseLoad B φ r)
    ⟨a,occupied hr hB ha⟩ (φ*(sites0 a).card) (fun _ => rfl) hw.2.1 (X_raw B r w) hp h.2.2.2.2.2.2.1 hv

theorem joint_cross (a b : Site) (ha : (sites0 a).Nonempty) (hb : (sites0 b).Nonempty) :
    (∫ v, (M a v - φ*(sites0 a).card)*(M b v - φ*(sites0 b).card) ∂jointLaw) =
      countForm ε (J*B) (1/low J δ ε) sites0 a b := by
  let q : Bottom B r := ⟨a,occupied hr hB ha⟩
  let p : Bottom B r := ⟨b,occupied hr hB hb⟩
  have hm := joint_meas B J ε φ (1/low J δ ε) k r
  have hf := (joint_valid hr hB h hφ h₁ hn a ha).mono fun _ hv => hv.2
  have hg := (joint_valid hr hB h hφ h₁ hn b hb).mono fun _ hv => hv.2
  have he := lift_cross (ν:=marksLaw) (μ:=countLaw Post) (hm a) (hm b) hf hg
    (C:=fun w => cellMoment B J ε (1/low J δ ε) r k (fun n => baseLoad B φ r (raw B r n)) q p
      (scene B r w)) ((scene_ae hr hB).mono fun _ hw => total_pair hr hB h φ q p hw)
  refine he.1.trans ((pull_moment hr hB h φ q p).trans ?_)
  rw [cell,cell,territory_region r hB,territory_region r hB]
  rfl

#print axioms slice_meas
#print axioms joint_meas
#print axioms occupied
#print axioms joint_valid
#print axioms joint_mean
#print axioms joint_cross
end Paper1Tail.Planar.Lattice.Algorithm
end
