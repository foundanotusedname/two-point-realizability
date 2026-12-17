import Pilot.Paper1Tail.PlanarFillStream
import Pilot.Paper1Tail.PlanarReadLocal
import Pilot.Paper1Tail.PlanarFillGeometry

/-! The radius on the actual site labels inherits the tail estimate of
the random hierarchy, and certifies the owner's identity and entire cell. -/
open MeasureTheory Paper1Full.Resampling Paper1Phase.FluxReal
open Paper1Tail.Planar.Lattice
noncomputable section
namespace Paper1Tail.PlanarFill
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
variable {A B : ℝ}

def radius (A B : ℝ) (u : Inputs) := readBound A B (head u)

theorem radius_meas (A B : ℝ) : Measurable (radius A B) :=
  (readBound_meas A B).comp head_law.measurable

theorem radius_bound (hA : 1 ≤ A) (hB : 100 ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    (iid streamLaw Site).real {u | t < (radius A B u:ℝ)} ≤ tailCost A B / (1+t)^2 := by
  have hm : MeasurableSet {z | t < (readBound A B z:ℝ)} :=
    measurableSet_lt measurable_const ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
      (readBound_meas A B))
  exact (head_law.measureReal_preimage hm.nullMeasurableSet).trans_le (readBound_tail hA hB ht)

theorem radius_agree {u v : Inputs} {n : ℕ} (h : ∀ i ∈ box 2 n, u i = v i) :
    agrees n (head u) (head v) := by
  intro x hx
  have h' := decode_local h x hx
  exact ⟨h'.1,h'.2.1⟩

theorem radius_window (hA : 16 ≤ A) (hB : 100 ≤ B) :
    ∀ᵐ u ∂iid streamLaw Site, bottomOwner B (decode u).1 0 ∈ box 2 (radius A B u) ∧
      ∀ v, (∀ i ∈ box 2 (radius A B u), u i = v i) → let a := bottomOwner B (decode u).1 0
        radius A B u = radius A B v ∧ a = bottomOwner B (decode v).1 0 ∧
        bottomSites B (decode u).1 a = bottomSites B (decode v).1 a := by
  filter_upwards [head_law.quasiMeasurePreserving.ae (readGood_ae hA hB)] with u hu
  refine ⟨(origin_sites_fixed hA hB hu (z':=head u) (fun _ _ => ⟨fun _ => rfl,fun _ _ => rfl⟩)).1,?_⟩
  intro v hv
  exact ⟨readBound_fixed hA hB hu (radius_agree hv),(origin_sites_fixed hA hB hu (radius_agree hv)).2⟩

#print axioms radius_meas
#print axioms radius_bound
#print axioms radius_agree
#print axioms radius_window
end Paper1Tail.PlanarFill
end
