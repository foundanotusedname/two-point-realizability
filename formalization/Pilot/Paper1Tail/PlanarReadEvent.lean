import Pilot.Paper1Tail.PlanarBallotLocal
import Pilot.Paper1Tail.PlanarReadTail

/-! A mark at a fixed level certifies exit only if all previous votes
succeeded. The event is meaningful on every input, including a history
with no failed vote at any level. -/
open MeasureTheory Set Paper1Phase.FluxReal Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Planar.Lattice
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
set_option maxHeartbeats 1800000
variable (B : ℝ) (x : Site) (c : Fin 4) (j : ℕ)

def certifiedExit (B : ℝ) (r : Priorities) (u : Pool Site) (c : Fin 4) (x : Site) (j : ℕ) :=
  rejected B r u c x j ∧ ∀ i < j, ¬rejected B r u c x i

theorem rejected_event : MeasurableSet {z : ReadInput | rejected B z.1 z.2 c x j} := by
  have hu : Measurable (fun z : ReadInput => z.2 (c,j,voter B z.1 x j)) := by
    have hh : Measurable (fun z : Pool Site × Site => z.1 (c,j,z.2)) :=
      measurable_from_prod_countable (fun y => measurable_pi_apply (c,j,y))
    exact hh.comp (measurable_snd.prodMk ((voter_meas B x j).comp measurable_fst))
  have hd : Measurable (fun z : ReadInput => offset B z.1 x j) := (offset_meas B x j).comp measurable_fst
  have hm := random_table_meas (s:=fun z : ReadInput => options B z.1 x j)
    (w:=fun z => weight B z.1 x j) hd (fun i => measurable_fst (options_event B x j i))
    (fun i => (weight_meas B x j i).comp measurable_fst) hu
  exact (measurableSet_eq_fun hm hd).compl

theorem certifiedExit_event : MeasurableSet {z : ReadInput | certifiedExit B z.1 z.2 c x j} := by
  simp only [certifiedExit,Set.setOf_and,Set.setOf_forall]
  exact (rejected_event B x c j).inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => (rejected_event B x c i).compl)

theorem completed_event : MeasurableSet {z : ReadInput | completed B z.1 z.2} := by
  simp only [completed,Set.setOf_forall,Set.setOf_exists]
  exact MeasurableSet.iInter fun y => MeasurableSet.iInter fun a => MeasurableSet.iUnion fun n =>
    rejected_event B y a n

variable {B x c j} {r r' : Priorities} {u u' : Pool Site}

theorem completed_joint (hB : 100 ≤ B) : ∀ᵐ z ∂readLaw, completed B z.1 z.2 := by
  apply (Measure.ae_prod_iff_ae_ae (completed_event B)).mpr
  filter_upwards [mesh_nets point separated hB] with r hr
  exact completed_ae hr hB

theorem certifiedExit_iff : certifiedExit B r u c x j ↔
    u ∈ leaves (voter B r x) (offset B r x) (options B r x) (weight B r x) c j := by
  rw [leaves_iff]
  constructor
  · rintro ⟨hj,he⟩
    refine ⟨le_antisymm (firstExit_le _ _ _ hj) (le_of_not_gt fun h => ?_),j,hj⟩
    exact he _ h (firstExit_spec _ _ _ ⟨j,hj⟩)
  · rintro ⟨rfl,h⟩
    exact ⟨firstExit_spec _ _ _ h,fun i hi hi' => (not_lt.mpr (firstExit_le _ _ _ hi')) hi⟩

theorem certifiedExit_level (hc : completed B r u) :
    certifiedExit B r u c x j ↔ level B r u c x = j := by
  rw [certifiedExit_iff,leaves_iff,and_iff_left (hc x c)]
  rfl

theorem certifiedExit_shift (hB : 100 ≤ B) (b x : Site) (a : Fin 4) (i : ℕ) :
    certifiedExit B r u a (b+x) i ↔ certifiedExit B (translated b r) (movePool b u) a x i := by
  have he : readLine (voter B r (b+x)) a u = readLine (voter B (translated b r) x) a (movePool b u) := by
    funext n
    rw [readLine,readLine,voter_shift]
    rfl
  rw [certifiedExit_iff,certifiedExit_iff,leaves,leaves,Set.mem_preimage,Set.mem_preimage,he,funext (offset_shift B r b x),
    funext (options_shift r hB b x),funext (fun n => funext (weight_shift r hB b x n))]

theorem certifiedExit_local {k : ℕ} {R : ℝ} (hB : 100 ≤ B)
    (he : ∀ i ≤ k+1, ∀ y, dist (point y) 0 ≤ R → (mesh point B r i y ↔ mesh point B r' i y))
    (hu : ∀ a n y, dist (point y) 0 ≤ R → u (a,n,y) = u' (a,n,y))
    (hx : dist (point x) 0 + 10*(B*100^k) ≤ R) (hj : j+1 ≤ k) :
    certifiedExit B r u c x j ↔ certifiedExit B r' u' c x j := by
  unfold certifiedExit
  exact and_congr (rejected_local hB he hu hx c hj) (forall_congr' fun i =>
    forall_congr' fun hi => not_congr (rejected_local hB he hu hx c (by omega : i+1 ≤ k)))

#print axioms rejected_event
#print axioms certifiedExit_event
#print axioms completed_event
#print axioms completed_joint
#print axioms certifiedExit_iff
#print axioms certifiedExit_level
#print axioms certifiedExit_shift
#print axioms certifiedExit_local
end Paper1Tail.Planar.Lattice
end
