import Pilot.Paper1Tail.QuartetActive
import Pilot.Paper1Tail.PivotalFreeze

/-! An active point sends one unit to its anchor. Every used anchor can receive
at most one, giving a bound independent of the initial active configuration. -/
open MeasureTheory Finset Filter Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.AnchorDensity Paper1Full.RiskSummability Paper1Tail.Reserve
open Paper1Tail.Pivotal (scale scale_pos scale_decay offset)
noncomputable section
namespace Paper1Tail.Pairing
variable {d : ℕ} (D : Finset (Grid d))

def survives (k : ℕ) (x : Grid d) := {ω : Sample d | active D ω k x = true}

theorem survives_meas (k : ℕ) (x : Grid d) : MeasurableSet (survives D k x) :=
  ((measurable_pi_apply x).comp (active_meas D k)) (measurableSet_singleton true)

theorem survival_shift (k : ℕ) (x : Grid d) :
    (law d).real (survives D k x) = (law d).real (survives D k 0) := by
  have he : survives D k x = shift x ⁻¹' survives D k 0 := by
    ext ω
    have hx := active_shift D ω k 0 x
    rw [add_zero] at hx
    simp only [survives,Set.mem_preimage,Set.mem_setOf_eq,hx]
  rw [he,(sample_shift x).measureReal_preimage (survives_meas _ _ _).nullMeasurableSet]

theorem survival_bound (k : ℕ) (x : Grid d) :
    (law d).real (survives D (k+1) x) ≤ (4:ℝ)^d / (scale k:ℝ)^d := by
  let R := fun u : cube d (scale k) => survives D (k+1) u.val ∩
    {ω : Sample d | anchor (scale_pos k) u.val (ranking ω k) = 0}
  have hm (u) : MeasurableSet (R u) := (survives_meas _ _ _).inter
    (((anchor_meas (scale_pos k) u.val).comp ((ranking_law d k).measurable)) (measurableSet_singleton 0))
  have hd : Pairwise (fun u v => Disjoint (R u) (R v)) := by
    intro u v huv
    apply Set.disjoint_left.mpr
    intro ω hu hv
    have hx := (active_step D ω k u.val).mp hu.1
    have hy := (active_step D ω k v.val).mp hv.1
    exact huv (Subtype.ext (mate_unique (scale_pos k) (ranking ω k) (active D ω k)
      (nominees ω k) u.val v.val (hu.2.trans hv.2.symm) hx.1 hy.1 hx.2 hy.2))
  have hsub : survives D (k+1) (0 : Grid d) ⊆ ⋃ u : cube d (scale k), shift (-u.val) ⁻¹' R u := by
    intro ω hω
    let u := offset (scale_pos k) (ranking ω k) (0 : Grid d)
    apply Set.mem_iUnion.mpr
    refine ⟨u,?_,?_⟩
    · have he := active_shift D ω (k+1) u.val (-u.val)
      rw [neg_add_cancel] at he
      exact he.symm.trans hω
    · change anchor (scale_pos k) u.val (shift (-u.val) (ranking ω k)) = 0
      have he := anchor_shift (scale_pos k) u.val (-u.val) (ranking ω k)
      rw [neg_add_cancel] at he
      have hz : -u.val = anchor (scale_pos k) 0 (ranking ω k) := by simp [u,offset]
      exact add_left_cancel (show -u.val + anchor (scale_pos k) u.val (shift (-u.val) (ranking ω k)) =
        -u.val + 0 by rw [← he,add_zero,hz])
  have hr : (⋃ u, R u) ⊆ (fun ω : Sample d => ranking ω k) ⁻¹' used (scale_pos k) 0 := by
    intro ω hω
    obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hω
    exact ⟨u.val,hu.2⟩
  rw [survival_shift D (k+1) x]
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have he (u : cube d (scale k)) := (sample_shift (-u.val)).measureReal_preimage (hm u).nullMeasurableSet
  simp_rw [he]
  rw [← measureReal_iUnion_fintype hd hm]
  refine (measureReal_mono hr).trans ?_
  rw [(ranking_law d k).measureReal_preimage (used_meas _ _).nullMeasurableSet]
  exact uniform_marks _ _

theorem all_leave (hd : 0 < d) : ∀ᵐ ω ∂law d, ∀ x, ∃ k, active D ω k x ≠ true := by
  rw [ae_all_iff]
  intro x
  rw [ae_iff,← measureReal_eq_zero_iff (measure_ne_top _ _)]
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds (scale_decay hd) ?_) measureReal_nonneg
  refine Eventually.of_forall fun k => le_trans (measureReal_mono ?_) (survival_bound D k x)
  intro ω hω
  exact Classical.byContradiction fun hn => hω ⟨k+1,hn⟩

#print axioms survives_meas
#print axioms survival_shift
#print axioms survival_bound
#print axioms all_leave
end Paper1Tail.Pairing
end
