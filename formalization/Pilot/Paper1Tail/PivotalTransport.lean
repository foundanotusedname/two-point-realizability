import Pilot.Paper1Tail.PivotalStream

/-! At most one unfinished point can send a unit of mass to each used anchor.
Translation identifies the finite sum of outgoing and incoming probabilities. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation Paper1Full.RiskSummability
open Paper1Full.AnchorDensity Paper1Phase.FluxReal
noncomputable section
namespace Paper1Tail.Pivotal
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {d : ℕ}

theorem layer_law (d k : ℕ) : MeasurePreserving (fun a : Label d => a k) (siteLaw d) (layerLaw d k) := by
  have hp := refreshOne_law (layerLaw d) k
  refine ⟨measurable_pi_apply _,?_⟩
  change (Measure.infinitePi (layerLaw d)).map _ = _
  rw [← hp.map_eq,Measure.map_map (measurable_pi_apply _) hp.measurable]
  have he : (fun a : Label d => a k) ∘ refreshOne (A:=Layer d) k = Prod.snd := by
    funext x
    simp [refreshOne]
  rw [he,Measure.map_snd_prod,measure_univ,one_smul]

theorem marks_law (d k : ℕ) : MeasurePreserving (fun ω : Field d => marks ω k)
    (source d) (iid uniform (Grid d)) := by
  have hp : MeasurePreserving Prod.fst (layerLaw d k) uniform :=
    ⟨measurable_fst,by rw [layerLaw,Measure.map_fst_prod,measure_univ,one_smul]⟩
  exact iid_action (siteLaw d) uniform (fun _ : Grid d => fun a => (a k).1)
    (fun _ => hp.comp (layer_law d k))

def pending (φ : ℝ) (k : ℕ) (x : Grid d) :=
  {ω : Field d | 0 < loads φ ω k x ∧ loads φ ω k x < 1}

theorem pending_measurable (φ : ℝ) (k : ℕ) (x : Grid d) :
    MeasurableSet (pending φ k x) := by
  have hm := (measurable_pi_apply x).comp (loads_measurable φ k)
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)

theorem field_shift (b : Grid d) : MeasurePreserving (shift b) (source d) (source d) :=
  ⟨shift_meas b,injective_law (siteLaw d) (fun i => b+i) (fun _ _ h => add_left_cancel h)⟩

theorem pending_shift (φ : ℝ) (k : ℕ) (b : Grid d) :
    (source d).real (pending φ k b) = (source d).real (pending φ k 0) := by
  have he : pending φ k b = shift b ⁻¹' pending φ k 0 := by
    ext ω
    have hx := loads_shift φ ω k 0 b
    rw [add_zero] at hx
    simp only [pending,Set.mem_preimage,Set.mem_setOf_eq,hx]
  rw [he,(field_shift b).measureReal_preimage (pending_measurable _ _ _).nullMeasurableSet]

theorem pending_bound {φ : ℝ} (hφ : 0 ≤ φ ∧ φ ≤ 1) (k : ℕ) (x : Grid d) :
    (source d).real (pending φ (k+1) x) ≤ (4:ℝ)^d / (scale k:ℝ)^d := by
  let R := fun u : cube d (scale k) => pending φ (k+1) u.val ∩
    {ω : Field d | anchor (scale_pos k) u.val (marks ω k) = 0}
  have hm (u) : MeasurableSet (R u) := (pending_measurable _ _ _).inter
    (((anchor_meas (scale_pos k) u.val).comp (marks_measurable k)) (measurableSet_singleton 0))
  have hd : Pairwise (fun u v => Disjoint (R u) (R v)) := by
    intro u v huv
    apply Set.disjoint_left.mpr
    intro ω hu hv
    exact huv (Subtype.ext (stage_unique (scale_pos k) (marks ω k) (loads_range hφ ω k)
      (coins ω k) u.val v.val (hu.2.trans hv.2.symm) hu.1 hv.1))
  have hsub : pending φ (k+1) (0 : Grid d) ⊆ ⋃ u : cube d (scale k), shift (-u.val) ⁻¹' R u := by
    intro ω hω
    let u := offset (scale_pos k) (marks ω k) (0 : Grid d)
    apply Set.mem_iUnion.mpr
    refine ⟨u,?_,?_⟩
    · have he := loads_shift φ ω (k+1) u.val (-u.val)
      rw [neg_add_cancel] at he
      exact ⟨he ▸ hω.1,he ▸ hω.2⟩
    · change anchor (scale_pos k) u.val (shift (-u.val) (marks ω k)) = 0
      have he := anchor_shift (scale_pos k) u.val (-u.val) (marks ω k)
      rw [neg_add_cancel] at he
      have hz : -u.val = anchor (scale_pos k) 0 (marks ω k) := by simp [u,offset]
      exact add_left_cancel (show -u.val + anchor (scale_pos k) u.val (shift (-u.val) (marks ω k)) =
        -u.val + 0 by rw [← he,add_zero,hz])
  have hr : (⋃ u, R u) ⊆ (fun ω : Field d => marks ω k) ⁻¹' used (scale_pos k) 0 := by
    intro ω hω
    obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hω
    exact ⟨u.val,hu.2⟩
  rw [pending_shift φ (k+1) x]
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have he (u : cube d (scale k)) := (field_shift (-u.val)).measureReal_preimage (hm u).nullMeasurableSet
  simp_rw [he]
  rw [← measureReal_iUnion_fintype hd hm]
  refine (measureReal_mono hr).trans ?_
  rw [(marks_law d k).measureReal_preimage (used_meas _ _).nullMeasurableSet]
  exact uniform_marks _ _

#print axioms layer_law
#print axioms marks_law
#print axioms pending_measurable
#print axioms field_shift
#print axioms pending_shift
#print axioms pending_bound
end Paper1Tail.Pivotal
end
