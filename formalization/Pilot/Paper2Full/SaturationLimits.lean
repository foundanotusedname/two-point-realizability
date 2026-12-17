import Pilot.Paper2Full.SaturationViews

/-! Spatial averages of local observables on a saturated configuration
converge to the phase mean for every containing orientation. -/
open Set MeasureTheory Filter Matrix Metric
open scoped Topology
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 1500000
variable {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}
  {Q : Matrix (Fin d) (Fin d) ℝ} {X Y : Set (Fin d → ℝ)} {M r : ℝ}

theorem view_agrees (x : Fin d → ℝ) (h : X ∩ closedBall x r = Y ∩ closedBall x r) :
    view X x ∩ closedBall 0 r = view Y x ∩ closedBall 0 r := by
  have he (Z : Set (Fin d → ℝ)) : view Z x ∩ closedBall 0 r = view (Z ∩ closedBall x r) x := by
    ext y
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,h'⟩
      refine ⟨z,⟨hz,?_⟩,rfl⟩
      rw [mem_closedBall,dist_eq_norm,sub_eq_neg_add]
      exact (dist_zero_right _).symm.trans_le (mem_closedBall.mp h')
    · rintro ⟨z,⟨hz,h'⟩,rfl⟩
      refine ⟨⟨z,hz,rfl⟩,?_⟩
      rw [mem_closedBall,dist_eq_norm,sub_eq_neg_add] at h'
      exact mem_closedBall.mpr ((dist_zero_right _).trans_le h')
  rw [he X,he Y,h]

theorem local_limit [Nonempty (Fin d)] (hv : generic V) (hq : Qᵀ * Q = 1)
    {b : Fin d → ℝ} (ht : X ⊆ copySet V Q b) {k : ℕ → ℕ} (hk : StrictMono k)
    (hlim : Tendsto (fun i => proportion X (k i)) atTop (𝓝 (density V)))
    (F : Set (Fin d → ℝ) → ℝ) (hr : 0 ≤ r) (hm : 0 ≤ M)
    (hloc : ∀ A B, A ∩ closedBall 0 r = B ∩ closedBall 0 r → F A = F B)
    (hf : Measurable (fun x => F (view X x))) (hf' : Measurable (fun x => F (copySet V Q x)))
    (hb : ∀ x, |F (view X x)| ≤ M) (hb' : ∀ x, |F (copySet V Q x)| ≤ M) :
    Tendsto (fun i => spatial (fun x => F (view X x)) (k i)) atTop (𝓝 (phaseMean F V Q)) := by
  have hi (g : (Fin d → ℝ) → ℝ) (hg : Measurable g) (hg' : ∀ x, |g x| ≤ M) (n : ℕ) :
      IntegrableOn g (cube d n) volume :=
    Measure.integrableOn_of_bounded (isCompact_closedBall _ _).measure_lt_top.ne
      hg.aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hg' x))
  have hj : Measurable (fun x => F (view (copySet V Q b) x)) := by
    simp only [view_copy]
    exact hf'.comp (measurable_const.sub measurable_id)
  have hj' (x : Fin d → ℝ) : |F (view (copySet V Q b) x)| ≤ M := by rw [view_copy]; exact hb' _
  have h := spatial_difference hv hq ht hk hlim hr hm _ _ (hi _ hf hb) (hi _ hj hj')
    (fun x => ⟨hb x,hj' x⟩) (fun x hx => hloc _ _ (view_agrees x hx))
  have h' := h.add ((view_average hv hq F hf' hb' b).comp hk.tendsto_atTop)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h'

#print axioms view_agrees
#print axioms local_limit
end Paper2.Saturation
end
