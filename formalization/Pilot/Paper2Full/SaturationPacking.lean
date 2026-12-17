import Pilot.Paper2Full.SaturationDensity

/-! The distance set supplies the same separation and counting bound on all
samples, independently of their density and of a containing template. -/
open Set Matrix Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 1300000
variable {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}

def supported (V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ) (X : Set (Fin d → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Real.sqrt (sizeSq (x-y)) ∈ DistSet V

theorem common_separation [Nonempty (Fin d)] (hv : generic V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X, supported V X → ∀ x y : X, ‖x.val - y.val‖ < δ → x = y := by
  obtain ⟨ε,he,H⟩ := allowed_gap hv
  obtain ⟨δ,hd,hd'⟩ := exists_pos_mul_lt he (d:ℝ)
  refine ⟨min δ 1,lt_min hd zero_lt_one,?_⟩
  intro X hX x y hxy
  by_contra hne
  obtain ⟨t,ht,h0,heq⟩ := hX _ x.property _ y.property (fun e => hne (Subtype.ext e))
  have hs := congrArg (fun u : ℝ => u^2) heq
  change (Real.sqrt (sizeSq (x.val-y.val)))^2 = (Real.sqrt (sizeSq (pt V t)))^2 at hs
  rw [Real.sq_sqrt (size_nonneg _),Real.sq_sqrt (size_nonneg (pt V t))] at hs
  have hlo := (H t ht h0).trans_eq hs.symm
  have hsq : ‖x.val - y.val‖^2 ≤ δ := by
    obtain ⟨h₀,h₁⟩ := lt_min_iff.mp hxy
    nlinarith [norm_nonneg (x.val - y.val)]
  exact (not_le.mpr hd') (hlo.trans ((size_le_norm _).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity))))

theorem packing [Nonempty (Fin d)] (hv : generic V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X, supported V X → ∀ n, (X ∩ cube d n).Finite ∧
      ((X ∩ cube d n).ncard : ℝ) ≤ C * (2 * radius n)^d := by
  classical
  obtain ⟨δ,hd,hsep⟩ := common_separation hv
  let C := (2*(4/δ)+3)^d
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro X hX n
  have hr := radius_pos n
  have haux (s : Finset (Fin d → ℝ)) (hs : (s : Set (Fin d → ℝ)) ⊆ X ∩ cube d n) :
      (s.card : ℝ) ≤ C * (2 * radius n)^d := by
    have he : s.filter (· ∈ X) = s := Finset.filter_true_of_mem fun _ hx => (hs hx).1
    have hb := cube_count (S := s.subtype (· ∈ X)) ((↑) : X → Fin d → ℝ)
      (radius_ge n) hd (fun i hi => by
        have hi' := (hs (Finset.mem_subtype.mp hi)).2
        have hh : ‖i.val‖ ≤ radius n := by simpa only [cube,mem_closedBall,dist_zero_right] using hi'
        linarith) (hsep X hX)
    rw [Finset.card_subtype,he] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (by linarith) d) hc)
  have hf : (X ∩ cube d n).Finite := by
    by_contra hi
    obtain ⟨k,hk⟩ := exists_nat_gt (C * (2 * radius n)^d)
    obtain ⟨s,hs,he⟩ := Set.Infinite.exists_subset_card_eq hi k
    have hb := haux s hs
    rw [he] at hb
    exact (not_le.mpr hk) hb
  refine ⟨hf,?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact haux _ (by rw [hf.coe_toFinset])

theorem counting_cube {X : Set (Fin d → ℝ)} {n : ℕ} (hf : (X ∩ cube d n).Finite) :
    (Measure.count.restrict X) (cube d n) = (↑(X ∩ cube d n).ncard : ℝ≥0∞) := by
  rw [Measure.restrict_apply (show MeasurableSet (cube d n) from measurableSet_closedBall),
    inter_comm,Measure.count_apply_finite _ hf,Set.ncard_eq_toFinset_card _ hf]

#print axioms common_separation
#print axioms packing
#print axioms counting_cube
end Paper2.Saturation
end
