import Pilot.Paper3Full.PoissonDensityUnique
import Pilot.Paper3Full.PoissonEarliest
import Pilot.Paper3Full.ModelDominated
import Pilot.Paper3Full.PoissonStep

/-! Paper 3, necessity in the criterion for the independent blocking class.
The positive rate and the two output moment identities determine the budget
and the earliest pass rule. Both finite and infinite time horizons occur. -/
open MeasureTheory Real Set Filter Paper3.PoissonMarked Paper3.PoissonPartition
open Paper3.PoissonEarliest Paper3.PoissonStep Paper3.ModelDominated
open Paper3.GhostOverlap
open Paper3.BallSlice (E V)
open scoped ENNReal Convolution
noncomputable section
namespace Paper3.ModelEarly
variable {d : ℕ} {p : ℝ → ℝ} {b : E d → ℝ} {ρ H B C a : ℝ}

theorem passRule_le (hp : Measurable p) (bp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (hB : 0 < B) (hC : 0 ≤ C) (hh : H ∈ Ioc (0:ℝ) 1)
    (hm : mass p B = ENNReal.ofReal (H/B)) :
    pairTime (passRule H B B) B C ≤ pairTime p B C := by
  by_cases h : H = 1
  · subst H
    rw [passRule,if_pos rfl]
    exact (earliest_full bp hB hm C).le
  rw [passRule,if_neg h]
  exact earliest hp bp hB hC hh.1 (lt_of_le_of_ne hh.2 h) hm

/-- Compare escape factors by cancelling the time integral of the earliest
rule, whose positivity and finiteness follow from its exact product. -/
theorem response_le (hp : Measurable p) (bp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (hB : 0 < B) (hC : C ∈ Icc 0 B) (hh : H ∈ Ioc (0:ℝ) 1)
    (hm : mass p B = ENNReal.ofReal (H/B))
    (he : ENNReal.ofReal (1-a) * pairTime p B C = ENNReal.ofReal ((H/B)^2)) :
    response H (C/B) ≤ a := by
  have hpass := pass_pair hh hB hC B
  let F := ENNReal.ofReal (1-response H (C/B))
  let T := pairTime (passRule H B B) B C
  have hpos : 0 < F*T := hpass.symm ▸ ENNReal.ofReal_pos.mpr (pow_pos (div_pos hh.1 hB) 2)
  have hn : F*T ≠ ∞ := hpass.symm ▸ ENNReal.ofReal_ne_top
  have hf : F ≠ 0 := by
    intro h
    rw [h,zero_mul] at hpos
    exact (lt_irrefl _) hpos
  have ht : T ≠ 0 := by
    intro h
    rw [h,mul_zero] at hpos
    exact (lt_irrefl _) hpos
  have hT : T ≠ ∞ := (ENNReal.lt_top_of_mul_ne_top_right hn hf).ne
  have hle : ENNReal.ofReal (1-a) * T ≤ F * T :=
    (mul_le_mul_left' (passRule_le hp bp hB hC.1 hh hm) _).trans_eq (he.trans hpass.symm)
  have hz : C/B ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hC.1 hB.le,(div_le_one hB).mpr hC.2⟩
  have hreal := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (response_bound hh hz).2.2)).mp
    ((ENNReal.mul_le_mul_right ht hT).mp hle)
  linarith

theorem outside_early (hp : Measurable p) (bp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (hb : Ghost.Good volume B b) (hB : 0 < B) (heB : (∫ x, b x) = B)
    (hh : H ∈ Ioc (0:ℝ) 1) (hm : mass p B = ENNReal.ofReal (H/B))
    (hs : pairDensity p b =ᵐ[volume]
      (fun x => if ‖x‖ ≤ 1 then 0 else ENNReal.ofReal ((H/B)^2))) :
    ∀ᵐ x ∂volume, 1 < ‖x‖ → response H (Ghost.conv volume b x/B) ≤ b x := by
  filter_upwards [hs] with x hx h
  apply response_le hp bp hB (Ghost.conv_box hb x) hh hm
  change ENNReal.ofReal (1-b x) * pairTime p B ((b ⋆ b) x) = _
  unfold pairDensity at hx
  rw [heB] at hx
  exact hx.trans (if_neg (not_le.mpr h))

/-- Canonical normalized parameters H = ρ B and r = V_d / B. -/
theorem passes_of_density (hp : Measurable p) (bp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (hm : Measurable b) (hi : Integrable b) (hb : ∀ x, b x ∈ Icc (0:ℝ) 1)
    (hρ : 0 < ρ) (hmass : mass p (∫ x, b x) = ENNReal.ofReal ρ)
    (hs : pairDensity p b =ᵐ[volume] (fun x => if ‖x‖ ≤ 1 then 0 else ENNReal.ofReal (ρ^2))) :
    let M := ∫ x, b x
    ρ*M ∈ Ioc (0:ℝ) 1 ∧ V d/M ∈ Ioc (0:ℝ) 1 ∧ Passes d (ρ*M) M ∧
      ρ*V d = (ρ*M)*(V d/M) := by
  let M := ∫ x, b x
  have hmp : 0 < mass p M := by rw [show mass p M = _ from hmass]; exact ENNReal.ofReal_pos.mpr hρ
  obtain ⟨hin,hV⟩ := core_of_step_density hp bp hi hb hmp hs
  have hM : 0 < M := (BallSlice.V_pos d).trans_le hV
  have hle : ρ ≤ 1/M := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 1/M)).mp
    rw [← hmass]
    exact mass_le bp hM
  have hh : ρ*M ∈ Ioc (0:ℝ) 1 := ⟨mul_pos hρ hM,(le_div_iff₀ hM).mp hle⟩
  have hr : V d/M ∈ Ioc (0:ℝ) 1 := ⟨div_pos (BallSlice.V_pos d) hM,(div_le_one hM).mpr hV⟩
  have hg : Ghost.Good volume M b := ⟨hm,hb,hi,le_rfl⟩
  refine ⟨hh,hr,passes_of_early hh hM hg hin ?_,?_⟩
  · apply outside_early hp bp hg hM rfl hh
    · rw [mul_div_cancel_right₀ _ hM.ne']
      exact hmass
    · rw [mul_div_cancel_right₀ _ hM.ne']
      exact hs
  · field_simp
    ring

theorem output_passes (hd : 0 < d) (hp : Measurable p) (bp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (hm : Measurable b) (hi : Integrable b) (hb : ∀ x, b x ∈ Icc (0:ℝ) 1)
    (he : ∀ x, b (-x) = b x) (hρ : 0 < ρ)
    (hfirst : (∫⁻ z, output p b z (BallSlice.B d) ∂sampleLaw (intensity d)) =
      volume (BallSlice.B d) * ENNReal.ofReal ρ)
    (hsecond : ∀ w : E d → E d → ℝ≥0∞, Measurable (Function.uncurry w) →
      (∫⁻ z, factorialTwo (output p b z) w ∂sampleLaw (intensity d)) =
        ∫⁻ x, ∫⁻ y, w x y * (if ‖x-y‖ ≤ 1 then 0 else ENNReal.ofReal (ρ^2))) :
    ∃ H r : ℝ, H ∈ Ioc (0:ℝ) 1 ∧ r ∈ Ioc (0:ℝ) 1 ∧ Passes d H (V d/r) ∧ ρ*V d = H*r := by
  obtain ⟨hmu,hs,_⟩ := output_step_converse hd hp bp hm hi hb he hρ hfirst hsecond
  obtain ⟨hh,hr,hP,heq⟩ := passes_of_density hp bp hm hi hb hρ hmu hs
  refine ⟨_,_,hh,hr,?_,heq⟩
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (BallSlice.V_pos d).ne']
  exact hP

#print axioms passRule_le
#print axioms response_le
#print axioms outside_early
#print axioms passes_of_density
#print axioms output_passes
end Paper3.ModelEarly
end
