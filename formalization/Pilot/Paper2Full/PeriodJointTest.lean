import Pilot.Paper2Full.PeriodVagueLimit

/-!
# Integrating a jointly continuous test against a varying configuration

The support in the spatial coordinate lies in a common compact set. A
continuous cut-off bounds the visible mass on a neighborhood of any law.
-/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2800000
variable {d : ℕ} {A : Type} [TopologicalSpace A]

theorem support_of_window {K : Set (Space d)} (hk : IsCompact K)
    {f : Space d → ℝ} (hz : ∀ x ∉ K, f x = 0) : HasCompactSupport f := by
  apply hk.of_isClosed_subset (isClosed_tsupport _)
  exact closure_minimal (fun x hx => Classical.byContradiction fun hn => hx (hz x hn)) hk.isClosed

theorem continuous_joint_integral (Z : A → LocalConfig d) (hZ : Continuous Z)
    (f : A → Space d → ℝ) (hf : Continuous f.uncurry) {K : Set (Space d)} (hk : IsCompact K)
    (hz : ∀ a x, x ∉ K → f a x = 0) : Continuous (fun a => localIntegral (Z a) (f a)) := by
  obtain ⟨H,hH,_,sH,hp⟩ := exists_continuous_one_zero_of_isCompact hk isClosed_empty
    (disjoint_empty K)
  have hc (a : A) : Continuous (f a) := hf.comp (continuous_const.prodMk continuous_id)
  have hs (a : A) : HasCompactSupport (f a) := support_of_window hk (hz a)
  have hi (a b : A) := local_test_integrable (Z a) (hc b) (hs b)
  rw [continuous_iff_continuousAt]
  intro b
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := |localIntegral (Z b) H| + 1
  have hC : 0 < C := by unfold C; positivity
  have hcC : localIntegral (Z b) H < C := lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
  let δ := ε / 2 / C
  have hd : 0 < δ := by unfold δ; positivity
  have heq : C * δ = ε / 2 := mul_div_cancel₀ _ hC.ne'
  let B : Set (A × Space d) := {p | |f p.1 p.2 - f b p.2| < δ}
  have ho : IsOpen B := isOpen_lt (hf.sub ((hc b).comp continuous_snd)).abs continuous_const
  have hsub : ({b} : Set A) ×ˢ K ⊆ B := by
    rintro ⟨a,x⟩ ⟨ha,_⟩
    have h : a = b := ha
    simpa [B,h] using hd
  obtain ⟨U,V,hu,_,hb,hv,h⟩ := generalized_tube_lemma isCompact_singleton hk ho hsub
  have hmass : Tendsto (fun a => localIntegral (Z a) H) (𝓝 b) (𝓝 (localIntegral (Z b) H)) :=
    ((local_integral_continuous H.continuous sH).comp hZ).continuousAt
  have htest : Tendsto (fun a => localIntegral (Z a) (f b)) (𝓝 b) (𝓝 (localIntegral (Z b) (f b))) :=
    ((local_integral_continuous (hc b) (hs b)).comp hZ).continuousAt
  filter_upwards [hu.mem_nhds (hb rfl),hmass.eventually (gt_mem_nhds hcC),
    Metric.tendsto_nhds.mp htest (ε/2) (by positivity)] with a ha hm he
  change localIntegral (Z a) H < C at hm
  have hbound : |localIntegral (Z a) (f a) - localIntegral (Z a) (f b)| ≤ localIntegral (Z a) H * δ := by
    unfold localIntegral
    rw [← integral_sub (hi a a) (hi a b),← integral_mul_const,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono ((hi a a).sub (hi a b)).norm
      ((local_test_integrable (Z a) H.continuous sH).mul_const δ)
    intro x
    change ‖f a x - f b x‖ ≤ H x * δ
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ K
    · have hone : H x = (1 : ℝ) := hH hx
      rw [hone,one_mul]
      exact le_of_lt (show |f a x - f b x| < δ from @h (a,x) ⟨ha,hv hx⟩)
    · rw [hz a x hx,hz b x hx,sub_self,abs_zero]
      exact mul_nonneg (hp x).1 hd.le
  have hsmall := hbound.trans (mul_le_mul_of_nonneg_right hm.le hd.le)
  rw [heq] at hsmall
  rw [Real.dist_eq] at he ⊢
  exact (abs_sub_le _ (localIntegral (Z a) (f b)) _).trans_lt (by linarith only [hsmall,he])

#print axioms support_of_window
#print axioms continuous_joint_integral
end Paper2.Period
