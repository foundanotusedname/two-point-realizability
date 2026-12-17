import Pilot.Paper2Full.CanonicalForbidden
import Pilot.Paper2Full.CubeExhaustion
import Pilot.Paper2Full.TargetKernel
import Pilot.Paper2Full.RepulsiveRealization

/-! If a displacement of infinite energy is never observed inside a box,
the everywhere positive pair density forces the forbidden set to be null. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1750000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {ρ : ℝ} {g : Space d → ℝ} {p : Space d → ℝ≥0∞}

def forbidden (p : Space d → ℝ≥0∞) (s : Set (Space d)) (a b : Space d) : ℝ≥0∞ :=
  if a ∈ s ∧ b ∈ s ∧ p (a-b) = ∞ then 1 else 0

theorem forbidden_meas (hp : Measurable p) {s : Set (Space d)} (hs : MeasurableSet s) :
    Measurable (Function.uncurry (forbidden p s)) := by
  have he : MeasurableSet {t : Space d × Space d | p (t.1-t.2) = ∞} :=
    (hp.comp (measurable_fst.sub measurable_snd)) (measurableSet_singleton ∞)
  exact Measurable.ite ((measurable_fst hs).inter ((measurable_snd hs).inter he))
    measurable_const measurable_const

private theorem null_sections {D : Type} [MeasurableSpace D] {μ : Measure D} [SFinite μ]
    {W : D → D → ℝ≥0∞} (hm : Measurable (Function.uncurry W))
    (hz : (∫⁻ a, ∫⁻ b, W a b ∂μ ∂μ) = 0) : ∀ᵐ a ∂μ, ∀ᵐ b ∂μ, W a b = 0 := by
  have h1 : Measurable (fun a => ∫⁻ b, W a b ∂μ) := hm.lintegral_prod_right'
  filter_upwards [(lintegral_eq_zero_iff h1).mp hz] with a ha
  have h2 : Measurable (W a) := hm.comp (show Measurable (fun b : D => (a,b)) from measurable_const.prodMk measurable_id)
  exact (lintegral_eq_zero_iff h2).mp ha

theorem no_forbidden_sites (hr : 0 < ρ) (h : IsPair P Z ρ g) (hg : ∀ x, 0 < g x)
    (hp : Measurable p) (h0 : ∀ n : ℕ,
      (∫⁻ ω, factorialTwo (Z ω) (forbidden p (cube d (2*((n : ℝ)+1)))) ∂P) = 0) :
    ∀ᵐ u ∂volume, p u ≠ ∞ := by
  let B := fun n : ℕ => cube d (2*((n : ℝ)+1))
  let W := fun n (a b : Space d) => forbidden p (B n) a b * ENNReal.ofReal (ρ^2*g (a-b))
  have he (n : ℕ) : ∀ᵐ a ∂volume, ∀ᵐ b ∂volume, W n a b = 0 := by
    have hw := forbidden_meas hp (s:=B n) (cube_open _).measurableSet
    have hm : Measurable (Function.uncurry (W n)) := hw.mul
      (measurable_const.mul (h.corr_measurable.comp (measurable_fst.sub measurable_snd))).ennreal_ofReal
    have hz : (∫⁻ a, ∫⁻ b, W n a b) = 0 := (h.second _ hw).2.symm.trans (h0 n)
    exact null_sections (W:=W n) hm hz
  obtain ⟨a,ha⟩ := (ae_all_iff.mpr he).exists
  have ht : ∀ᵐ b ∂volume, p (a-b) ≠ ∞ := by
    filter_upwards [ae_all_iff.mpr ha] with b hb
    let e := EuclideanSpace.equiv (Fin d) ℝ
    obtain ⟨n,hn⟩ := exists_nat_gt (max (dist (e a) 0) (dist (e b) 0))
    have ha' : a ∈ B n := by
      change e a ∈ Metric.ball 0 (2*((n:ℝ)+1)/2)
      apply Metric.mem_ball.mpr
      linarith [(le_max_left _ _).trans_lt hn]
    have hb' : b ∈ B n := by
      change e b ∈ Metric.ball 0 (2*((n:ℝ)+1)/2)
      apply Metric.mem_ball.mpr
      linarith [(le_max_right _ _).trans_lt hn]
    intro hbad
    have hw := hb n
    have hne : ENNReal.ofReal (ρ^2*g (a-b)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos (sq_pos_of_pos hr) (hg _))).ne'
    simp only [W,forbidden,ha',hb',hbad,and_self,if_true,one_mul] at hw
    exact hne hw
  let F := fun u => if p u = ∞ then (1 : ℝ≥0∞) else 0
  have hF : Measurable F := Measurable.ite (hp (measurableSet_singleton ∞)) measurable_const measurable_const
  have hz : (∫⁻ u, F u) = 0 := by
    rw [← lintegral_sub_left_eq_self F a]
    refine Eq.trans (lintegral_congr_ae (g:=fun _ => 0) ?_) lintegral_zero
    filter_upwards [ht] with b hb
    simp [F,hb]
  filter_upwards [(lintegral_eq_zero_iff hF).mp hz] with u hu
  intro htop
  simp [F,htop] at hu

#print axioms forbidden_meas
#print axioms no_forbidden_sites
end Paper2.Canonical
end
