import Pilot.Paper1Closure.TileCount
import Pilot.Paper1Closure.CorrectedBoxBound

/-! Exact support, first moment and second moment of the unconditioned
count law, followed by the matrix estimate for this specific law. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.OldGroups
open Paper1.Closure.Flow
noncomputable section
namespace Paper1.Closure.FlowInput
variable {d n : ℕ} {φ : ℝ}
local instance tileLawUniformProb : IsProbabilityMeasure Paper1Phase.FluxReal.uniform := Paper1Phase.FluxReal.uniform_prob

theorem cube_functional (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1)
    (hn : 8/min φ (1-φ) ≤ (n:ℝ)) (g : ℝ → ℝ) :
    weighted (cubeLaw φ d n) (fun k => g k.val) = ∫ w, ∫ U,
      g (actual φ (boxSites d n) (Layers.join (w,U))) ∂iid Paper1Phase.FluxReal.uniform (Grid d) ∂Arrow.law d := by
  obtain ⟨hi,he⟩ := cube_expect hd φ n (fun k => g k.val)
  have hm : Measurable (fun w : Grid d → Mark => g (cubeIndex φ n w).val) :=
    (measurable_of_finite (fun k : Fin (n^d+1) => g k.val)).comp (cubeIndex_meas hd φ n)
  refine he.symm.trans ((Layers.integrate Greedy.fair Paper1Phase.FluxReal.uniform _ hm hi).trans ?_)
  apply integral_congr_ae
  filter_upwards [exact_faces hd φ] with w hw
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun U => congrArg g (hw _ (cube_capacity hd hp hq hn) U)

theorem cube_support (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1)
    (hn : 8/min φ (1-φ) ≤ (n:ℝ)) (i : Fin (n^d+1)) (hi : cubeLaw φ d n i ≠ 0) :
    min φ (1-φ)*(n:ℝ)^d/2 ≤ (i.val:ℝ) ∧ (i.val:ℝ) ≤ (1-min φ (1-φ)/2)*(n:ℝ)^d := by
  have hb := cube_capacity hd hp hq hn
  have hgood : ∀ᵐ w ∂iid site (Grid d),
      min φ (1-φ)*(n:ℝ)^d/2 ≤ ((cubeIndex φ n w).val:ℝ) ∧
      ((cubeIndex φ n w).val:ℝ) ≤ (1-min φ (1-φ)/2)*(n:ℝ)^d := by
    filter_upwards [(projection d).quasiMeasurePreserving.ae (count_integral_ae hd φ),
      ticket_exact hd φ] with w hw ht
    obtain ⟨k,hk,he⟩ := hw (Prod.snd ∘ w) (boxSites d n)
    obtain ⟨_,_,hl,hu⟩ := capacity hb he
    have heq : ((cubeIndex φ n w).val:ℝ) = (k:ℝ) := (ht _ hb).trans hk
    rw [box_sites_card,Nat.cast_pow] at hl hu
    rw [heq]
    exact ⟨by linarith,hu⟩
  by_contra h
  apply hi
  have hnull : (iid site (Grid d)) {w | cubeIndex φ n w = i} = 0 := by
    apply measure_mono_null _ (ae_iff.mp hgood)
    intro w hw
    change cubeIndex φ n w = i at hw
    intro hh
    apply h
    rwa [hw] at hh
  exact (measureReal_eq_zero_iff (by finiteness)).mpr hnull

theorem cube_moments (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1)
    (hn : 8/min φ (1-φ) ≤ (n:ℝ)) :
    weighted (cubeLaw φ d n) (fun _ => 1) = 1 ∧
    weighted (cubeLaw φ d n) (fun k => (k.val:ℝ) - (n:ℝ)^d*φ) = 0 ∧
    weighted (cubeLaw φ d n) (fun k => ((k.val:ℝ) - (n:ℝ)^d*φ)^2) = (n:ℝ)^d/(3*n) := by
  have hn' : 0 < n := by
    have hα : 0 < min φ (1-φ) := lt_min hp (sub_pos.mpr hq)
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 8/min φ (1-φ)) hn)
  have hm := cube_functional hd hp hq hn (fun x => x)
  have hmean (w : Grid d → Bool) :
      (∫ U, actual φ (boxSites d n) (Layers.join (w,U)) ∂iid Paper1Phase.FluxReal.uniform (Grid d)) =
      φ*(boxSites d n).card := count_mean hd φ w _
  simp only [hmean,box_sites_card,Nat.cast_pow] at hm
  have h0 := (cube_expect hd φ n (fun _ => (1:ℝ))).2.symm
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at hm h0
  refine ⟨h0,?_,?_⟩
  · unfold weighted at *
    simp only [mul_one] at h0
    simp only [mul_sub,sum_sub_distrib,← sum_mul,h0,one_mul,hm]
    ring
  · have hh := cube_functional hd hp hq hn (fun x => (x - (n:ℝ)^d*φ)^2)
    have hv (w : Grid d → Bool) :
        (∫ U, (actual φ (boxSites d n) (Layers.join (w,U)) - (n:ℝ)^d*φ)^2
          ∂iid Paper1Phase.FluxReal.uniform (Grid d)) = (n:ℝ)^d/(3*n) := by
      have hv' := count_variance hd φ w (boxSites d n)
      dsimp only at hv'
      rw [box_sites_card,Nat.cast_pow,mul_comm φ,cube_boundary hd hn'] at hv'
      apply hv'.trans
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [hh]
    simp only [hv,integral_const,measureReal_univ_eq_one,one_smul]

theorem true_box_bound [NeZero n] (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1)
    (hn : 8/min φ (1-φ) ≤ (n:ℝ)) {μ : Measure (Field d)} {C : Grid d → ℝ}
    (hμ : BinaryLaw φ C μ) (hc : Summable C) (hz : (∑' h,C h) = 0) :
    (∑' h, |fullBox (n:=n) μ (cubeLaw φ d n) Fin.val φ h - C h|) ≤
      3*boundaryLoss C n + 4/min φ (1-φ)*Real.sqrt ((∑' z, |C z|)*delta C n) + delta C n +
      2*Real.sqrt (delta C n/(n:ℝ)^d) := by
  obtain ⟨hm,h0,h2⟩ := cube_moments hd hp hq hn
  exact full_box_error hμ hc hz (lt_min hp (sub_pos.mpr hq)) (fun _ => measureReal_nonneg) hm Fin.val
    (fun i hi => (cube_support hd hp hq hn i hi).1) (fun i hi => (cube_support hd hp hq hn i hi).2) h0 h2.le

#print axioms cube_functional
#print axioms cube_support
#print axioms cube_moments
#print axioms true_box_bound
end Paper1.Closure.FlowInput
end
