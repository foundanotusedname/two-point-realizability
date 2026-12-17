import Pilot.Paper2Full.InteriorSpace
import Pilot.Paper2Full.Superposition
import Pilot.Paper2Full.PairClusters

/-! Interior in the real even sum norm, at fixed positive intensity. -/
open MeasureTheory Set Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.PairProcess
set_option maxHeartbeats 1800000
variable {d : ℕ} {ρ : ℝ} {g h : Space d → ℝ}

theorem Realizable.congr (hg : Realizable d ρ g) (hm : Measurable h)
    (hn : ∀ x, 0 ≤ h x) (he : g =ᵐ[volume] h) : Realizable d ρ h := by
  obtain ⟨Ω,m,P,hP,Z,hz⟩ := hg
  refine ⟨Ω,m,P,hP,Z,hz.intensity_nonneg,hn,hm,hz.measurable,hz.locallyFinite,
    hz.simple,hz.stationary,hz.first,?_⟩
  intro w hw
  refine ⟨(hz.second w hw).1,(hz.second w hw).2.trans ?_⟩
  apply lintegral_congr_ae
  filter_upwards with x
  apply lintegral_congr_ae
  let neg : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.neg ℝ
  have hp : MeasurePreserving (fun y : Space d => x + -y) volume volume :=
    (measurePreserving_add_left volume x).comp neg.measurePreserving
  have hq : ∀ᵐ y ∂volume, g (x + -y) = h (x + -y) := hp.quasiMeasurePreserving.ae he
  filter_upwards [hq] with y hy
  rw [sub_eq_add_neg,hy]

theorem background {F : Space d → ℝ} (hd : 0 < d) (hρ : 0 < ρ) (hm : Measurable F)
    (hi : Integrable F) (hn : ∀ x, 0 ≤ F x) (he : ∀ x, F (-x) = F x)
    (hs : (∫ x, F x) < ρ) : Realizable d ρ (fun x => 1 + F x / ρ^2) := by
  have hm' : Measurable (fun x => 1 + F x / ρ^2) := measurable_const.add (hm.div_const _)
  have hn' : ∀ x, 0 ≤ 1 + F x / ρ^2 := fun x => add_nonneg zero_le_one
    (div_nonneg (hn x) (sq_nonneg _))
  let M := ∫ x, F x
  have hM : 0 ≤ M := integral_nonneg hn
  rcases hM.eq_or_lt with h0|hpos
  · have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp h0.symm
    refine (zero_deficit hd hρ).congr hm' hn' ?_
    filter_upwards [hz] with x hx
    simp [hx]
  · have ha : Realizable d M (fun x => 1 + F x / M^2) := positive_pair hd hm hi hn he hpos
    have hb := zero_deficit hd (show 0 < ρ - M from sub_pos.mpr hs)
    have hsum : M + (ρ-M) = ρ := by ring
    have hc := ha.add hb hd hm' hn' (by
      intro x
      rw [hsum]
      field_simp
      ring)
    rwa [hsum] at hc

theorem attractive_half (hd : 0 < d) (hρ : 0 < ρ) (hm : Measurable h) (hi : Integrable h)
    (he : ∀ x, h (-x) = h x) (hs : (∫ x, |h x|) < 1/(2*Real.exp 1*ρ)) :
    Realizable d (ρ/2) (fun x => 1 + 4 * max (h x) 0) := by
  let F := fun x => ρ^2 * max (h x) 0
  have hmF : Measurable F := measurable_const.mul (hm.max measurable_const)
  have hiF : Integrable F := hi.pos_part.const_mul _
  have hnF : ∀ x, 0 ≤ F x := fun x => mul_nonneg (sq_nonneg _) (le_max_right _ _)
  have heF : ∀ x, F (-x) = F x := by intro x; simp only [F,he]
  have hlt : (∫ x, max (h x) 0) < 1 / (2 * ρ) := by
    have ha : (∫ x, max (h x) 0) ≤ ∫ x, |h x| :=
      integral_mono hi.pos_part hi.abs fun x => max_le (le_abs_self _) (abs_nonneg _)
    have hb : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    exact (ha.trans_lt hs).trans_le (one_div_le_one_div_of_le (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_right hb hρ.le]))
  have hmass : (∫ x, F x) < ρ/2 := by
    rw [show F = (fun x => ρ^2 * max (h x) 0) from rfl,integral_const_mul]
    apply (mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hρ)).trans_le
    exact le_of_eq (by field_simp; ring)
  have hf := background hd (half_pos hρ) hmF hiF hnF heF hmass
  have e : (fun x => 1 + F x / (ρ/2)^2) = (fun x => 1 + 4 * max (h x) 0) := by
    funext x
    dsimp [F]
    field_simp; ring
  rwa [e] at hf

theorem realize_small (hd : 0 < d) (hρ : 0 < ρ)
    (hm : Measurable h) (hi : Integrable h) (hb : ∀ x, |h x| ≤ 1/4)
    (he : ∀ x, h (-x) = h x) (hs : (∫ x, |h x|) < 1/(2*Real.exp 1*ρ)) :
    Realizable d ρ (fun x => 1 + h x) := by
  have ha := repulsive_half hd hρ hm hi hb he hs.le
  have hc := attractive_half hd hρ hm hi he hs
  have hn : ∀ x, 0 ≤ 1 + h x := by
    intro x
    linarith [(abs_le.mp (hb x)).1]
  have hh := ha.add hc hd (measurable_const.add hm) hn (by
    intro x
    rcases le_total (h x) 0 with l|l
    · rw [max_eq_right l,max_eq_left (neg_nonneg.mpr l)]
      ring
    · rw [max_eq_left l,max_eq_right (neg_nonpos.mpr l)]
      ring)
  rwa [add_halves] at hh

def feasible (d : ℕ) (ρ : ℝ) : Set (EvenSpace d) :=
  {p | ∃ k : Space d → ℝ, k =ᵐ[volume] ⇑p.val.fst ∧ Realizable d ρ (fun x => 1 + k x)}

theorem open_region (hd : 0 < d) (hρ : 0 < ρ) :
    smallRegion d ρ ⊆ interior (feasible d ρ) := by
  apply interior_maximal _ (small_open d ρ)
  intro p hp
  have hb : ∀ᵐ x ∂volume, |p.val.fst x| ≤ 1/4 :=
    (ess_bound p).mono fun x hx => hx.trans hp.2.le
  obtain ⟨k,he,hm,hi,hb',hev,hi'⟩ :=
    even_version (L1.integrable_coeFn p.val.fst) hb p.property.2
  exact ⟨k,he,realize_small hd hρ hm hi hb' hev (by rw [hi',← one_norm]; exact hp.1)⟩

theorem target_interior {w : Space d → ℝ} {α C : ℝ} (hd : 0 < d) (hρ : 0 < ρ)
    (hi : Integrable w) (hn : ∀ x, 0 ≤ w x) (he : ∀ x, w (-x) = w x)
    (hw : (∫ x, w x) = 1) (hb : ∀ᵐ x ∂volume, w x ≤ C) (hc : 0 < C)
    (ha : 0 < α) (hs : α < min (1 / (4*C)) (1 / (2 * Real.exp 1 * ρ))) :
    ∃ p ∈ interior (feasible d ρ), ⇑p.val.fst =ᵐ[volume] (fun x => α * w x) := by
  have hab : ∀ᵐ x ∂volume, |α * w x| ≤ α * C := by
    filter_upwards [hb] with x hx
    rw [abs_of_nonneg (mul_nonneg ha.le (hn x))]
    exact mul_le_mul_of_nonneg_left hx ha.le
  obtain ⟨p,hp,h1,h2⟩ := represent (hi.const_mul α) (mul_nonneg ha.le hc.le) hab
    (by filter_upwards with x; rw [he])
  refine ⟨p,open_region hd hρ ?_,hp⟩
  constructor
  · rw [h1]
    simp_rw [abs_of_nonneg (mul_nonneg ha.le (hn _)),integral_const_mul,hw,mul_one]
    exact (lt_min_iff.mp hs).2
  · apply h2.trans_lt
    have h := (lt_div_iff₀ (show 0 < 4*C by positivity)).mp (lt_min_iff.mp hs).1
    linarith

#print axioms Realizable.congr
#print axioms background
#print axioms attractive_half
#print axioms realize_small
#print axioms feasible
#print axioms open_region
#print axioms target_interior
end Paper2.PairProcess
end
