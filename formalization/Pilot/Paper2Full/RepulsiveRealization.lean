import Pilot.Paper3Full.Construction

/-! Paper 2, interior of the realizable region, repulsive summand.
A general even deficit is obtained by the untruncated blocking process.
The correlation argument is the displacement x-y, and all moments are
identities on the spatial counting measure. -/
open MeasureTheory Set Paper3.PoissonPartition Paper3.PoissonMarked
open Paper3.GhostOverlap Paper3.PoissonStep
open scoped ENNReal Convolution
noncomputable section
namespace Paper2.PairProcess
set_option maxHeartbeats 1000000
variable {d : ℕ} {ρ : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- A simple stationary random counting measure, with intensity and full
ordered second factorial density. The law is specified on the sampling
space so that independent realizations can be superposed by products. -/
structure IsPair (P : Measure Ω) (Z : Ω → Measure (Space d)) (ρ : ℝ) (g : Space d → ℝ) : Prop where
  intensity_nonneg : 0 ≤ ρ
  corr_nonneg : ∀ x, 0 ≤ g x
  corr_measurable : Measurable g
  measurable : Measurable Z
  locallyFinite : ∀ᵐ z ∂P, IsLocallyFiniteMeasure (Z z)
  simple : ∀ᵐ z ∂P, ∃ S : Set (Space d), S.Countable ∧ Z z = Measure.count.restrict S
  stationary : ∀ v : Space d, P.map (fun z => (Z z).map (fun x => v+x)) = P.map Z
  first : ∀ A, MeasurableSet A → (∫⁻ z, Z z A ∂P) = volume A * ENNReal.ofReal ρ
  second : ∀ w : Space d → Space d → ℝ≥0∞, Measurable (Function.uncurry w) →
    AEMeasurable (fun z => factorialTwo (Z z) w) P ∧
    (∫⁻ z, factorialTwo (Z z) w ∂P) =
      ∫⁻ x, ∫⁻ y, w x y * ENNReal.ofReal (ρ^2 * g (x-y))

def Realizable (d : ℕ) (ρ : ℝ) (g : Space d → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    ∃ Z : Ω → Measure (Space d), IsPair P Z ρ g

variable {J b : Space d → ℝ} {B : ℝ}

/-- No radial symmetry is assumed for the prescribed even deficit. -/
theorem even_least (hb : Paper3.Ghost.Good volume B b) (hj : J ≤ b)
    (he : b = update volume 1 B J b) (hJ : ∀ x, J (-x) = J x)
    (hl : ∀ c, Paper3.Ghost.Good volume B c → J ≤ c → c = update volume 1 B J c → b ≤ c) :
    ∀ x, b (-x) = b x := by
  let e : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.neg ℝ
  have heJ (x : Space d) : J (e x) = J x := hJ x
  have hle : b ≤ b ∘ e := by
    apply hl
    · refine ⟨hb.meas.comp e.continuous.measurable,fun x => hb.box (e x),
        (e.measurePreserving.integrable_comp hb.int.aestronglyMeasurable).mpr hb.int,?_⟩
      exact (e.measurePreserving.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding b).trans_le hb.mass
    · intro x
      exact (heJ x).symm.trans_le (hj (e x))
    · funext x
      have ht := congrFun he (e x)
      unfold update at ht ⊢
      rw [heJ] at ht
      rw [conv_isometry]
      exact ht
  have hneg (x : Space d) : b x ≤ b (-x) := hle x
  intro x
  exact le_antisymm (by simpa only [neg_neg] using hneg (-x)) (hneg x)

/-- The untruncated budget only uses the upper bound on the mass of J.
In particular no division by the mass of J is needed. -/
theorem inverse (hB : 0 < B) (hm : Measurable J) (hi : Integrable J)
    (hb : ∀ x, J x ∈ Icc (0:ℝ) 1) (he : ∀ x, J (-x) = J x)
    (hsmall : (∫ x, J x) ≤ B/2) :
    ∃ b : Space d → ℝ, Paper3.Ghost.Good volume B b ∧ J ≤ b ∧
      b = update volume 1 B J b ∧ (∀ x, b (-x) = b x) := by
  have hj : Paper3.Ghost.Good volume B J := ⟨hm,hb,hi,by linarith⟩
  have hg : 0 ≤ gain volume J :=
    integral_nonneg (fun x => mul_nonneg (hb x).1 (Paper3.Ghost.conv_box hj x).1)
  have hbudget : (∫ x, J x) + Paper3.ModelOptimum.m 1 / B * (B^2 - gain volume J) ≤ B := by
    rw [endpoint]
    calc
      _ ≤ B/2 + (1/2) / B * B^2 := add_le_add hsmall
        (mul_le_mul_of_nonneg_left (sub_le_self _ hg) (by positivity))
      _ = B := by field_simp; ring
  obtain ⟨b,hb',hle,hfix,hmin⟩ := least ⟨zero_lt_one,le_rfl⟩ hB hj hbudget
  exact ⟨b,hb',hle,hfix,even_least hb' hle hfix he hmin⟩

/-- The direct pair factor splits into the requested correlation and
the exact reciprocal of the common-blocker enhancement. -/
theorem pair_density (hB : 0 < B) (hb : Paper3.Ghost.Good volume B b)
    (hJ : ∀ x, J x ≤ 1) (hfix : b = update volume 1 B J b) (x : Space d) :
    pairDensity (passRule 1 B (∫ z, b z)) b x = ENNReal.ofReal ((1/B)^2 * (1-J x)) := by
  have hx := congrFun hfix x
  unfold update at hx
  have hs : 1-b x = (1-J x)*(1-response 1 ((b ⋆ b) x/B)) := by
    change b x = J x + (1-J x)*response 1 ((b ⋆ b) x/B) at hx
    linear_combination -hx
  have hn := sub_nonneg.mpr (hJ x)
  unfold pairDensity
  rw [hs,ENNReal.ofReal_mul hn,mul_assoc]
  have ht := pass_pair (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩) hB
    (show (b ⋆ b) x ∈ Icc 0 B from Paper3.Ghost.conv_box hb x) (∫ z, b z)
  rw [ht,mul_comm ((1/B)^2),ENNReal.ofReal_mul hn]

/-- Explicit law and output map for the repulsive component. -/
theorem repulsive_output (hd : 0 < d) (hρ : 0 < ρ) (hm : Measurable J) (hi : Integrable J)
    (hb : ∀ x, J x ∈ Icc (0:ℝ) 1) (he : ∀ x, J (-x) = J x)
    (hsmall : (∫ x, J x) ≤ 1/(2*ρ)) :
    ∃ (p : ℝ → ℝ) (b : Space d → ℝ),
      IsPair (sampleLaw (intensity d)) (output p b) ρ (fun x => 1-J x) := by
  let B := 1/ρ
  have hB : 0 < B := div_pos zero_lt_one hρ
  have hh : (∫ x, J x) ≤ B/2 := hsmall.trans_eq (by unfold B; field_simp; ring)
  obtain ⟨b,hb',_,hfix,heven⟩ := inverse hB hm hi hb he hh
  let p := passRule 1 B (∫ z, b z)
  have hp : Measurable p := pass_meas _ _ _
  have bp : ∀ t, p t ∈ Icc (0:ℝ) 1 := pass_mem _ hb'.mass
  have hratio : 1/B = ρ := by simp [B]
  have h1 : mass p (∫ z, b z) = ENNReal.ofReal ρ := by
    rw [show p = passRule 1 B (∫ z, b z) from rfl,
      pass_mass ⟨zero_lt_one,le_rfl⟩ hB,hratio]
  have h2 (x : Space d) : pairDensity p b x = ENNReal.ofReal (ρ^2 * (1-J x)) := by
    exact (pair_density hB hb' (fun y => (hb y).2) hfix x).trans (by rw [hratio])
  refine ⟨p,b,hρ.le,fun x => sub_nonneg.mpr (hb x).2,measurable_const.sub hm,
    output_measurable hp hb'.meas,local_finite hp bp hb'.meas hb'.int hb'.box
      (by rw [h1]; exact ENNReal.ofReal_lt_top),?_,Paper3.PoissonSymmetry.stationary hd hp hb'.meas,?_,?_⟩
  · filter_upwards [output_counting hd p b] with z hz
    exact ⟨_,hz⟩
  · intro A hA
    rw [mean_window hp bp hb'.meas hb'.int hb'.box hA,h1]
  · intro w hw
    refine ⟨output_factorial_aemeasurable hd hp hb'.meas hw,?_⟩
    rw [output_factorial_density hd hp bp hb'.meas hb'.int hb'.box heven hw]
    simp_rw [h2]

/-- Arbitrary measurable even repulsive correlation, including the zero deficit. -/
theorem repulsive (hd : 0 < d) (hρ : 0 < ρ) (hm : Measurable J) (hi : Integrable J)
    (hb : ∀ x, J x ∈ Icc (0:ℝ) 1) (he : ∀ x, J (-x) = J x)
    (hsmall : (∫ x, J x) ≤ 1/(2*ρ)) : Realizable d ρ (fun x => 1-J x) := by
  obtain ⟨p,b,h⟩ := repulsive_output hd hρ hm hi hb he hsmall
  exact ⟨Sample (SpaceTime d),inferInstance,sampleLaw (intensity d),sample_prob _,output p b,h⟩

theorem zero_deficit (hd : 0 < d) (hρ : 0 < ρ) : Realizable d ρ (fun _ => 1) := by
  have h := repulsive (d:=d) (J:=fun _ => 0) hd hρ measurable_const (integrable_zero _ _ _)
    (by intro x; exact ⟨le_rfl,zero_le_one⟩) (by intro x; rfl)
    (by rw [integral_zero]; positivity)
  simpa only [sub_zero] using h

/-- The prescribed negative part at half intensity for Paper 2, § Interior.
Here h is a bounded even representative of the perturbation. -/
theorem repulsive_half {h : Space d → ℝ} (hd : 0 < d) (hρ : 0 < ρ)
    (hm : Measurable h) (hi : Integrable h) (hb : ∀ x, |h x| ≤ 1/4)
    (he : ∀ x, h (-x) = h x) (hsmall : (∫ x, |h x|) ≤ 1/(2*Real.exp 1*ρ)) :
    Realizable d (ρ/2) (fun x => 1-4*max (-h x) 0) := by
  have hn : Integrable (fun x => max (-h x) 0) := hi.neg_part
  have hle (x : Space d) : max (-h x) 0 ≤ |h x| := max_le (neg_le_abs _) (abs_nonneg _)
  refine repulsive (J:=fun x => 4*max (-h x) 0) hd (by positivity)
    (measurable_const.mul (hm.neg.max measurable_const)) (hn.const_mul 4) ?_ ?_ ?_
  · intro x
    change 4*max (-h x) 0 ∈ Icc (0:ℝ) 1
    exact ⟨mul_nonneg (by norm_num) (le_max_right _ _),by linarith [(hle x).trans (hb x)]⟩
  · intro x
    change 4*max (-h (-x)) 0 = 4*max (-h x) 0
    rw [he x]
  · rw [integral_const_mul]
    have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc
      _ ≤ 4 * (1/(2*Real.exp 1*ρ)) :=
        mul_le_mul_of_nonneg_left ((integral_mono hn hi.abs hle).trans hsmall) (by norm_num)
      _ ≤ _ := by
        rw [← mul_div_assoc, mul_one]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        linarith [mul_le_mul_of_nonneg_right he2 hρ.le]

/-- Choose one bounded Borel representative for both independent components.
The hypotheses on the input function are only almost everywhere. -/
theorem even_version {h : Space d → ℝ} (hi : Integrable h)
    (hb : ∀ᵐ x ∂volume, |h x| ≤ 1/4) (he : ∀ᵐ x ∂volume, h (-x) = h x) :
    ∃ k : Space d → ℝ, k =ᵐ[volume] h ∧ Measurable k ∧ Integrable k ∧
      (∀ x, |k x| ≤ 1/4) ∧ (∀ x, k (-x) = k x) ∧ (∫ x, |k x|) = ∫ x, |h x| := by
  let f := hi.aemeasurable.mk h
  have hf : Measurable f := hi.aemeasurable.measurable_mk
  have hfh : f =ᵐ[volume] h := hi.aemeasurable.ae_eq_mk.symm
  let e : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.neg ℝ
  have hfr : ∀ᵐ x ∂volume, f (-x) = h (-x) := e.measurePreserving.quasiMeasurePreserving.ae hfh
  let u := fun x => (f (-x)+f x)/2
  have hu : Measurable u := ((hf.comp measurable_neg).add hf).div_const 2
  let k := fun x => max (-(1/4)) (min (u x) (1/4))
  have hk : k =ᵐ[volume] h := by
    filter_upwards [hfh,hfr,hb,he] with x hx hr ha heq
    have huv : u x = h x := by unfold u; rw [hr,heq,hx]; ring
    unfold k
    rw [huv,min_eq_left (abs_le.mp ha).2,max_eq_right (abs_le.mp ha).1]
  refine ⟨k,hk,measurable_const.max (hu.min measurable_const),hi.congr hk.symm,?_,?_,?_⟩
  · intro x
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
  · intro x
    unfold k u
    rw [neg_neg,add_comm (f x) (f (-x))]
  · apply integral_congr_ae
    filter_upwards [hk] with x hx using congrArg abs hx

#print axioms IsPair
#print axioms Realizable
#print axioms even_least
#print axioms inverse
#print axioms pair_density
#print axioms repulsive_output
#print axioms repulsive
#print axioms zero_deficit
#print axioms repulsive_half
#print axioms even_version
end Paper2.PairProcess
end
