import Pilot.Paper3Full.PoissonSymmetry
import Pilot.Paper3Full.PoissonCounting
import Pilot.Paper3Full.PoissonFactorial
import Pilot.Paper3Full.LowerConstants
import Pilot.Paper3Full.PoissonStep

/-! Paper 3, Construction. The supremum ranges over arbitrary probability
spaces. The independent blocking model supplies explicit witnesses. -/
open MeasureTheory Set Paper3.PoissonPartition Paper3.PoissonMarked Paper3.BallSlice
open scoped ENNReal Classical
noncomputable section
namespace Paper3.Construction
set_option maxHeartbeats 1200000
variable {d : ℕ} {ρ H r : ℝ} {Ω : Type} [MeasurableSpace Ω]

structure IsStep (P : Measure Ω) (Z : Ω → Measure (Space d)) (ρ : ℝ) : Prop where
  positive : 0 < ρ
  measurable : Measurable Z
  locallyFinite : ∀ᵐ z ∂P, IsLocallyFiniteMeasure (Z z)
  simple : ∀ᵐ z ∂P, ∃ S : Set (Space d), S.Countable ∧ Z z = Measure.count.restrict S
  stationary : ∀ v : Space d, P.map (fun z => (Z z).map (fun x => v+x)) = P.map Z
  first : ∀ A, MeasurableSet A → (∫⁻ z, Z z A ∂P) = volume A * ENNReal.ofReal ρ
  second : ∀ w : Space d → Space d → ℝ≥0∞, Measurable (Function.uncurry w) →
    AEMeasurable (fun z => factorialTwo (Z z) w) P ∧
    (∫⁻ z, factorialTwo (Z z) w ∂P) =
      ∫⁻ x, ∫⁻ y, w x y * (if ‖x-y‖ ≤ 1 then 0 else ENNReal.ofReal (ρ^2))

def Isotropic (P : Measure Ω) (Z : Ω → Measure (Space d)) : Prop :=
  ∀ e : Space d ≃ᵢ Space d, P.map (fun z => (Z z).map e) = P.map Z

def Realizable (d : ℕ) (ρ : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    ∃ Z : Ω → Measure (Space d), IsStep P Z ρ

def strengths (d : ℕ) : Set ℝ := {η | ∃ ρ, Realizable d ρ ∧ η = ρ * V d}
def etaStar (d : ℕ) := sSup (strengths d)
def A (d : ℕ) := GhostOverlap.overlap volume (GhostOverlap.unitKernel d)

theorem A_eq (hd : 0 < d) : A d = 1 - FPS.q d := GhostOverlap.overlap_unit d hd

theorem atom_le {S : Set (Space d)} {x : Space d} (hx : x ∈ S) :
    Measure.dirac x ≤ Measure.count.restrict S := by
  apply Measure.le_iff.mpr
  intro D hD
  rw [Measure.dirac_apply' _ hD,Measure.restrict_apply hD]
  by_cases h : x ∈ D
  · rw [indicator_of_mem h]
    simpa only [Measure.count_singleton] using
      (measure_mono (μ:=Measure.count) (singleton_subset_iff.mpr (show x ∈ D ∩ S from ⟨h,hx⟩)))
  · rw [indicator_of_not_mem h]
    exact zero_le _

/-- A single zero integral excludes all forbidden pairs simultaneously,
including pairs at distance exactly one. -/
theorem IsStep.separated {P : Measure Ω} {Z : Ω → Measure (Space d)} (h : IsStep P Z ρ) :
    ∀ᵐ z ∂P, ∃ S : Set (Space d), Z z = Measure.count.restrict S ∧
      ∀ x y, x ∈ S → y ∈ S → x ≠ y → 1 < dist x y := by
  let w := fun x y : Space d => if ‖x-y‖ ≤ 1 then (1:ℝ≥0∞) else 0
  have hw : Measurable (Function.uncurry w) :=
    Measurable.ite (measurableSet_le (measurable_fst.sub measurable_snd).norm measurable_const)
      measurable_const measurable_const
  obtain ⟨hm,he⟩ := h.second w hw
  have hz : (∫⁻ z, factorialTwo (Z z) w ∂P) = 0 := by
    rw [he]
    have h0 (x y : Space d) : w x y * (if ‖x-y‖ ≤ 1 then 0 else ENNReal.ofReal (ρ^2)) = 0 := by
      unfold w
      split <;> simp
    simp_rw [h0]
    simp
  filter_upwards [h.simple,(lintegral_eq_zero_iff' hm).mp hz] with z hs heq
  obtain ⟨S,_,hS⟩ := hs
  refine ⟨S,hS,?_⟩
  intro x y hx hy hne
  rw [dist_eq_norm]
  by_contra! hxy
  have hx' : Measure.dirac x ≤ Z z := hS.symm ▸ atom_le hx
  have hy' : Measure.dirac y ≤ Z z := hS.symm ▸ atom_le hy
  have ht : (∫⁻ a, ∫⁻ b, if a = b then 0 else w a b ∂Measure.dirac y ∂Measure.dirac x) ≤
      factorialTwo (Z z) w :=
    lintegral_mono' hx' fun a => lintegral_mono' hy' (fun b => by by_cases h : a = b <;> simp [h])
  change factorialTwo (Z z) w = 0 at heq
  rw [heq,lintegral_dirac,lintegral_dirac,if_neg hne] at ht
  simp [w,hxy] at ht

theorem strengths_bdd (d : ℕ) : BddAbove (strengths d) := by
  obtain ⟨N,hN⟩ := packing_mean_bound (A:=B d) Metric.isBounded_closedBall
  refine ⟨(N:ℝ),?_⟩
  rintro η ⟨ρ,⟨Ω,m,P,hP,Z,h⟩,rfl⟩
  have ht := hN P Z h.separated
  rw [h.first (B d) measurableSet_closedBall] at ht
  have hn := ENNReal.toReal_mono (by simp : (N:ℝ≥0∞) ≠ ∞) ht
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal h.positive.le,ENNReal.toReal_natCast] at hn
  rw [mul_comm]
  exact hn

theorem of_density {p : ℝ → ℝ} {b : Space d → ℝ} (hd : 0 < d) (hρ : 0 < ρ)
    (hp : Measurable p) (bp : ∀ t, p t ∈ Icc 0 1) (hm : Measurable b)
    (hi : Integrable b) (hb : ∀ x, b x ∈ Icc (0:ℝ) 1) (he : ∀ x, b (-x) = b x)
    (h1 : mass p (∫ z, b z) = ENNReal.ofReal ρ)
    (h2 : ∀ x, pairDensity p b x = if ‖x‖ ≤ 1 then 0 else ENNReal.ofReal (ρ^2)) :
    IsStep (sampleLaw (intensity d)) (output p b) ρ := by
  refine ⟨hρ,output_measurable hp hm,local_finite hp bp hm hi hb (by rw [h1]; exact ENNReal.ofReal_lt_top),
    ?_,PoissonSymmetry.stationary hd hp hm,?_,?_⟩
  · filter_upwards [output_counting hd p b] with z hz
    exact ⟨_,hz⟩
  · intro D hD
    rw [mean_window hp bp hm hi hb hD,h1]
  · intro w hw
    refine ⟨output_factorial_aemeasurable hd hp hm hw,?_⟩
    rw [output_factorial_density hd hp bp hm hi hb he hw]
    simp_rw [h2]

theorem construction (hd : 0 < d) (hh : H ∈ Ioc (0:ℝ) 1) (hr : r ∈ Ioc (0:ℝ) 1)
    (hbudget : r + ModelOptimum.m H * (1-A d*r^2) ≤ 1) :
    ∃ (p : ℝ → ℝ) (b : Space d → ℝ), Measurable p ∧ (∀ t, p t ∈ Icc (0:ℝ) 1) ∧
      Measurable b ∧ Integrable b ∧ (∀ x, b x ∈ Icc (0:ℝ) 1) ∧ (∀ x, b (-x) = b x) ∧
      IsProbabilityMeasure (sampleLaw (intensity d)) ∧
      IsStep (sampleLaw (intensity d)) (output p b) (H*r/V d) ∧
      Isotropic (sampleLaw (intensity d)) (output p b) ∧ (H*r/V d)*V d = H*r := by
  rw [A_eq hd] at hbudget
  obtain ⟨p,b,hp,bp,hm,hi,hb,hrad,he,_,h1,h2⟩ := PoissonStep.exists_step d hd hh hr hbudget
  exact ⟨p,b,hp,bp,hm,hi,hb,he,sample_prob (intensity d),
    of_density hd (div_pos (mul_pos hh.1 hr.1) (V_pos d)) hp bp hm hi hb he h1 h2,
    PoissonSymmetry.isotropic hd hp hm hrad,div_mul_cancel₀ _ (V_pos d).ne'⟩

theorem root_realization (hd : 0 < d) (hh : H ∈ Ioc (0:ℝ) 1) :
    let r := OverlapBudget.root (ModelOptimum.m H) (A d)
    r ∈ Ioc (0:ℝ) 1 ∧ r + ModelOptimum.m H * (1-A d*r^2) = 1 ∧
      ∃ Z : Sample (SpaceTime d) → Measure (Space d), IsProbabilityMeasure (sampleLaw (intensity d)) ∧
        IsStep (sampleLaw (intensity d)) Z (H*r/V d) ∧ Isotropic (sampleLaw (intensity d)) Z := by
  have hf := LowerConstants.root_exact d hd hh
  rw [← A_eq hd] at hf
  obtain ⟨p,b,_,_,_,_,_,_,hP,hZ,hI,_⟩ := construction hd hh hf.1 hf.2.le
  exact ⟨hf.1,hf.2,output p b,hP,hZ,hI⟩

theorem certificate (hd : 0 < d) {c : ℝ} (hc : ∃ H r : ℝ, H ∈ Ioc (0:ℝ) 1 ∧ r ∈ Ioc (0:ℝ) 1 ∧
    r + ModelOptimum.m H * (1-(1-FPS.q d)*r^2) ≤ 1 ∧ c ≤ H*r) : c ≤ etaStar d := by
  obtain ⟨H,r,hh,hr,hb,hle⟩ := hc
  rw [← A_eq hd] at hb
  obtain ⟨p,b,_,_,_,_,_,_,hP,hZ,_,he⟩ := construction hd hh hr hb
  exact hle.trans (le_csSup (strengths_bdd d)
    ⟨H*r/V d,⟨Sample (SpaceTime d),inferInstance,sampleLaw (intensity d),hP,output p b,hZ⟩,he.symm⟩)

theorem lower_bounds (d : ℕ) (hd : 0 < d) :
    0.52536 ≤ etaStar d ∧ 0.63358 ≤ etaStar 2 ∧ 0.60371 ≤ etaStar 3 := by
  have h := certificate hd (LowerConstants.uniform d hd)
  have h2 := certificate (d:=2) (by decide) LowerConstants.planar
  have h3 := certificate (d:=3) (by decide) LowerConstants.spatial
  norm_num at h h2 h3 ⊢
  exact ⟨h,h2,h3⟩

#print axioms A_eq
#print axioms atom_le
#print axioms IsStep.separated
#print axioms strengths_bdd
#print axioms of_density
#print axioms construction
#print axioms root_realization
#print axioms certificate
#print axioms lower_bounds
end Paper3.Construction
end
