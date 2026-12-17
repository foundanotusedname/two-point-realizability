import Pilot.Paper3Full.WindowSupremum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Paper 3, Theorem on the line. We test random counting measures on bounded
Borel rectangles. Removing the intersection counts ordered distinct points. -/
open MeasureTheory Set Paper3.Line
open scoped ENNReal
noncomputable section
namespace Paper3.PointProcessLine

set_option maxHeartbeats 800000

def box (a l : ℝ) := Ioc a (a+l)
def upper (p : ℝ × ℝ) : ℝ := if p.1 + 1 < p.2 then 1 else 0
def step (p : ℝ × ℝ) : ℝ := if 1 < |p.1 - p.2| then 1 else 0
def integralRect (A B : Set ℝ) (f : ℝ × ℝ → ℝ) :=
  ∫ p in A ×ˢ B, f p ∂(volume.prod volume)

theorem upper_int (a b l : ℝ) :
    IntegrableOn upper (box a l ×ˢ box b l) (volume.prod volume) := by
  have hm : Measurable upper := by
    exact Measurable.ite (measurableSet_lt (measurable_fst.add_const 1) measurable_snd)
      measurable_const measurable_const
  have hB : (volume.prod volume) (box a l ×ˢ box b l) < ⊤ := by
    rw [Measure.prod_prod]
    unfold box
    rw [Real.volume_Ioc,Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  apply ((integrableOn_const (C:=(1:ℝ))).mpr (Or.inr hB)).mono' hm.aestronglyMeasurable
  filter_upwards with p
  unfold upper
  split_ifs <;> norm_num

theorem upper_slice (x b l : ℝ) :
    (∫ y in box b l, upper (x,y)) = max 0 (min l (b+l-x-1)) := by
  have he : (fun y => upper (x,y)) = (Ioi (x+1)).indicator (fun _ => (1:ℝ)) := by
    funext y
    simp [upper,indicator]
  have hI : box b l ∩ Ioi (x+1) = Ioc (max b (x+1)) (b+l) := by
    ext y
    simp [box,max_lt_iff,and_assoc,and_left_comm,and_comm]
  rw [he,setIntegral_indicator measurableSet_Ioi,hI,setIntegral_const,
    Real.volume_real_Ioc,smul_eq_mul,mul_one,max_comm]
  congr 1
  rcases le_total b (x+1) with h | h
  · rw [max_eq_right h,min_eq_right (by linarith)]
    ring
  · rw [max_eq_left h,min_eq_left (by linarith)]
    ring

theorem upper_rect (a b l : ℝ) (hl : 0 ≤ l) :
    integralRect (box a l) (box b l) upper = area a b l := by
  unfold integralRect
  rw [setIntegral_prod upper (upper_int a b l)]
  simp_rw [upper_slice]
  let f := fun x : ℝ => max 0 (min l (b+l-x-1))
  have he := intervalIntegral.integral_comp_add_left (a:=0) (b:=l) f a
  rw [add_zero, intervalIntegral.integral_of_le (by linarith : a ≤ a+l)] at he
  change (∫ x in Ioc a (a+l), f x) = _
  rw [← he]
  apply intervalIntegral.integral_congr
  intro x _
  unfold f
  dsimp only
  rw [show b+l-(a+x)-1 = b-a+l-x-1 by ring]

theorem cross_rect (a b l : ℝ) (hl : 0 ≤ l) (hab : a+l ≤ b) :
    integralRect (box a l) (box b l) step = area a b l := by
  rw [← upper_rect a b l hl]
  apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
  intro p hp
  have h : p.1 ≤ p.2 := hp.1.2.trans (hab.trans hp.2.1.le)
  unfold step upper
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  split_ifs <;> first | rfl | linarith

theorem same_rect (a l : ℝ) (hl : 0 ≤ l) :
    integralRect (box a l) (box a l) step = squareArea l := by
  have hf : step = fun p => upper p + upper p.swap := by
    funext p
    unfold step upper
    simp only [Prod.fst_swap,Prod.snd_swap,lt_abs]
    simp only [show (1 < p.1 - p.2 ∨ 1 < -(p.1 - p.2)) ↔
        p.2+1 < p.1 ∨ p.1+1 < p.2 by
      constructor <;> rintro (h|h)
      · left; linarith
      · right; linarith
      · left; linarith
      · right; linarith]
    by_cases h : p.2+1 < p.1
    · simp [h,show ¬ p.1+1 < p.2 by linarith]
    · simp [h]
  have hs : IntegrableOn (fun p : ℝ × ℝ => upper p.swap)
      (box a l ×ˢ box a l) (volume.prod volume) := by
    have hb := upper_int a a l
    rw [IntegrableOn, ← Measure.prod_restrict] at hb ⊢
    exact hb.swap
  have hh : area a a l = ∫ x in (0:ℝ)..l, max 0 (l-x-1) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hl] at hx
    dsimp only
    rw [min_eq_right (by linarith [hx.1] : a-a+l-x-1 ≤ l),sub_self,zero_add]
  unfold integralRect
  rw [hf, integral_add (upper_int a a l) hs, setIntegral_prod_swap]
  change integralRect (box a l) (box a l) upper + integralRect (box a l) (box a l) upper = _
  rw [upper_rect a a l hl, hh, squareArea,two_mul]

variable {Ω : Type} [MeasurableSpace Ω]

/-- A locally finite counting measure with no repeated point. Integrality is
required on every bounded Borel set, independently of any moment prescription. -/
def SimpleCounting (ν : Measure ℝ) : Prop :=
  (∀ A : Set ℝ, MeasurableSet A → Bornology.IsBounded A → ∃ n : ℕ, ν A = n) ∧
  ∀ x : ℝ, ν {x} ≤ 1

def Stationary (μ : Measure Ω) (ξ : Ω → Measure ℝ) : Prop :=
  ∀ n : ℕ, ∀ A : Fin n → Set ℝ, (∀ i, MeasurableSet (A i)) → ∀ t : ℝ,
    μ.map (fun ω i => ξ ω (A i)) =
      μ.map (fun ω i => ξ ω ((fun u => u+t) ⁻¹' A i))

def RectMoments (μ : Measure Ω) (ξ : Ω → Measure ℝ) (ρ : ℝ) : Prop :=
  (∀ A : Set ℝ, MeasurableSet A → Bornology.IsBounded A →
    HasMean μ (fun ω => (ξ ω).real A) (ρ * volume.real A)) ∧
  ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
    Bornology.IsBounded A → Bornology.IsBounded B →
    HasMean μ (fun ω => (ξ ω).real A * (ξ ω).real B - (ξ ω).real (A ∩ B))
      (ρ^2 * integralRect A B step)

def counts (ξ : Ω → Measure ℝ) (ω : Ω) (a l : ℝ) :=
  ⌊(ξ ω).real (box a l)⌋₊

theorem counts_eq {ν : Measure ℝ} (h : SimpleCounting ν) (a l : ℝ) :
    (⌊ν.real (box a l)⌋₊ : ℝ) = ν.real (box a l) := by
  obtain ⟨n, hn⟩ := h.1 (box a l) measurableSet_Ioc (Metric.isBounded_Ioc _ _)
  simp [measureReal_def, hn]

theorem transfer {μ : Measure Ω} {ξ : Ω → Measure ℝ} {ρ : ℝ}
    (hξ : ∀ᵐ ω ∂μ, SimpleCounting (ξ ω)) (hm : RectMoments μ ξ ρ)
    (D : ℝ) : StepLaw μ (counts ξ) ρ D := by
  constructor
  · intro a l _ hl _
    have hv : volume.real (box a l) = l := by
      rw [box,Real.volume_real_Ioc_of_le (by linarith : a ≤ a+l)]
      ring
    have h := hm.1 (box a l) measurableSet_Ioc (Metric.isBounded_Ioc _ _)
    rw [hv] at h
    have he : (fun ω => (counts ξ ω a l:ℝ)) =ᵐ[μ] fun ω => (ξ ω).real (box a l) := by
      filter_upwards [hξ] with ω hω
      exact counts_eq hω a l
    exact ⟨h.1.congr he.symm, (integral_congr_ae he).trans h.2⟩
  · intro a l _ hl _
    have h := hm.2 (box a l) (box a l) measurableSet_Ioc measurableSet_Ioc
      (Metric.isBounded_Ioc _ _) (Metric.isBounded_Ioc _ _)
    rw [same_rect a l hl, inter_self] at h
    have he : (fun ω => (counts ξ ω a l:ℝ)*((counts ξ ω a l:ℝ)-1)) =ᵐ[μ]
        fun ω => (ξ ω).real (box a l) * (ξ ω).real (box a l) - (ξ ω).real (box a l) := by
      filter_upwards [hξ] with ω hω
      unfold counts
      rw [counts_eq hω]
      ring
    exact ⟨h.1.congr he.symm, (integral_congr_ae he).trans h.2⟩
  · intro a b l _ hl hab _
    have h := hm.2 (box a l) (box b l) measurableSet_Ioc measurableSet_Ioc
      (Metric.isBounded_Ioc _ _) (Metric.isBounded_Ioc _ _)
    have hd : box a l ∩ box b l = ∅ := by
      apply eq_empty_of_forall_not_mem
      exact fun _ hx => (not_lt.mpr (hx.1.2.trans hab)) hx.2.1
    rw [cross_rect a b l hl hab,hd] at h
    have he : (fun ω => (counts ξ ω a l:ℝ)*(counts ξ ω b l:ℝ)) =ᵐ[μ]
        fun ω => (ξ ω).real (box a l) * (ξ ω).real (box b l) - (ξ ω).real ∅ := by
      filter_upwards [hξ] with ω hω
      unfold counts
      rw [counts_eq hω,counts_eq hω]
      simp
    exact ⟨h.1.congr he.symm, (integral_congr_ae he).trans h.2⟩

def realizable : Set ℝ := {ρ | 0 < ρ ∧
  ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (ξ : Ω → Measure ℝ), (∀ A, MeasurableSet A → Measurable (fun ω => ξ ω A)) ∧
      (∀ᵐ ω ∂μ, SimpleCounting (ξ ω)) ∧ Stationary μ ξ ∧ RectMoments μ ξ ρ}

theorem counting_dirac (x : ℝ) : SimpleCounting (Measure.dirac x) := by
  constructor
  · intro A hA _
    by_cases h : x ∈ A
    · exact ⟨1, by simp [Measure.dirac_apply' _ hA,h]⟩
    · exact ⟨0, by simp [Measure.dirac_apply' _ hA,h]⟩
  · intro y
    exact prob_le_one

theorem empty_law : (∀ᵐ _ω : Unit ∂Measure.dirac (), SimpleCounting 0) ∧
    Stationary (Measure.dirac ()) (fun _ => 0) ∧
    RectMoments (Measure.dirac ()) (fun _ => 0) 0 := by
  refine ⟨Filter.Eventually.of_forall (fun _ =>
    ⟨fun _ _ _ => ⟨0,by simp⟩,fun _ => by simp⟩),?_,?_⟩
  · intro n A hA t
    simp
  · constructor <;> intros <;> simp [HasMean,measureReal_def]

theorem uniform_obstruction {ρ : ℝ} (h : ρ ∈ realizable) :
    delta_star ≤ 1-2*ρ ∧ ρ < 498248833196225/10^15 := by
  obtain ⟨_,Ω,m,μ,hp,ξ,_,hξ,_,hm⟩ := h
  letI : MeasurableSpace Ω := m
  letI : IsProbabilityMeasure μ := hp
  exact (rho_strict_upper_1d (fun D _ => transfer hξ hm D)).2

theorem supremum :
    sSup realizable ≤ (1-delta_star)/2 ∧
    (1-delta_star)/2 < 498248833196225 / 10^15 ∧
    sSup ((fun x : ℝ => 2*x) '' realizable) ≤ 1-delta_star ∧
    1-delta_star < 99649766639245 / 10^14 := by
  have hpos : delta_star ≤ 1 :=
    by have h := (rho_strict_upper_1d (fun D _ => empty_process D)).2.1; linarith
  have hδ := delta_star_gt
  by_cases hn : realizable.Nonempty
  · refine ⟨csSup_le hn ?_,by linarith,csSup_le (hn.image _) ?_,by linarith⟩
    · intro ρ h
      linarith [(uniform_obstruction h).1]
    · rintro _ ⟨ρ,h,rfl⟩
      change 2*ρ ≤ 1-delta_star
      linarith [(uniform_obstruction h).1]
  · rw [not_nonempty_iff_eq_empty.mp hn, image_empty, Real.sSup_empty]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- The seam correction applies at every positive realization, for each N ≥ 66. -/
theorem finite_certificate {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → Measure ℝ} {ρ : ℝ} (hξ : ∀ᵐ ω ∂μ, SimpleCounting (ξ ω))
    (hm : RectMoments μ ξ ρ) (N : ℕ) (hN : 66 ≤ N) :
    36 * (∫ ω, (F N (wrap N (fun i => counts ξ ω (start i) (1/3))):ℝ) ∂μ) =
      N * P_poly (1-2*ρ) + 21630 * (1-(1-2*ρ))^2 ∧
    0 ≤ N * P_poly (1-2*ρ) + 21630 * (1-(1-2*ρ))^2 := by
  have h := ((transfer hξ hm ((N:ℝ)/3)).bins (N:=N) le_rfl).certificate hN
  rw [show 1-6*(ρ/3) = 1-2*ρ by ring] at h
  exact h

theorem normalized_supremum :
    sSup ((fun ρ : ℝ => ρ * volume.real (Metric.closedBall (0:ℝ) 1)) '' realizable)
      ≤ 1-delta_star := by
  have hv : volume.real (Metric.closedBall (0:ℝ) 1) = 2 := by
    rw [Real.closedBall_eq_Icc,Real.volume_real_Icc]
    norm_num
  rw [hv, show (fun ρ : ℝ => ρ*2) = (fun ρ : ℝ => 2*ρ) from funext fun _ => mul_comm _ _]
  exact supremum.2.2.1


#print axioms upper_int
#print axioms upper_slice
#print axioms upper_rect
#print axioms cross_rect
#print axioms same_rect
#print axioms counts_eq
#print axioms transfer
#print axioms counting_dirac
#print axioms empty_law
#print axioms uniform_obstruction
#print axioms supremum
#print axioms finite_certificate
#print axioms normalized_supremum
end Paper3.PointProcessLine
