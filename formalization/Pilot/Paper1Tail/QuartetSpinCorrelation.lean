import Pilot.Paper1Tail.QuartetSpinIntensity

/-! Ordered differences count every translate exactly once. The restriction
allows reserved groups to be combined with a separate matching. -/
open MeasureTheory Paper1Full.Resampling Finset Filter
noncomputable section
namespace Paper1Tail.QuartetSpin
set_option maxHeartbeats 1800000
variable {d : ℕ} {G Ω : Type} {E : G → Grid d → Set Ω} {T : G → Finset (Grid d)}
  {x : Grid d} {A : Set Ω} {ω : Ω} {key : Ω → Grid d → Grid d} {sign : Ω → Grid d → ℝ}
  {color : G → Grid d → ℝ}

def orderedWeight (S : Finset (Grid d)) (c : Grid d → ℝ) (y : Grid d) : ℝ :=
  ∑ a ∈ S, ∑ b ∈ S, if b - a = y then c a * c b else 0

theorem orderedWeight_row (S : Finset (Grid d)) (c : Grid d → ℝ) (a y : Grid d) :
    (∑ b ∈ S, if b - a = y then c a * c b else 0) =
      if a + y ∈ S then c a * c (a + y) else 0 := by
  simp only [sub_eq_iff_eq_add,add_comm y a,sum_ite_eq']

theorem orderedWeight_at {S : Finset (Grid d)} {c : Grid d → ℝ} {a : Grid d}
    (ha : a ∈ S) (hs : ∀ b ∈ S, sign ω (x - a + b) = c b)
    (hk : ∀ b, key ω x = key ω (x - a + b) ↔ b ∈ S) (y : Grid d) :
    (∑ b ∈ S, if b - a = y then c a * c b else 0) = signedPair key sign x (x+y) ω := by
  have he : x - a + (a+y) = x+y := by rw [← add_assoc,sub_add_cancel]
  have h := hk (a+y)
  rw [he] at h
  rw [orderedWeight_row,signedPair,if_congr h rfl rfl]
  split
  · rename_i hy
    have hx := hs a ha
    have hz := hs (a+y) hy
    rw [sub_add_cancel] at hx
    rw [he] at hz
    rw [hx,hz]
  · rfl

theorem covers_of_roots
    (hc : ω ∈ A ↔ ∃ g, ω ∈ E g (key ω x))
    (hu : ∀ g j z, ω ∈ E g z → ω ∈ E j z → g = j)
    (hb : ∀ g z, ω ∈ E g z → ∀ a, key ω (z+a) = z ↔ a ∈ T g) : Covers E T x A ω := by
  have fixed (g : G) (a : Grid d) (ha : a ∈ T g) (he : ω ∈ E g (x-a)) : key ω x = x-a := by
    simpa only [sub_add_cancel] using (hb g _ he a).mpr ha
  constructor
  · constructor
    · intro ho
      obtain ⟨g,hg⟩ := hc.mp ho
      refine ⟨g,x-key ω x,(hb g _ hg _).mp ?_,?_⟩
      · rw [add_comm,sub_add_cancel]
      · rw [sub_sub_cancel]
        exact hg
    · rintro ⟨g,a,ha,he⟩
      apply hc.mpr
      exact ⟨g,by rw [fixed g a ha he]; exact he⟩
  · intro g a ha he j b hj hf
    have ht : x-b = x-a := (fixed j b hj hf).symm.trans (fixed g a ha he)
    rw [ht] at hf
    exact ⟨hu j g _ hf he,by have := congrArg (fun r => x-r) ht; simpa only [sub_sub_cancel] using this⟩

theorem same_root_iff {z : Grid d} {g : G} {a : Grid d}
    (hb : ∀ b, key ω (z+b) = z ↔ b ∈ T g) (ha : a ∈ T g) (b : Grid d) :
    key ω (z+a) = key ω (z+b) ↔ b ∈ T g := by
  rw [(hb a).mpr ha,eq_comm,hb]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable G]

theorem group_correlation (hA : MeasurableSet A) (hm : ∀ g b, MeasurableSet (E g b))
    (ht : ∀ g b, μ.real (E g b) = μ.real (E g 0))
    (hc : ∀ᵐ ω ∂μ, Covers E T x A ω)
    (hk : Measurable key) (hn : Measurable sign) (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1)
    (hb : ∀ᵐ ω ∂μ, ∀ g a, a ∈ T g → ω ∈ E g (x-a) →
      (∀ b ∈ T g, sign ω (x-a+b) = color g b) ∧
      (∀ b, key ω x = key ω (x-a+b) ↔ b ∈ T g)) (y : Grid d) :
    HasSum (fun g => μ.real (E g 0) * orderedWeight (T g) (color g) y)
      (∫ ω in A, signedPair key sign x (x+y) ω ∂μ) := by
  apply group_weight (w:=fun g a => ∑ b ∈ T g, if b - a = y then color g a * color g b else 0)
    hA hm ht hc (signedPair_integrable μ hk hn hs x (x+y))
  filter_upwards [hb] with ω h
  intro g a ha he
  exact orderedWeight_at ha (h g a ha he).1 (h g a ha he).2 y

theorem group_origin (hA : MeasurableSet A) (hm : ∀ g b, MeasurableSet (E g b))
    (ht : ∀ g b, μ.real (E g b) = μ.real (E g 0))
    (hc : ∀ᵐ ω ∂μ, Covers E T 0 A ω)
    (hk : Measurable key) (hn : Measurable sign) (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1)
    (hb : ∀ᵐ ω ∂μ, ∀ g z, ω ∈ E g z →
      (∀ a ∈ T g, sign ω (z+a) = color g a) ∧
      (∀ a ∈ T g, ∀ b, key ω (z+a) = key ω (z+b) ↔ b ∈ T g)) (y : Grid d) :
    HasSum (fun g => μ.real (E g 0) * orderedWeight (T g) (color g) y)
      (∫ ω in A, signedPair key sign 0 y ω ∂μ) := by
  have h := group_correlation (color:=color) hA hm ht hc hk hn hs (by
    filter_upwards [hb] with ω h
    intro g a ha he
    exact ⟨(h g _ he).1,by simpa only [sub_add_cancel] using (h g _ he).2 a ha⟩) y
  simpa only [zero_add] using h

theorem total_intensity (hm : ∀ g b, MeasurableSet (E g b))
    (ht : ∀ g b, μ.real (E g b) = μ.real (E g 0))
    (hc : ∀ᵐ ω ∂μ, Covers E T x Set.univ ω) :
    HasSum (fun g => ((T g).card : ℝ) * μ.real (E g 0)) 1 := by
  simpa [Measure.real] using group_intensity MeasurableSet.univ hm ht hc

theorem group_covariance (hm : ∀ g b, MeasurableSet (E g b))
    (ht : ∀ g b, μ.real (E g b) = μ.real (E g 0))
    (hc : ∀ᵐ ω ∂μ, Covers E T 0 Set.univ ω)
    (hk : Measurable key) (hn : Measurable sign) (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1)
    (hb : ∀ᵐ ω ∂μ, ∀ g z, ω ∈ E g z →
      (∀ a ∈ T g, sign ω (z+a) = color g a) ∧
      (∀ a ∈ T g, ∀ b, key ω (z+a) = key ω (z+b) ↔ b ∈ T g)) (y : Grid d) :
    HasSum (fun g => μ.real (E g 0) * orderedWeight (T g) (color g) y / 4)
      ((∫ z, output key sign z 0 * output key sign z y ∂μ.prod (coins d)) - (1/2:ℝ)^2) := by
  rw [covariance μ hk hn hs]
  simpa only [setIntegral_univ,div_eq_mul_inv] using
    (group_origin MeasurableSet.univ hm ht hc hk hn hs hb y).mul_right (4:ℝ)⁻¹

#print axioms orderedWeight_row
#print axioms orderedWeight_at
#print axioms covers_of_roots
#print axioms same_root_iff
#print axioms group_correlation
#print axioms group_origin
#print axioms total_intensity
#print axioms group_covariance
end Paper1Tail.QuartetSpin
end
