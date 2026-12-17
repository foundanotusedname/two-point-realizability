import Pilot.Paper1Full.AnchorDensity
import Pilot.Paper1Full.RiskSummability

/-! Start events for the reserved squares. Strict minima give a disjoint
packing on every input, and ties have probability zero. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.RiskSummability Paper1Full.AnchorDensity
noncomputable section
namespace Paper1Tail.Reserve
variable {d : ℕ}

def window (x : Grid d) (r : ℕ) := (box d r).image (x+·)

theorem window_mem {x y : Grid d} {r : ℕ} : y ∈ window x r ↔ y-x ∈ box d r := by
  rw [window,mem_image]
  exact ⟨by rintro ⟨u,hu,rfl⟩; simpa using hu,fun h => ⟨y-x,h,add_sub_cancel _ _⟩⟩

theorem window_center (x : Grid d) (r : ℕ) : x ∈ window x r := by
  rw [window_mem,sub_self,box_mem]
  simp

theorem window_card (x : Grid d) (r : ℕ) : (window x r).card = (2*r+1)^d := by
  rw [window,card_image_of_injective _ (add_right_injective _),box_card]

def start (x : Grid d) (r : ℕ) :=
  {ω : Grid d → ℝ | ∀ y ∈ (window x r).erase x, ω x < ω y}

theorem start_meas (x : Grid d) (r : ℕ) : MeasurableSet (start x r) := by
  rw [show start x r = ⋂ y ∈ (window x r).erase x, {ω : Grid d → ℝ | ω x < ω y} by
    ext; simp [start]]
  exact MeasurableSet.biInter (countable_toSet _) fun _ _ => measurableSet_lt
    (measurable_pi_apply _) (measurable_pi_apply _)

theorem start_density (x : Grid d) (r : ℕ) :
    (iid uniformMark (Grid d)).real (start x r) = 1 / ((2:ℝ)*r+1)^d := by
  have he : start x r =ᵐ[iid uniformMark (Grid d)] minimum (window x r) x := by
    have hn : ∀ᵐ ω ∂iid uniformMark (Grid d), ∀ y, y ≠ x → ω y ≠ ω x := by
      rw [ae_all_iff]
      intro y
      by_cases h : y = x
      · simp [h]
      · exact (labels_ne uniformMark h).mono fun _ ih _ => ih
    filter_upwards [hn] with ω hw
    apply propext
    constructor
    · intro h y hy
      by_cases he : y = x
      · rw [he]
      · exact (h y (mem_erase.mpr ⟨he,hy⟩)).le
    · intro h y hy
      obtain ⟨hne,hm⟩ := mem_erase.mp hy
      exact lt_of_le_of_ne (h y hm) (hw y hne).symm
  rw [measureReal_congr he,minimum_probability uniformMark _ (window_center x r),window_card]
  push_cast
  rfl

theorem start_local {x : Grid d} {r : ℕ} {ω ω' : Grid d → ℝ}
    (hh : ∀ u ∈ window x r, ω u = ω' u) : ω ∈ start x r ↔ ω' ∈ start x r := by
  apply forall_congr'
  intro y
  apply forall_congr'
  intro hy
  rw [hh _ (window_center x r),hh _ (mem_erase.mp hy).2]

theorem start_shift (x b : Grid d) (r : ℕ) (ω : Grid d → ℝ) :
    ω ∈ start (b+x) r ↔ shift b ω ∈ start x r := by
  constructor
  · intro h y hy
    apply h (b+y)
    rw [mem_erase,window_mem,add_sub_add_left_eq_sub]
    rw [mem_erase,window_mem] at hy
    exact ⟨fun he => hy.1 (add_left_cancel he),hy.2⟩
  · intro h y hy
    have hm : y-b ∈ (window x r).erase x := by
      rw [mem_erase,window_mem,sub_sub]
      rw [mem_erase,window_mem] at hy
      exact ⟨fun e => hy.1 (by rw [← e];abel),hy.2⟩
    simpa only [shift,add_sub_cancel] using h (y-b) hm

theorem start_excludes {x y : Grid d} {r : ℕ} {ω : Grid d → ℝ} (hx : ω ∈ start x r)
    (hy : ω ∈ start y r) (h : y ∈ window x r) : y = x := by
  by_contra hne
  have hh : x ∈ window y r := by
    rw [window_mem,box_mem] at h ⊢
    intro i
    have ht := h i
    simp only [Pi.sub_apply] at ht ⊢
    omega
  exact (not_le_of_gt (hx y (mem_erase.mpr ⟨hne,h⟩))) (hy x (mem_erase.mpr ⟨Ne.symm hne,hh⟩)).le

#print axioms window_mem
#print axioms window_card
#print axioms start_meas
#print axioms start_density
#print axioms start_local
#print axioms start_shift
#print axioms start_excludes
end Paper1Tail.Reserve
end
