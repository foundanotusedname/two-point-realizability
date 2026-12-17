import Pilot.Paper1Tail.QuartetSwitchRead
import Pilot.Paper1Tail.QuartetSpin

/-! On the free set the key classes are balanced pairs, and the signed
pair contribution away from the diagonal is exactly a negative indicator. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
open scoped Classical
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d m : ℕ} {H : Type} {i : Fin d} {D : Finset (Grid d)} {h : H → Grid d} {t : H → ℝ}
  {x y : Grid d} {ω : SwitchField d H}
set_option maxHeartbeats 1800000

theorem rewired_free (he : ω ∈ rewired D i m h t x y) : free D ω.1 x ∧ free D ω.1 y := by
  obtain ⟨_,ha⟩ := same_domain.mp ⟨y,he⟩
  obtain ⟨_,hb⟩ := same_domain.mp ⟨x,rewired_symm he⟩
  exact ⟨edge_free D ha,edge_free D hb⟩

theorem key_free_iff : free D ω.1 (key D i m h t ω x) ↔ free D ω.1 x := by
  refine ⟨?_,key_free⟩
  intro ha
  rcases key_spec D i m h t ω x with he|he
  · rwa [he] at ha
  · exact (rewired_free he.1).1

variable (hm : ∀ j, h j ∈ box d m) (h₀ : ∀ j, h j ≠ 0)
  (h₁ : ∀ j, h j ≠ unitVec i) (h₂ : ∀ j, h j ≠ -unitVec i)
include hm h₀ h₁ h₂

theorem balanced_edge (he : ω ∈ rewired D i m h t x y) :
    (∀ z, z ∈ ({x,y} : Finset (Grid d)) ↔ key D i m h t ω x = key D i m h t ω z) ∧
    ({x,y} : Finset (Grid d)).card = 2 ∧ ∑ z ∈ ({x,y} : Finset (Grid d)), sign D i m h t ω z = 0 := by
  have hn : x ≠ y := by rintro rfl; exact rewired_irrefl h₀ he
  refine ⟨fun z => ?_,by simp [hn],?_⟩
  · rw [key_eq_iff hm h₀ h₁ h₂,mem_insert,mem_singleton]
    exact ⟨by rintro (rfl|rfl); exact Or.inl rfl; exact Or.inr he,
      fun ha => ha.elim (fun hx => Or.inl hx.symm) (fun hz => Or.inr (rewired_unique hm h₀ h₁ h₂ hz he))⟩
  · rw [sum_insert (by simpa using hn : x ∉ ({y} : Finset (Grid d))),sum_singleton,
      (key_sign_edge hm h₀ h₁ h₂ he).2,neg_add_cancel]

theorem signed_edge (D : Finset (Grid d)) (t : H → ℝ) (hn : x ≠ y) (ω : SwitchField d H) :
    QuartetSpin.signedPair (key D i m h t) (sign D i m h t) x y ω =
    - (rewired D i m h t x y).indicator (fun _ => (1 : ℝ)) ω := by
  unfold QuartetSpin.signedPair
  by_cases he : ω ∈ rewired D i m h t x y
  · rw [if_pos (key_sign_edge hm h₀ h₁ h₂ he).1,Set.indicator_of_mem he,(key_sign_edge hm h₀ h₁ h₂ he).2]
    rcases sign_values D i m h t ω y with ha|ha <;> norm_num [ha]
  · have hk : key D i m h t ω x ≠ key D i m h t ω y := by
      rw [ne_eq,key_eq_iff hm h₀ h₁ h₂]
      exact not_or.mpr ⟨hn,he⟩
    rw [if_neg hk,Set.indicator_of_not_mem he,neg_zero]

theorem free_balance [Fintype H] [Nonempty H] [MeasurableSpace H] (hd : 0 < d)
    (D : Finset (Grid d)) (t : H → ℝ) :
    ∀ᵐ ω ∂switchLaw d H, ∀ x, free D ω.1 x → ∃ S : Finset (Grid d),
      (∀ y, y ∈ S ↔ key D i m h t ω x = key D i m h t ω y) ∧ S.card = 2 ∧
      ∑ y ∈ S, sign D i m h t ω y = 0 := by
  filter_upwards [rewired_perfect hd D t hm h₀ h₁ h₂] with ω hω
  intro x hx
  obtain ⟨y,he,_⟩ := (hω x).mp hx
  exact ⟨_,balanced_edge hm h₀ h₁ h₂ he⟩

#print axioms rewired_free
#print axioms key_free_iff
#print axioms balanced_edge
#print axioms signed_edge
#print axioms free_balance
end Paper1Tail.QuartetSwitch
end
