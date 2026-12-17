import Pilot.Paper1Tail.QuartetSwitchClasses
import Pilot.Paper1Tail.QuartetSwitchLocal

/-! A translation-invariant orientation of each edge chooses its representative.
Unmatched sites keep their own address, also on exceptional configurations. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
open scoped Classical
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d m : ℕ} {H : Type} {i : Fin d} {D : Finset (Grid d)} {h : H → Grid d} {t : H → ℝ}
  {x y z : Grid d} {ω : SwitchField d H}
set_option maxHeartbeats 1700000

def code (x : Grid d) := (Countable.exists_injective_nat (Grid d)).choose x

def pointsTo (x y : Grid d) := code (x-y) < code (y-x)

theorem pointsTo_reverse (hne : x ≠ y) : pointsTo x y ↔ ¬pointsTo y x := by
  have hn : code (x-y) ≠ code (y-x) := by
    intro e
    have he := (Countable.exists_injective_nat (Grid d)).choose_spec e
    apply hne
    ext k
    have hk := congrFun he k
    simp only [Pi.sub_apply] at hk
    omega
  unfold pointsTo
  omega

def outgoing (D : Finset (Grid d)) (i : Fin d) (m : ℕ) (h : H → Grid d) (t : H → ℝ)
    (ω : SwitchField d H) (x y : Grid d) := ω ∈ rewired D i m h t x y ∧ pointsTo x y

def key (D : Finset (Grid d)) (i : Fin d) (m : ℕ) (h : H → Grid d) (t : H → ℝ)
    (ω : SwitchField d H) (x : Grid d) :=
  if ha : ∃ y, outgoing D i m h t ω x y then ha.choose else x

def sign (D : Finset (Grid d)) (i : Fin d) (m : ℕ) (h : H → Grid d) (t : H → ℝ)
    (ω : SwitchField d H) (x : Grid d) : ℝ := if key D i m h t ω x = x then 1 else -1

theorem sign_values (D : Finset (Grid d)) (i : Fin d) (m : ℕ) (h : H → Grid d) (t : H → ℝ)
    (ω : SwitchField d H) (x : Grid d) :
    sign D i m h t ω x = 1 ∨ sign D i m h t ω x = -1 := by
  unfold sign
  split <;> simp

theorem key_spec (D : Finset (Grid d)) (i : Fin d) (m : ℕ) (h : H → Grid d) (t : H → ℝ)
    (ω : SwitchField d H) (x : Grid d) :
    key D i m h t ω x = x ∨ outgoing D i m h t ω x (key D i m h t ω x) := by
  unfold key
  split
  · rename_i ha
    exact Or.inr ha.choose_spec
  · exact Or.inl rfl

theorem key_free (hf : free D ω.1 x) : free D ω.1 (key D i m h t ω x) := by
  rcases key_spec D i m h t ω x with ha|ha
  · rwa [ha]
  · obtain ⟨_,hb⟩ := same_domain.mp ⟨x,rewired_symm ha.1⟩
    exact edge_free D hb

variable (hm : ∀ j, h j ∈ box d m) (h₀ : ∀ j, h j ≠ 0)
  (h₁ : ∀ j, h j ≠ unitVec i) (h₂ : ∀ j, h j ≠ -unitVec i)
include hm h₀ h₁ h₂

theorem key_iff : key D i m h t ω x = y ↔
    outgoing D i m h t ω x y ∨ (x = y ∧ ¬∃ z, outgoing D i m h t ω x z) := by
  unfold key
  split
  · rename_i ha
    exact ⟨fun e => Or.inl (e ▸ ha.choose_spec),fun hb => hb.elim
      (fun hb => rewired_unique hm h₀ h₁ h₂ ha.choose_spec.1 hb.1) (fun hb => (hb.2 ha).elim)⟩
  · rename_i ha
    exact ⟨fun e => Or.inr ⟨e,ha⟩,fun hb => hb.elim (fun h' => (ha ⟨_,h'⟩).elim) And.left⟩

theorem key_on_edge (he : ω ∈ rewired D i m h t x y) :
    key D i m h t ω x = if pointsTo x y then y else x := by
  rw [key_iff hm h₀ h₁ h₂]
  split
  · rename_i hp
    exact Or.inl ⟨he,hp⟩
  · rename_i hp
    refine Or.inr ⟨rfl,?_⟩
    rintro ⟨z,hz,hp'⟩
    exact hp ((rewired_unique hm h₀ h₁ h₂ hz he) ▸ hp')

theorem key_sign_edge (he : ω ∈ rewired D i m h t x y) :
    key D i m h t ω x = key D i m h t ω y ∧ sign D i m h t ω x = -sign D i m h t ω y := by
  have hn : x ≠ y := by rintro rfl; exact rewired_irrefl h₀ he
  unfold sign
  rw [key_on_edge hm h₀ h₁ h₂ he,key_on_edge hm h₀ h₁ h₂ (rewired_symm he),pointsTo_reverse hn]
  by_cases hp : pointsTo y x <;> simp [hp,hn,hn.symm]

theorem key_eq_iff : key D i m h t ω x = key D i m h t ω y ↔ x = y ∨ ω ∈ rewired D i m h t x y := by
  constructor
  · intro e
    rcases key_spec D i m h t ω x with hx|hx <;> rcases key_spec D i m h t ω y with hy|hy
    · exact Or.inl (hx.symm.trans (e.trans hy))
    · rw [← e,hx] at hy
      exact Or.inr (rewired_symm hy.1)
    · rw [e,hy] at hx
      exact Or.inr hx.1
    · rw [e] at hx
      exact Or.inl (rewired_unique hm h₀ h₁ h₂ (rewired_symm hx.1) (rewired_symm hy.1))
  · rintro (rfl|he)
    · rfl
    · exact (key_sign_edge hm h₀ h₁ h₂ he).1

#print axioms code
#print axioms pointsTo
#print axioms pointsTo_reverse
#print axioms outgoing
#print axioms key
#print axioms sign
#print axioms sign_values
#print axioms key_spec
#print axioms key_free
#print axioms key_iff
#print axioms key_on_edge
#print axioms key_sign_edge
#print axioms key_eq_iff
end Paper1Tail.QuartetSwitch
end
