import Pilot.Paper1Tail.QuartetMerge
import Pilot.Paper1Tail.QuartetGroup

/-! Gluing two partitions along a set invariant under their key maps.
The proof uses the same input, without conditioning on the boundary. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation Paper1Tail.Request Paper1Tail.Pairing
open Paper1Tail.QuartetSpin Paper1Tail.QuartetSwitch Paper1Tail.Square
open scoped Classical
noncomputable section
namespace Paper1Tail.Merge
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000
variable {d K m : ℕ} {i j : Fin d} {A L : ℝ} {P : Grid d → ℝ} {H : Type} {h : H → Grid d} {t : H → ℝ}

theorem local_class {X : Type} (B : X → Prop) (f g : X → X × ℝ)
    (hf : ∀ y, B (f y).1 ↔ B y) (hg : ∀ y, B (g y).1 ↔ B y)
    (he : ∀ y, B y → f y = g y) {x : X} (hx : B x) (S : Finset X)
    (hs : ∀ y, y ∈ S ↔ (g x).1 = (g y).1) (hz : ∑ y ∈ S, (g y).2 = 0) :
    (∀ y, y ∈ S ↔ (f x).1 = (f y).1) ∧ ∑ y ∈ S, (f y).2 = 0 := by
  have hb : ∀ y ∈ S, B y := by
    intro y hy
    rw [← hg y,← (hs y).mp hy,hg x]
    exact hx
  constructor
  · intro y
    constructor
    · intro hy
      rw [he x hx,he y (hb y hy)]
      exact (hs y).mp hy
    · intro hy
      have ha := (hf y).mp (hy ▸ (hf x).mpr hx)
      rw [he x hx,he y ha] at hy
      exact (hs y).mpr hy
  · exact (sum_congr rfl fun y hy => congrArg Prod.snd (he y (hb y hy))).trans hz

variable (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L) (hp : ∀ u, P u ≠ 0 → L ≤ ‖u‖)
  (hm : ∀ k, h k ∈ box d m) (h₀ : ∀ k, h k ≠ 0)
  (h₁ : ∀ k, h k ≠ unitVec i) (h₂ : ∀ k, h k ≠ -unitVec i)
include hd hij hl hp hm h₀ h₁ h₂

theorem output_balance [Fintype H] [Nonempty H] [MeasurableSpace H] (K : ℕ) (A : ℝ) (t : H → ℝ) :
    ∀ᵐ ω ∂jointLaw (indexLaw H) d, ∀ x, ∃ S : Finset (Grid d),
      (∀ y, y ∈ S ↔ (output i j K A L P m h t ω x).1 = (output i j K A L P m h t ω y).1) ∧
      S.card ≤ 4 ∧ ∑ y ∈ S, (output i j K A L P m h t ω y).2 = 0 := by
  have hv := switch_preserving (indexLaw H) d
  filter_upwards [hv.quasiMeasurePreserving.ae (free_balance hm h₀ h₁ h₂ hd (tiles i j) t)] with ω hw
  intro x
  by_cases hx : free (tiles i j) ω.1.1.1 x
  · obtain ⟨S,hs,hc,hz⟩ := hw x hx
    have hh := local_class (free (tiles i j) ω.1.1.1) (output i j K A L P m h t ω)
      (fun y => (key (tiles i j) i m h t (switchView ω) y, sign (tiles i j) i m h t (switchView ω) y))
      (output_free hd hij hl hp K A m h t ω) (fun _ => key_free_iff (ω:=switchView ω))
      (fun y hy => by rw [output,if_pos hy]) hx S hs hz
    exact ⟨S,hh.1,by omega,hh.2⟩
  · obtain ⟨S,hs,hc,hz⟩ := reserved_balance (ω:=ω.1) hd hij hl hp K A hx
    have hh := local_class (fun y => ¬ free (tiles i j) ω.1.1.1 y) (output i j K A L P m h t ω)
      (allocation i j K A L P ω.1) (fun y => not_congr (output_free hd hij hl hp K A m h t ω y))
      (fun y => not_congr (allocation_covered hd hij hl hp K A ω.1 y))
      (fun y hy => by rw [output,if_neg hy]) hx S hs hz
    exact ⟨S,hh.1,hc,hh.2⟩

#print axioms local_class
#print axioms output_balance
end Paper1Tail.Merge
end
