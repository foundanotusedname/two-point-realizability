import Pilot.Paper1Tail.QuartetSwitchVertices
import Pilot.Paper1Tail.QuartetSwitchLaw

/-! Four disjoint translates at each displacement. The event that a given
vertex is involved in a switch has exactly four times the trigger mass. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d m : ℕ} {H : Type} {i : Fin d} {D : Finset (Grid d)} {h : H → Grid d} {t : H → ℝ}
set_option maxHeartbeats 1800000

def touch (D : Finset (Grid d)) (i : Fin d) (m : ℕ) (h : H → Grid d) (t : H → ℝ)
    (x : Grid d) (j : H) (b : Corner) :=
  trigger D i (4*(m+1)) h (x - vertex i (h j) b) j (t j)

def changed (D : Finset (Grid d)) (i : Fin d) (m : ℕ) (h : H → Grid d) (t : H → ℝ)
    (x : Grid d) (j : H) := ⋃ b, touch D i m h t x j b

def involved (D : Finset (Grid d)) (i : Fin d) (m : ℕ) (h : H → Grid d) (t : H → ℝ)
    (x : Grid d) := ⋃ j, changed D i m h t x j

theorem same_start (hm : ∀ j, h j ∈ box d m)
    {x : Grid d} {j k : H} {b c : Corner} {ω : SwitchField d H}
    (ha : ω ∈ touch D i m h t x j b) (hb : ω ∈ touch D i m h t x k c) :
    j = k ∧ x - vertex i (h j) b = x - vertex i (h k) c := by
  have he := vertex_disjoint (i:=i) (b:=c) (b':=b) (hm k) (hm j) hb.2.1 ha.2.1
    (by rw [sub_add_cancel,sub_add_cancel])
  have hj : ω.2.2.1 (x - vertex i (h j) b) = j := ha.2.2.1
  rw [he] at hj
  exact ⟨hj.symm.trans hb.2.2.1,he⟩

theorem changed_disjoint (hm : ∀ j, h j ∈ box d m) (x : Grid d) :
    Pairwise (fun j k => Disjoint (changed D i m h t x j) (changed D i m h t x k)) := by
  intro j k hne
  apply Set.disjoint_left.mpr
  intro ω ha hb
  obtain ⟨b,ha⟩ := Set.mem_iUnion.mp ha
  obtain ⟨c,hb⟩ := Set.mem_iUnion.mp hb
  exact hne (same_start hm ha hb).1

variable [Fintype H] [Nonempty H] [MeasurableSpace H] [MeasurableSingletonClass H]

omit [Fintype H] [Nonempty H] in
theorem changed_meas (x : Grid d) (j : H) : MeasurableSet (changed D i m h t x j) :=
  MeasurableSet.iUnion fun _ => trigger_meas _ _ _ _ _ _ _

theorem union_mass {Ω J : Type} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : J → Set Ω)
    (hd : Pairwise fun j k => Disjoint (E j) (E k)) (he : ∀ j, MeasurableSet (E j)) :
    μ.real (⋃ j, E j) = ∑ j, μ.real (E j) := by
  simpa using
    (measureReal_biUnion_finset (μ:=μ) (s:=univ) (f:=E)
      (fun _ _ _ _ hij => hd hij) (fun j _ => he j))

theorem changed_mass (hm : ∀ j, h j ∈ box d m) (x : Grid d) (j : H)
    (h₀ : h j ≠ 0) (h₁ : h j ≠ unitVec i) (h₂ : h j ≠ -unitVec i) (ht : t j ∈ Set.Icc (0:ℝ) 1) :
    (switchLaw d H).real (changed D i m h t x j) = 4 * (weight D i (4*(m+1)) h j * t j) := by
  let E := touch D i m h t x j
  have hd : Pairwise (fun b c => Disjoint (E b) (E c)) := by
    intro b c hne
    apply Set.disjoint_left.mpr
    intro ω ha hb
    exact hne (vertex_injective h₀ h₁ h₂ (sub_right_injective (same_start hm ha hb).2))
  have hw (b) : (switchLaw d H).real (E b) = weight D i (4*(m+1)) h j * t j :=
    trigger_mass D i _ h _ j ht
  rw [changed,union_mass (switchLaw d H) E hd (fun _ => trigger_meas _ _ _ _ _ _ _)]
  simp_rw [hw]
  norm_num [Corner,Finset.sum_const,Fintype.card_prod]

theorem involved_mass (hm : ∀ j, h j ∈ box d m) (x : Grid d)
    (h₀ : ∀ j, h j ≠ 0) (h₁ : ∀ j, h j ≠ unitVec i) (h₂ : ∀ j, h j ≠ -unitVec i)
    (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1) :
    (switchLaw d H).real (involved D i m h t x) = 4 * ∑ j, weight D i (4*(m+1)) h j * t j := by
  rw [involved,union_mass _ _ (changed_disjoint hm x) (changed_meas x),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => changed_mass hm x j (h₀ j) (h₁ j) (h₂ j) (ht j)

#print axioms touch
#print axioms changed
#print axioms involved
#print axioms same_start
#print axioms changed_disjoint
#print axioms changed_meas
#print axioms union_mass
#print axioms changed_mass
#print axioms involved_mass
end Paper1Tail.QuartetSwitch
end
