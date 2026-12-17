import Pilot.Paper1Boxes.Transport
import Pilot.Paper1Boxes.Exterior

/-! Local two-site statistics for stationary, rooted box and group labels.
Here the statistic is computed by averaging the known filling laws at the
root. Constructing the iid partition and sampling the laws are separate steps. -/
open MeasureTheory Finset
noncomputable section
namespace Paper1.Boxes
variable {Ω W : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d n q : ℕ}

def coreSites (d n : ℕ) (_ : Unit) (i : Site d n) : Disp d := fun l => (i l : ℤ)

def shapeSites (f : W → Shape d n q) (w : W) (i : Fin q) : Disp d :=
  fun l => (f w i l : ℤ)

def coreAt (μ : Measure Ω) (B : Ω → Option (Unit × Site d n)) (φ : ℝ)
    (a : Finset (Site d n) → ℝ) (j : Axis d n) : ℝ :=
  ∑ x : Site d n, partMass μ B () x *
    ∑ y : Site d n, if diff x y = representative d n j then
      avg a (fun X => occ x X * occ y X) - φ^2 else 0

theorem core_averaged {B : Ω → Option (Unit × Site d n)} {τ : Disp d → Ω → Ω}
    (ht : ∀ z, MeasurePreserving (τ z) μ μ)
    (hm : ∀ w i, MeasurableSet {ω | B ω = some (w,i)}) (hr : Reroot B (coreSites d n) τ μ)
    {k : ℕ} {φ : ℝ} {a : Finset (Site d n) → ℝ} (ha : Legal k φ a) :
    coreAt μ B φ a = shapeMass μ B () • boxMap d n φ (representative d n) a := by
  funext j
  rw [Pi.smul_apply,smul_eq_mul,coordinate_formula _ ha]
  unfold coreAt
  simp only [position_formula ht hm hr,Site,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← mul_sum]
  ring

variable [Fintype W]

def exteriorAt (μ : Measure Ω) (E : Ω → Option (W × Fin q)) (p : ℕ)
    (f : W → Shape d n q) (j : Axis d n) : ℝ :=
  ∑ w, ∑ i, partMass μ E w i *
    ∑ l : Fin q, if diff (f w i) (f w l) = representative d n j then
      avg (uniform p) (fun X => occ i X * occ l X) - ((p:ℝ)/q)^2 else 0

theorem exterior_averaged {E : Ω → Option (W × Fin q)} {τ : Disp d → Ω → Ω}
    (ht : ∀ z, MeasurePreserving (τ z) μ μ)
    (hm : ∀ w i, MeasurableSet {ω | E ω = some (w,i)}) (f : W → Shape d n q)
    (hr : Reroot E (shapeSites f) τ μ) (p : ℕ) :
    exteriorAt μ E p f = exterior p f (shapeMass μ E) := by
  funext j
  unfold exteriorAt exterior shapeCov
  rw [weighted_position ht hm hr,Fintype.card_fin]

variable [IsProbabilityMeasure μ]

theorem rooted_correction {k p : ℕ} (hd : 1 ≤ d) (hn : 4 ≤ n) (hk : 2 ≤ k) (hs : k+2 ≤ n^d)
    (hp : p ≤ q) (hq : 2 ≤ q) (he : (k:ℝ)/(n:ℝ)^d = (p:ℝ)/q) (y : Axis d n → ℝ) :
    let φ := (k:ℝ)/(n:ℝ)^d
    y ∈ intrinsicInterior ℝ (boxMap d n φ (representative d n) '' {a | Legal k φ a}) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (τ : Disp d → Ω → Ω) (B : Ω → Option (Unit × Site d n))
      (E : Ω → Option (W × Fin q)) (f : W → Shape d n q),
      (∀ z, MeasurePreserving (τ z) μ μ) →
      (∀ w i, MeasurableSet {ω | B ω = some (w,i)}) →
      (∀ w i, MeasurableSet {ω | E ω = some (w,i)}) →
      Reroot B (coreSites d n) τ μ → Reroot E (shapeSites f) τ μ →
      (∀ᵐ ω ∂μ, E ω ≠ none ↔ B ω = none) → μ.real {ω | E ω ≠ none} < δ →
      ∃ a, Legal k φ a ∧ coreAt μ B φ a + exteriorAt μ E p f = y := by
  intro φ hy
  obtain ⟨δ,hδ,htarget⟩ := correct_exterior (W := W) hd hn hk hs hp hq he y hy
  refine ⟨δ,hδ,?_⟩
  intro τ B E f ht hB hE hrB hrE hpart hsmall
  haveI : NeZero n := ⟨by omega⟩
  have hmB : MeasurableSet {ω | B ω ≠ none} := by
    have h : {ω | B ω ≠ none} = ⋃ x : Unit × Site d n, {ω | B ω = some x} := by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_iUnion]
      cases B ω <;> simp
    rw [h]
    exact MeasurableSet.iUnion fun x => hB x.1 x.2
  have hb : shapeMass μ B () = μ.real {ω | B ω ≠ none} := by
    simpa using part_total (μ := μ) hB
  have hc : μ.real {ω | E ω ≠ none} = 1 - shapeMass μ B () := by
    have h : {ω | E ω ≠ none} =ᵐ[μ] {ω | B ω ≠ none}ᶜ := by
      filter_upwards [hpart] with ω hw
      change (E ω ≠ none) = (¬ B ω ≠ none)
      exact propext (hw.trans (not_not.symm))
    rw [hb,measureReal_congr h,measureReal_compl hmB]
    simp [Measure.real]
  rw [exterior_averaged ht hE f hrE p]
  have h0 : 0 ≤ μ.real {ω | E ω ≠ none} := measureReal_nonneg
  rcases h0.eq_or_lt with hz | hz
  · have hzero (w : W) : shapeMass μ E w = 0 := by
      have hnn (x : W) : 0 ≤ shapeMass μ E x := sum_nonneg fun i _ => measureReal_nonneg
      have hle := single_le_sum (f := shapeMass μ E) (fun i _ => hnn i) (mem_univ w)
      rw [part_total hE,← hz] at hle
      exact le_antisymm hle (hnn w)
    obtain ⟨a,ha,hay⟩ := intrinsicInterior_subset hy
    refine ⟨a,ha,?_⟩
    rw [core_averaged ht hB hrB ha,show shapeMass μ B () = 1 by linarith,one_smul,hay]
    ext j
    simp [exterior,hzero]
  · obtain ⟨w,hw,hw1,hwE⟩ := normalized_shapes hE hz
    obtain ⟨a,ha,hay⟩ := htarget (shapeMass μ B ()) (by linarith) (by linarith) f w hw hw1
    refine ⟨a,ha,?_⟩
    rw [core_averaged ht hB hrB ha]
    have hh : exterior p f (shapeMass μ E) = (1 - shapeMass μ B ()) • exterior p f w := by
      funext j
      simp only [exterior,hwE,hc,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
    rw [hh]
    exact hay

#print axioms core_averaged
#print axioms exterior_averaged
#print axioms rooted_correction
end Paper1.Boxes
end
