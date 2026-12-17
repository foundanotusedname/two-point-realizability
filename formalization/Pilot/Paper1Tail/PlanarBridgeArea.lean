import Pilot.Paper1Tail.PlanarBridgeSigned
import Pilot.Paper1Tail.PlanarFourArea

/-! Four differently colored exits at the source level and its successor.
The indexing puts the other three colors in increasing order. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
open scoped ENNReal Function
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {Q P I : Type}
  (p : Q → ℕ → P) (i : Q → ℕ → I) (s : Q → ℕ → Finset I) (w : Q → ℕ → I → ℝ)
  (a : Q → ℕ → ℝ)
set_option maxHeartbeats 1800000

def levels (j : ℕ) (c b : Fin 4) := if b = c then j else j+1

def rowWeight (j : ℕ) (c : Fin 4) (q : Fin 4 → Q) (z : Pool P × Positions Q) :=
  atoms4 p i s w a (levels j c) q z.1

def select (c : Fin 4) : Quad ≃ᵐ Plane × Triangle :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => Plane) c

theorem select_eq (c : Fin 4) (y : Quad) : select c y = (y c,fun k => y (c.succAbove k)) := rfl

theorem select_law (c : Fin 4) : MeasurePreserving (select c) :=
  volume_preserving_piFinSuccAbove (fun _ : Fin 4 => Plane) c

def entry (g : Plane × Triangle → ℝ) (j : ℕ) (c : Fin 4) (q : Fin 4 → Q) (z : Pool P × Positions Q) :=
  (rowWeight p i s w a j c q z).toReal * g (select c (positions4 q z.2))

variable [MeasurableSpace I] [MeasurableSingletonClass I] [DecidableEq I] [Countable Q]
    (A : Q → Set Plane) (h : ∀ q, 0 < volume.real (A q))
    (ha : ∀ q k, 0 < a q k) (hi : ∀ q k, i q k ∈ s q k)
    (hw : ∀ q k, ∀ l ∈ s q k, 0 ≤ w q k l) (hx : ∀ q k, w q k (i q k) = a q k)
    (ht : ∀ q k, ∑ l ∈ s q k, w q k l = a q (k+1)) (hzero : ∀ q, a q 0 = volume.real (A q))
    (hm : ∀ q, MeasurableSet (A q)) (hd : Pairwise (Disjoint on A)) (hc : ⋃ q, A q = Set.univ)
    (hb : ∀ q j, 2*a q j ≤ a q (j+1))
include h ha hi hw hx ht hzero hm hd hc hb

theorem area_signed (j : ℕ) (c : Fin 4) {g : Plane × Triangle → ℝ}
    (hg : Measurable g) (hg' : Integrable g) :
    let μ := (poolLaw P).prod (locations A h)
    (∀ᵐ z ∂μ, Summable (fun q => entry p i s w a g j c q z)) ∧
    Integrable (fun z => ∑' q, entry p i s w a g j c q z) μ ∧
    (∫ z, ∑' q, entry p i s w a g j c q z ∂μ) = ∫ x, g x := by
  intro μ
  have hp := select_law c
  have he (f : Quad → ℝ≥0∞) (hf : Measurable f) :
      Measurable (sum4 p i s w a (levels j c) f) ∧
      (∫⁻ z, sum4 p i s w a (levels j c) f z ∂μ) = ∫⁻ y, f y :=
    ⟨sum4_meas p i s w a _ hf,areaweight4 p i s w a A h ha hi hw hx ht hzero hm hd hc _
      (fun _ q => hb q _) hf⟩
  have hx' : Integrable (g ∘ select c) := (hp.integrable_comp hg.aestronglyMeasurable).mpr hg'
  have hu := signed_transfer (w:=rowWeight p i s w a j c) (x:=fun q z => positions4 q z.2)
    (μ:=μ) (ν:=volume) he (hg.comp hp.measurable) hx'
  exact ⟨hu.1,hu.2.1,hu.2.2.trans (hp.integral_comp' g)⟩

#print axioms levels
#print axioms rowWeight
#print axioms select
#print axioms select_eq
#print axioms select_law
#print axioms entry
#print axioms area_signed
end Paper1Tail.Planar.Bridge
end
