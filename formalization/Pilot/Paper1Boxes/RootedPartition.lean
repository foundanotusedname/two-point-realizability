import Pilot.Paper1Boxes.DensePartition
import Pilot.Paper1Boxes.ShapeRoot

/-! Use a single equivariant, finitary choice of the exterior shapes in the
correction formula. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1.Boxes.CoreLabels Paper1.Boxes.ShellGroups Paper1.Boxes.ShapeRoot
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Dense
set_option maxHeartbeats 1800000
variable {d n q : ℕ}

abbrev ExtTag (d n q : ℕ) := Option (Shape d n q × Fin q)

def extTag (q : ℕ) (B : Field d → Tag d n) (G : Field d → Groups d) (w : Field d) :
    ExtTag d n q := if B w = none then tag n q (G w 0) else none

theorem ext_read (q : ℕ) {B : Field d → Tag d n} {G : Field d → Groups d}
    (hb : Readable (source d) B) (hg : Readable (source d) (fun w => G w 0)) :
    Readable (source d) (extTag q B G) := by
  exact hb.bind (fun b w => if b = none then tag n q (G w 0) else none)
    (fun b => hg.map (fun A => if b = none then tag n q A else none))

theorem ext_shift (q : ℕ) {B : Field d → Tag d n} {G : Field d → Groups d}
    (hs : ∀ z x w, G (shift z w) x = G w (z+x)) (w : Field d) (x : Grid d)
    (f : Shape d n q) (i : Fin q) : extTag q B G (shift x w) = some (f,i) ↔
      B (shift x w) = none ∧ tag n q (G w x) = some (f,i) := by
  by_cases he : B (shift x w) = none <;> simp [extTag,hs,he]

theorem rooted_exterior {B : Field d → Tag d n} {G : Field d → Groups d}
    (hn : 0 < n) (hs : ∀ z x w, G (shift z w) x = G w (z+x))
    (hg : ∀ᵐ w ∂source d, exteriorLabels q n (fun x => B (shift x w)) (absGroup (G w))) :
    Reroot (extTag q B G) (shapeSites id) shift (source d) ∧
      ∀ᵐ w ∂source d, extTag q B G w ≠ none ↔ B w = none := by
  have hzero (w : Field d) : shift 0 w = w := by funext x; simp [shift]
  constructor
  · intro f i l
    filter_upwards [hg] with w hw
    let y := coord (f l) - coord (f i)
    change extTag q B G w = some (f,i) ↔ extTag q B G (shift y w) = some (f,l)
    have he := ext_shift (B:=B) q hs w 0 f i
    rw [hzero] at he
    rw [he,ext_shift q hs w y f l]
    constructor
    · rintro ⟨hx,hi⟩
      have hx' : B (shift 0 w) = none := by rw [hzero,hx]
      exact exterior_move (x:=0) (y:=y) hn hw hx' f i l hi (zero_add _).symm
    · rintro ⟨hy,hl⟩
      have hh := exterior_move (x:=y) (y:=0) hn hw hy f l i hl (by unfold y; abel)
      exact ⟨(congrArg B (hzero w)).symm.trans hh.1,hh.2⟩
  · filter_upwards [hg] with w hw
    by_cases he : B w = none
    · have hx : B (shift 0 w) = none := by rw [hzero,he]
      obtain ⟨hc,hz⟩ := exterior_valid (x:=0) hn hw hx
      simp [extTag,he,tag_some hc hz]
    · simp [extTag,he]

theorem corrected_partition {p k : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q)
    (hb : 2*OldGroups.diameter q+2*q ≤ n) (hk : 2 ≤ k) (hs : k+2 ≤ n^d)
    (hp : p ≤ q) (he : (k:ℝ)/(n:ℝ)^d = (p:ℝ)/q) (y : Axis d n → ℝ) :
    let φ := (k:ℝ)/(n:ℝ)^d
    y ∈ intrinsicInterior ℝ (boxMap d n φ (representative d n) '' {a | Legal k φ a}) →
    ∃ (B : Field d → Tag d n) (E : Field d → ExtTag d n q) (a : Finset (Site d n) → ℝ),
      Readable (source d) B ∧ Readable (source d) E ∧
      Reroot B (coreSites d n) shift (source d) ∧ Reroot E (shapeSites id) shift (source d) ∧
      (∀ᵐ w ∂source d, E w ≠ none ↔ B w = none) ∧
      Legal k φ a ∧ coreAt (source d) B φ a + exteriorAt (source d) E p id = y := by
  intro φ hy
  obtain ⟨δ,hδ,ht⟩ := rooted_correction (μ:=source d) (W:=Shape d n q)
    (by omega) (by omega) hk hs hp hq he y hy
  obtain ⟨B,G,hr,hg,hshift,hrB,hm,ha⟩ := dense_partition hd (by omega : 0 < q)
    (by omega : 0 < n) hb hδ
  obtain ⟨hrE,hpart⟩ := rooted_exterior (by omega : 0 < n) hshift ha
  have hread := ext_read q hr (hg 0)
  have hm' : (source d).real {w | extTag q B G w ≠ none} < δ := by
    have hset : {w | extTag q B G w ≠ none} =ᵐ[source d] {w | B w = none} := by
      filter_upwards [hpart] with w hw
      exact propext hw
    rw [measureReal_congr hset]
    exact hm
  obtain ⟨a,hlegal,hcov⟩ := ht shift B (extTag q B G) id stationary
    (fun w i => hr.1 (some (w,i))) (fun w i => hread.1 (some (w,i))) hrB hrE hpart hm'
  exact ⟨B,extTag q B G,a,hr,hread,hrB,hrE,hpart,hlegal,hcov⟩

#print axioms ExtTag
#print axioms extTag
#print axioms ext_read
#print axioms ext_shift
#print axioms rooted_exterior
#print axioms corrected_partition
end Paper1.Boxes.Dense
end
