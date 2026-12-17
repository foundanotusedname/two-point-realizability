import Mathlib

/-!
# Geometry of independent sampling boxes

A closed observation window with sup radius `r` can meet only two consecutive
half-open cells on each axis. The normalized volume of the bad centers in a
cell is bounded by `4 * dimension * r / a` when its side `a` exceeds `4*r`.
-/

open Set MeasureTheory
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1200000

variable {d : Type} [Fintype d]

/-- Half-open cube with lower corner `a z`. -/
def tile (a : ℝ) (z : d → ℤ) : Set (d → ℝ) :=
  {y | ∀ i, a * (z i : ℝ) ≤ y i ∧ y i < a * ((z i : ℝ) + 1)}

omit [Fintype d] in
/-- Every point belongs to a unique cell, including points on a face. -/
theorem mem_tile_iff {a : ℝ} (ha : 0 < a) (z : d → ℤ) (y : d → ℝ) :
    y ∈ tile a z ↔ z = fun i => ⌊y i / a⌋ := by
  constructor
  · intro h
    funext i
    symm
    exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ ha).mpr (by rw [mul_comm]; exact (h i).1),
      (div_lt_iff₀ ha).mpr (by rw [mul_comm]; exact (h i).2)⟩
  · rintro rfl i
    exact ⟨by rw [mul_comm]; exact (le_div_iff₀ ha).mp (Int.floor_le _),
      by rw [mul_comm]; exact (div_lt_iff₀ ha).mp (Int.lt_floor_add_one _)⟩

/-- A quantitative finite cover by distinct lattice boxes works even if
several of them represent the same residue modulo the period. -/
theorem window_tiles {a r : ℝ} (ha : 0 < a) (hr : 2 * r < a) (x : d → ℝ) :
    ∃ s : Finset (d → ℤ), s.card ≤ 2 ^ Fintype.card d ∧ ∀ z y, y ∈ tile a z →
      (∀ i, |y i - x i| ≤ r) → z ∈ s := by
  classical
  let l (i : d) : ℤ := ⌊(x i - r) / a⌋
  let label (b : d → Bool) (i : d) := l i + if b i then (1 : ℤ) else 0
  refine ⟨Finset.univ.image label, Finset.card_image_le.trans ?_, ?_⟩
  · simp [Fintype.card_fun]
  intro z y hy hw
  have hz (i : d) : l i ≤ z i ∧ z i ≤ l i + 1 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hw i)
    have hbase : a * (l i : ℝ) ≤ x i - r := by
      rw [mul_comm]
      exact (le_div_iff₀ ha).mp (Int.floor_le _)
    have htop : x i - r < a * ((l i : ℝ) + 1) := by
      rw [mul_comm]
      exact (div_lt_iff₀ ha).mp (Int.lt_floor_add_one _)
    have hlow : (l i : ℝ) < (z i : ℝ) + 1 := by
      apply lt_of_mul_lt_mul_left _ ha.le
      linarith [(hy i).2]
    have hhigh : (z i : ℝ) < (l i : ℝ) + 2 := by
      apply lt_of_mul_lt_mul_left _ ha.le
      linarith [(hy i).1]
    have h₃ : l i < z i + 1 := by exact_mod_cast hlow
    have h₄ : z i < l i + 2 := by exact_mod_cast hhigh
    omega
  apply Finset.mem_image.mpr
  refine ⟨fun i => decide (z i ≠ l i), Finset.mem_univ _, ?_⟩
  funext i
  have hi := hz i
  by_cases h : z i = l i <;> simp [label, h]
  omega

/-- Closed inner cube in normalized cell coordinates. -/
def safe (d : Type) (t : ℝ) : Set (d → ℝ) := Icc (fun _ => t) (fun _ => 1 - t)

omit [Fintype d] in
/-- Interior observations do not use any neighboring cell. -/
theorem interior_tile {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (z : d → ℤ)
    {u y : d → ℝ} (hu : u ∈ safe d (2 * r / a))
    (hy : ∀ i, |y i - a * ((z i : ℝ) + u i)| ≤ r) : y ∈ tile a z := by
  intro i
  have h₁ : 2 * r / a ≤ u i := hu.1 i
  have h₂ : u i ≤ 1 - 2 * r / a := hu.2 i
  have h₃ := (div_le_iff₀ ha).mp h₁
  have h₄ := (div_le_iff₀ ha).mp (show 2 * r / a ≤ 1 - u i by linarith)
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp (hy i)
  constructor <;> linarith

/-- Exact Lebesgue fraction of centers outside the inner cube. -/
theorem strip_volume {t : ℝ} (ht : 0 ≤ t) (hu : 2 * t ≤ 1) :
    volume.real (Icc (0 : d → ℝ) 1 \ safe d t) = 1 - (1 - 2 * t) ^ Fintype.card d := by
  have hs : safe d t ⊆ Icc (0 : d → ℝ) 1 := by
    intro x hx
    exact ⟨fun i => ht.trans (hx.1 i), fun i => (hx.2 i).trans (sub_le_self _ ht)⟩
  have hvol : volume (Icc (0 : d → ℝ) 1) = 1 := by rw [Real.volume_Icc_pi]; simp
  have hm : volume (safe d t) ≤ 1 := (measure_mono hs).trans_eq hvol
  have he : volume (safe d t) = ENNReal.ofReal (1 - 2*t) ^ Fintype.card d := by
    rw [safe, Real.volume_Icc_pi]
    simp [show 1 - t - t = 1 - 2*t by ring]
  rw [measureReal_def, measure_diff hs measurableSet_Icc.nullMeasurableSet
    (ne_of_lt (hm.trans_lt ENNReal.one_lt_top)), hvol, ENNReal.toReal_sub_of_le hm
      ENNReal.one_ne_top, he, ENNReal.toReal_one, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hu)]

/-- Explicit dimension dependence for the error from centers near faces. -/
theorem strip_bound {a r : ℝ} (hr : 0 ≤ r) (ha : 4 * r < a) :
    volume.real (Icc (0 : d → ℝ) 1 \ safe d (2*r/a)) ≤ 4 * Fintype.card d * r / a := by
  have hp : 0 < a := by linarith
  have ht : 0 ≤ 2*r/a := by positivity
  have hq : 2 * (2*r/a) ≤ 1 := by rw [← mul_div_assoc, div_le_iff₀ hp]; linarith
  rw [strip_volume ht hq]
  let q := 2 * (2*r/a)
  have h0 : 0 ≤ q := by unfold q; positivity
  have h1 : 0 ≤ 1 - q := sub_nonneg.mpr hq
  have hh (n : ℕ) : 1 - (1-q)^n ≤ n * q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have hpow : (1-q)^n ≤ 1 := pow_le_one₀ h1 (sub_le_self _ h0)
      nlinarith [mul_le_mul_of_nonneg_right hpow h0]
  exact (hh (Fintype.card d)).trans_eq (by unfold q; ring)

#print axioms tile
#print axioms mem_tile_iff
#print axioms window_tiles
#print axioms safe
#print axioms interior_tile
#print axioms strip_volume
#print axioms strip_bound

end Paper2.Period
