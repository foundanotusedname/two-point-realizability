import Pilot.Paper2Full.PeriodMotif

/-!
# Exact agreement inside an observation box

A periodic array made from independent restrictions agrees with the sampled
configuration on every interior window. No simplicity or general position of
the original configurations beyond their representation by sets is required.
-/

open Set
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1500000

variable {d : Type} [Fintype d] [DecidableEq d] {K : ℕ}

/-- The array seen in a single half-open box is its original finite set,
translated by the lower corner. -/
theorem array_box (Y : (d → Fin K) → Finset (d → ℝ)) {a : ℝ} (ha : 0 < a)
    (hK : 0 < K) (hy : ∀ c, ∀ y ∈ Y c, y ∈ tile a 0)
    (c : d → Fin K) (z : d → ℤ) {x : d → ℝ} (hx : x ∈ tile a (boxIndex c z)) :
    x ∈ Set.range (point (arrayMatrix Y a) 0) ↔
      (fun i => x i - a * (boxIndex c z i : ℝ)) ∈ Y c := by
  constructor
  · rintro ⟨⟨⟨b,y⟩,w⟩,rfl⟩
    have h₁ := (mem_tile_iff ha _ _).mp (array_tile Y a hy ⟨b,y⟩ w)
    have h₂ := (mem_tile_iff ha _ _).mp hx
    have he : (b,w) = (c,z) := (box_bijective (d := d) hK).1 (h₁.trans h₂.symm)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hv : (fun i => point (arrayMatrix Y a) 0 (⟨b,y⟩, w) i -
        a * (boxIndex b w i : ℝ)) = y.val := by
      funext i
      rw [array_point, Pi.zero_apply]
      change a * (boxIndex b w i : ℝ) + y.val i + a * K * 0 - a * (boxIndex b w i : ℝ) = _
      ring
    rw [hv]
    exact y.property
  · intro h
    refine ⟨(⟨c, ⟨_, h⟩⟩, z), ?_⟩
    funext i
    rw [array_point, Pi.zero_apply]
    change a * (boxIndex c z i : ℝ) + (x i - a * (boxIndex c z i : ℝ)) + a * K * 0 = x i
    ring

/-- For every observation displacement in the sup ball, membership in the
repeated array equals membership in the uncut sample in local coordinates. -/
theorem sample_window (X : (d → Fin K) → Set (d → ℝ))
    (hx : ∀ c, ∀ C : Set (d → ℝ), IsCompact C → (X c ∩ C).Finite)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hK : 0 < K)
    (c : d → Fin K) (z : d → ℤ) {u y : d → ℝ}
    (hu : u ∈ safe d (2*r/a)) (hy : ∀ i, |y i| ≤ r) :
    (fun i => a * ((boxIndex c z i : ℝ) + u i) + y i) ∈
      Set.range (point (arrayMatrix (fun b => sampleCell a (X b) (hx b)) a) 0) ↔
      (fun i => a * u i + y i) ∈ X c := by
  let Y (b : d → Fin K) := sampleCell a (X b) (hx b)
  have hm (b : d → Fin K) (v : d → ℝ) : v ∈ Y b ↔ v ∈ X b ∧ v ∈ tile a 0 := by
    change v ∈ (finite_tile_sample a (X b) (hx b)).toFinset ↔ _
    rw [Set.Finite.mem_toFinset]
    rfl
  have hs (t : d → ℤ) : (fun i => a * ((t i : ℝ) + u i) + y i) ∈ tile a t := by
    apply interior_tile ha hr t hu
    intro i
    simpa using hy i
  have h0 : (fun i => a * u i + y i) ∈ tile a 0 := by simpa using hs 0
  have he : (fun i => a * ((boxIndex c z i : ℝ) + u i) + y i - a * (boxIndex c z i : ℝ)) =
      fun i => a * u i + y i := by funext i; ring
  rw [array_box Y ha hK (fun b v h => ((hm b v).mp h).2) c z (hs _), he, hm, and_iff_left h0]

#print axioms array_box
#print axioms sample_window

end Paper2.Period
