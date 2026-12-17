import Pilot.Paper2Full.PeriodDiscrete

/-!
# Boundary windows of a periodic array

Choose at most two cells in each direction, independently of the sample. A
visible particle in the repeated pattern is a particle of the corresponding
uncut sample, viewed at one of these shifted centers. Repeating entries in
the cover is harmless for upper bounds, even across a period seam.
-/

open Set
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1600000

variable {d : Type} [Fintype d] [DecidableEq d] {K : ℕ}

abbrev Neighbors (d : Type) [Fintype d] := Fin (2 ^ Fintype.card d)

def window (d : Type) (r : ℝ) : Set (d → ℝ) := {y | ∀ i, |y i| ≤ r}

omit [DecidableEq d] [Fintype d] in
theorem compact_window (r : ℝ) : IsCompact (window d r) := by
  have h : window d r = Icc (fun _ => -r) (fun _ => r) := by
    ext y
    simp only [window, mem_setOf_eq, abs_le, forall_and, Set.mem_Icc, Pi.le_def]
  rw [h]
  exact isCompact_Icc

def bits (d : Type) [Fintype d] : Neighbors d ≃ (d → Bool) := by
  classical
  exact Fintype.equivOfCardEq (by simp [Neighbors, Fintype.card_fun])

def phaseOrigin (a : ℝ) (K : ℕ) (u : d → ℝ) (i : d) := -(a * K * u i)

def phaseBox (a r : ℝ) (K : ℕ) (u : d → ℝ) (t : Neighbors d) :=
  address a r (phaseOrigin a K u) (bits d t)

/-- The same look-up table serves for all phases and samples. -/
theorem cover_array {a r : ℝ} (ha : 0 < a) (hr : 2*r < a) (hK : 0 < K) :
    ∃ c : (d → ℤ) → d → Fin K, ∀ (u : d → ℝ)
      (X : (d → Fin K) → Set (d → ℝ))
      (hx : ∀ b, ∀ C : Set (d → ℝ), IsCompact C → (X b ∩ C).Finite),
      ∀ y ∈ window d r, y ∈ Set.range (point
        (arrayMatrix (fun b => sampleCell a (X b) (hx b)) a) u) →
        ∃ t, (fun i => phaseOrigin a K u i - a * (phaseBox a r K u t i : ℝ) + y i) ∈
          X (c (phaseBox a r K u t)) := by
  classical
  choose w hw using (box_bijective (d := d) hK).2
  refine ⟨fun z => (w z).1, ?_⟩
  intro u X hx y hy h
  let x := phaseOrigin a K u
  let b := phaseBox a r K u
  let Y := fun c => sampleCell a (X c) (hx c)
  have hcell (c : d → Fin K) (p : d → ℝ) (hp : p ∈ Y c) : p ∈ X c ∧ p ∈ tile a 0 :=
    (finite_tile_sample a (X c) (hx c)).mem_toFinset.mp hp
  rcases h with ⟨⟨m,z⟩,rfl⟩
  have htile := array_tile Y a (fun c p hp => (hcell c p hp).2) m z
  have hpos (i : d) : point (arrayMatrix Y a) 0 (m,z) i - x i =
      point (arrayMatrix Y a) u (m,z) i := by
    rw [array_point, array_point, Pi.zero_apply]
    dsimp only [x, phaseOrigin]
    ring
  obtain ⟨k,hk⟩ := address_covers ha hr x _ _ htile (fun i => by rw [hpos]; exact hy i)
  let t := (bits d).symm k
  have ht : b t = boxIndex m.1 z := by
    simp only [b, phaseBox, t, Equiv.apply_symm_apply]
    exact hk
  have he : w (b t) = (m.1,z) := (box_bijective (d := d) hK).1 ((hw _).trans ht)
  refine ⟨t, ?_⟩
  have heq : (fun i => x i - a * (b t i : ℝ) + point (arrayMatrix Y a) u (m,z) i) =
      m.2.val := by
    funext i
    rw [ht, array_point]
    dsimp only [x, phaseOrigin]
    ring
  change (fun i => x i - a * (b t i : ℝ) + point (arrayMatrix Y a) u (m,z) i) ∈ X (w (b t)).1
  rw [heq, he]
  exact (hcell _ _ m.2.property).1

omit [DecidableEq d] [Fintype d] in
theorem visible_count {ι : Type} [Fintype ι] (X : Set (d → ℝ)) (r : ℝ)
    (Z : ι → Set (d → ℝ)) (hz : ∀ t, (Z t ∩ window d r).Finite)
    (h : ∀ y ∈ window d r, y ∈ X → ∃ t, y ∈ Z t) :
    ∃ hfin : (X ∩ window d r).Finite,
      hfin.toFinset.card ≤ ∑ t, (hz t).toFinset.card := by
  classical
  let S := Finset.univ.biUnion (fun t => (hz t).toFinset)
  have hs : X ∩ window d r ⊆ ↑S := by
    intro y hy
    obtain ⟨t,ht⟩ := h y hy.2 hy.1
    exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ t,(hz t).mem_toFinset.mpr ⟨ht,hy.2⟩⟩
  have hfin := S.finite_toSet.subset hs
  refine ⟨hfin, le_trans (Finset.card_le_card (t := S) ?_) (Finset.card_biUnion_le)⟩
  intro y hy
  exact hs (hfin.mem_toFinset.mp hy)

#print axioms compact_window
#print axioms bits
#print axioms phaseOrigin
#print axioms phaseBox
#print axioms cover_array
#print axioms visible_count

end Paper2.Period
