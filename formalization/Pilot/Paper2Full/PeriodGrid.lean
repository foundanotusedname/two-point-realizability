import Pilot.Paper2Full.PeriodBoxes

/-!
# Exact decomposition of the phase cube into its constituent boxes

A half-open product partition avoids double-counting faces. Each cube
integral is taken over its closure after removing null boundaries.
-/

open Set MeasureTheory
open scoped Pointwise Function
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1500000

variable {d : Type} [Fintype d] {K : ℕ}

def halfBox (d : Type) (a : ℝ) : Set (d → ℝ) := Set.pi univ (fun _ => Ico 0 a)

def corner (c : d → Fin K) : d → ℝ := fun i => ((c i).val : ℝ)

def gridBox (c : d → Fin K) : Set (d → ℝ) := tile 1 (fun i => (c i).val)

theorem half_closed (a : ℝ) : halfBox d a =ᵐ[volume] Icc (0 : d → ℝ) (fun _ => a) := by
  exact Measure.univ_pi_Ico_ae_eq_Icc

omit [Fintype d] in
theorem grid_partition : (⋃ c : d → Fin K, gridBox c) = halfBox d (K : ℝ) := by
  ext y
  constructor
  · intro h
    obtain ⟨c,hc⟩ := mem_iUnion.mp h
    intro i _
    have hci := hc i
    simp only [one_mul, Int.cast_natCast] at hci
    have hle : ((c i).val : ℝ) + 1 ≤ K := by exact_mod_cast Nat.succ_le_of_lt (c i).isLt
    exact ⟨(Nat.cast_nonneg _).trans hci.1, hci.2.trans_le hle⟩
  · intro h
    have h₁ (i : d) : 0 ≤ ⌊y i⌋ := Int.floor_nonneg.mpr (h i (mem_univ i)).1
    have h₂ (i : d) : ⌊y i⌋ < (K : ℤ) := Int.floor_lt.mpr (by simpa using (h i (mem_univ i)).2)
    let c (i : d) : Fin K := ⟨⌊y i⌋.toNat, by have := h₂ i; have := h₁ i; omega⟩
    refine mem_iUnion.mpr ⟨c, (mem_tile_iff one_pos _ _).mpr ?_⟩
    funext i
    simp only [c, Int.toNat_of_nonneg (h₁ i), div_one]

omit [Fintype d] in
theorem grid_disjoint : Pairwise (Disjoint on (gridBox (K := K) (d := d))) := by
  intro c b h
  apply Set.disjoint_left.mpr
  intro y hy hz
  have he := ((mem_tile_iff one_pos _ y).mp hy).trans ((mem_tile_iff one_pos _ y).mp hz).symm
  apply h
  funext i
  exact Fin.ext (by exact_mod_cast congrFun he i)

omit [Fintype d] in
theorem grid_translation (c : d → Fin K) : gridBox c = (corner c + ·) '' halfBox d 1 := by
  ext y
  constructor
  · intro h
    refine ⟨y - corner c, ?_, by
      change corner c + (y - corner c) = y
      rw [add_comm, sub_add_cancel]⟩
    intro i _
    have hi := h i
    simp only [one_mul, Int.cast_natCast] at hi
    change 0 ≤ y i - ((c i).val : ℝ) ∧ y i - ((c i).val : ℝ) < 1
    constructor <;> linarith
  · rintro ⟨u,hu,rfl⟩ i
    have hi := hu i (mem_univ i)
    simp only [Pi.add_apply, corner, one_mul, Int.cast_natCast]
    exact ⟨le_add_of_nonneg_right hi.1, by linarith [hi.2]⟩

/-- A sum of translated unit-cube integrals computes the full integral over
an array of side `K`. -/
theorem grid_integral [DecidableEq d] {f : (d → ℝ) → ℝ}
    (hf : IntegrableOn f (Icc (0 : d → ℝ) (fun _ => (K : ℝ))) volume) :
    (∫ x in Icc (0 : d → ℝ) (fun _ => (K : ℝ)), f x ∂volume) =
      ∑ c : d → Fin K, ∫ u in Icc (0 : d → ℝ) 1, f (corner c + u) ∂volume := by
  have hg (c : d → Fin K) : MeasurableSet (gridBox c) := by
    rw [grid_translation]
    exact (MeasurableEquiv.addLeft (corner c)).measurableEmbedding.measurableSet_image.mpr
      (MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Ico))
  have hi (c : d → Fin K) : IntegrableOn f (gridBox c) volume := by
    apply hf.mono_set
    intro x hx
    have h : x ∈ halfBox d (K : ℝ) := by
      rw [← grid_partition]
      exact mem_iUnion.mpr ⟨c,hx⟩
    exact ⟨fun i => (h i (mem_univ i)).1, fun i => (h i (mem_univ i)).2.le⟩
  rw [setIntegral_congr_set (half_closed (d := d) (K : ℝ)).symm, ← grid_partition,
    integral_fintype_iUnion hg grid_disjoint hi]
  apply Finset.sum_congr rfl
  intro c _
  have emb : MeasurableEmbedding (corner c + ·) :=
    (MeasurableEquiv.addLeft (corner c)).measurableEmbedding
  rw [grid_translation, (measurePreserving_add_left volume (corner c)).setIntegral_image_emb emb]
  exact setIntegral_congr_set (half_closed (d := d) 1)

#print axioms halfBox
#print axioms corner
#print axioms gridBox
#print axioms half_closed
#print axioms grid_partition
#print axioms grid_disjoint
#print axioms grid_translation
#print axioms grid_integral

end Paper2.Period
