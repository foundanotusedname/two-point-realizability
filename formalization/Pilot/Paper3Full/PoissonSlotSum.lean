import Pilot.Paper3Full.PoissonSimple

/-! The factorial sums are over labels, including different slots carrying
identical values. No finiteness, simplicity or measurability is needed for
the deterministic identities. They also apply to tests with infinite mass. -/
open MeasureTheory Paper3.PoissonSample Paper3.PoissonInsertion Paper3.PoissonSweep
open Paper3.PoissonSimple
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonSlotSum
variable {E : Type}

def eraseBatch : (z : Batch E) → Fin z.1 → Batch E
  | ⟨0,_⟩, j => Fin.elim0 j
  | ⟨n+1,x⟩, j => ⟨n,rest j x⟩

def eraseSlot (ω : Table E) (s : Slot ω) : Table E :=
  Function.update ω s.1 (eraseBatch (ω s.1) s.2)

theorem visit_eq_sum (F : E → Table E → ℝ≥0∞) (i : ℕ) (ω : Table E) (z : Batch E) :
    visit F i ω z = ∑ j : Fin z.1, F (z.2 j) (Function.update ω i (eraseBatch z j)) := by
  rcases z with ⟨_|n,x⟩
  · simp [visit,PoissonSpatial.removeOne]
  · rfl

/-- Sum over the original slots with a test on the entire residual table. -/
theorem sweep_eraseSlot (F : E → Table E → ℝ≥0∞) (ω : Table E) :
    sweep F ω = ∑' s : Slot ω, F (point ω s) (eraseSlot ω s) := by
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro i
  rw [tsum_fintype]
  exact visit_eq_sum F i ω (ω i)

theorem sweep_eq_tsum (f : E → ℝ≥0∞) (ω : Table E) :
    sweep (fun a _ => f a) ω = ∑' s : Slot ω, f (point ω s) :=
  sweep_eraseSlot (fun a _ => f a) ω

def batchSum (f : E → ℝ≥0∞) (z : Batch E) := ∑ j : Fin z.1, f (z.2 j)

theorem batchSum_erase (f : E → ℝ≥0∞) (z : Batch E) (j : Fin z.1) :
    batchSum f (eraseBatch z j) = ∑ l : Fin z.1, if j = l then 0 else f (z.2 l) := by
  rcases z with ⟨_|n,x⟩
  · exact Fin.elim0 j
  · rw [j.sum_univ_succAbove (fun l => if j = l then 0 else f (x l))]
    simp only [if_true,zero_add]
    apply Finset.sum_congr rfl
    intro l _
    rw [if_neg (Fin.succAbove_ne j l).symm]
    rfl

/-- After erasing one slot the sum omits exactly that slot. Splitting the
finite batch avoids subtraction of extended real numbers. -/
theorem tsum_eraseSlot (f : E → ℝ≥0∞) (ω : Table E) (s : Slot ω) :
    (∑' t : Slot (eraseSlot ω s), f (point (eraseSlot ω s) t)) =
      ∑' t : Slot ω, if s = t then 0 else f (point ω t) := by
  rcases s with ⟨i,j⟩
  rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma']
  apply tsum_congr
  intro k
  rw [tsum_fintype,tsum_fintype]
  change batchSum f (Function.update ω i (eraseBatch (ω i) j) k) = _
  by_cases h : k = i
  · subst k
    rw [Function.update_self,batchSum_erase]
    apply Finset.sum_congr rfl
    intro l _
    have he : (⟨i,j⟩ : Slot ω) = ⟨i,l⟩ ↔ j = l := sigma_mk_injective.eq_iff
    simp only [he,point]
  · rw [Function.update_of_ne h]
    apply Finset.sum_congr rfl
    intro l _
    have hn : (⟨i,j⟩ : Slot ω) ≠ ⟨k,l⟩ := fun he => h (congrArg Sigma.fst he).symm
    rw [if_neg hn]
    rfl

theorem sweep_deleted (f : E → ℝ≥0∞) (ω : Table E) (s : Slot ω) :
    sweep (fun c _ => f c) (eraseSlot ω s) =
      ∑' t : Slot ω, if s = t then 0 else f (point ω t) := by
  rw [sweep_eq_tsum,tsum_eraseSlot]

theorem sweep_two_eq_tsum (f : E → E → ℝ≥0∞) (ω : Table E) :
    sweep (fun a => sweep (fun c _ => f a c)) ω =
      ∑' s : Slot ω, ∑' t : Slot ω, if s = t then 0 else f (point ω s) (point ω t) := by
  rw [sweep_eraseSlot]
  exact tsum_congr (fun s => sweep_deleted (f (point ω s)) ω s)

variable [MeasurableSpace E] [Nonempty E]

theorem slot_measurable {f : E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun ω : Table E => ∑' s : Slot ω, f (point ω s)) := by
  simp_rw [← sweep_eq_tsum]
  exact sweep_meas (F:=fun a _ => f a) (hf.comp measurable_fst)

theorem pair_measurable {f : E → E → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun ω : Table E => ∑' s : Slot ω, ∑' t : Slot ω,
      if s = t then 0 else f (point ω s) (point ω t)) := by
  simp_rw [← sweep_two_eq_tsum]
  exact sweep_meas (F:=fun a => sweep (fun c _ => f a c))
    (sweep_with_parameter (F:=fun a c _ => f a c)
      (hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))

theorem slot_first_moment (ν : Measure E) [SigmaFinite ν] {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, ∑' s : Slot ω, f (point ω s) ∂processLaw ν) = ∫⁻ a, f a ∂ν := by
  simp_rw [← sweep_eq_tsum]
  exact first_moment ν hf

theorem slot_second_moment (ν : Measure E) [SigmaFinite ν] {f : E → E → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ ω, ∑' s : Slot ω, ∑' t : Slot ω,
      (if s = t then 0 else f (point ω s) (point ω t)) ∂processLaw ν) =
      ∫⁻ a, ∫⁻ c, f a c ∂ν ∂ν := by
  simp_rw [← sweep_two_eq_tsum]
  exact second_moment ν hf

#print axioms eraseBatch
#print axioms eraseSlot
#print axioms visit_eq_sum
#print axioms sweep_eraseSlot
#print axioms sweep_eq_tsum
#print axioms batchSum
#print axioms batchSum_erase
#print axioms tsum_eraseSlot
#print axioms sweep_deleted
#print axioms sweep_two_eq_tsum
#print axioms slot_measurable
#print axioms pair_measurable
#print axioms slot_first_moment
#print axioms slot_second_moment
end Paper3.PoissonSlotSum
end
