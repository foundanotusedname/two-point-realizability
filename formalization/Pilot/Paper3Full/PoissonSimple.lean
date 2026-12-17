import Pilot.Paper3Full.PoissonGlobalPair

/-! Simplicity of the space-time process. The two visits count ordered distinct
slots. In particular they detect a repeated value even inside a single batch. -/
open MeasureTheory Paper3.PoissonSample Paper3.PoissonInsertion Paper3.PoissonSweep
open Paper3.PoissonPartition Set
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonSimple
variable {E : Type}

abbrev Slot (ω : Table E) := Σ i : ℕ, Fin (ω i).1

def point (ω : Table E) (s : Slot ω) : E := (ω s.1).2 s.2

def pairCount (R : Set (E × E)) (ω : Table E) : ℝ≥0∞ :=
  sweep (fun a => sweep (fun b _ => R.indicator (fun _ => (1 : ℝ≥0∞)) (a,b))) ω

/-- A zero visit forces the selected summand to vanish. Each other slot of
this batch has a representative in the residual batch. -/
theorem visit_zero {F : E → Table E → ℝ≥0∞} {i : ℕ} {ω : Table E} (z : Batch E)
    (h : visit F i ω z = 0) (j : Fin z.1) :
    ∃ z' : Batch E, F (z.2 j) (Function.update ω i z') = 0 ∧
      ∀ k : Fin z.1, k ≠ j → ∃ l : Fin z'.1, z'.2 l = z.2 k := by
  rcases z with ⟨_|n,x⟩
  · exact Fin.elim0 j
  · change (∑ k : Fin (n+1), F (x k) (Function.update ω i (⟨n,rest k x⟩ : Batch E))) = 0 at h
    refine ⟨⟨n,rest j x⟩,?_,?_⟩
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le _)).mp h j (Finset.mem_univ _)
    · intro k hkj
      obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hkj
      exact ⟨l,congrArg x hl⟩

theorem visit_zero_point {g : E → ℝ≥0∞} {i : ℕ} {ω : Table E} (z : Batch E)
    (h : visit (fun a _ => g a) i ω z = 0) (j : Fin z.1) : g (z.2 j) = 0 :=
  (visit_zero z h j).choose_spec.1

theorem pair_zero_point {R : Set (E × E)} {ω : Table E} (h : pairCount R ω = 0)
    {s t : Slot ω} (hne : s ≠ t) : (point ω s, point ω t) ∉ R := by
  rcases s with ⟨i,j⟩
  rcases t with ⟨k,l⟩
  let g : E → ℝ≥0∞ := fun b => R.indicator (fun _ => (1 : ℝ≥0∞)) ((ω i).2 j,b)
  unfold pairCount sweep at h
  obtain ⟨z,hz,hs⟩ := visit_zero (ω i) (ENNReal.tsum_eq_zero.mp h i) j
  change sweep (fun a _ => g a) (Function.update ω i z) = 0 at hz
  unfold sweep at hz
  have hh := ENNReal.tsum_eq_zero.mp hz k
  have hg : g ((ω k).2 l) = 0 := by
    by_cases hk : k = i
    · subst k
      rw [Function.update_self] at hh
      obtain ⟨r,hr⟩ := hs l (fun e => hne (by cases e; rfl))
      rw [← hr]
      exact visit_zero_point z hh r
    · rw [Function.update_of_ne hk] at hh
      exact visit_zero_point (ω k) hh l
  intro hr
  change ((ω i).2 j,(ω k).2 l) ∈ R at hr
  simp [g,hr] at hg

variable [MeasurableSpace E] [Nonempty E]

theorem pairCount_meas {R : Set (E × E)} (hR : MeasurableSet R) : Measurable (pairCount R) := by
  have hm : Measurable (R.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hR
  exact sweep_meas (F:=fun a => sweep (fun b _ => R.indicator (fun _ => (1 : ℝ≥0∞)) (a,b)))
    (sweep_with_parameter (F:=fun a b _ => R.indicator (fun _ => (1 : ℝ≥0∞)) (a,b))
      (hm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))

theorem ae_no_pairs (ν : Measure E) [SigmaFinite ν] {R : Set (E × E)} (hR : MeasurableSet R)
    (hnull : ∀ a, ν (Prod.mk a ⁻¹' R) = 0) : ∀ᵐ ω ∂processLaw ν, pairCount R ω = 0 := by
  apply (lintegral_eq_zero_iff (pairCount_meas hR)).mp
  let f := fun a b : E => R.indicator (fun _ => (1 : ℝ≥0∞)) (a,b)
  have hf : Measurable (Function.uncurry f) := measurable_const.indicator hR
  unfold pairCount
  rw [second_moment ν (f:=f) hf]
  have hi (a : E) : (∫⁻ b, f a b ∂ν) = 0 := by
    have hm : MeasurableSet (Prod.mk a ⁻¹' R) := (measurable_const.prodMk measurable_id) hR
    change (∫⁻ b, (Prod.mk a ⁻¹' R).indicator (fun _ => (1 : ℝ≥0∞)) b ∂ν) = 0
    rw [lintegral_indicator hm,setLIntegral_one,hnull]
  simp [hi]

def sameTime (d : ℕ) : Set (SpaceTime d × SpaceTime d) := {p | p.1.2 = p.2.2}

def sameSpace (d : ℕ) : Set (SpaceTime d × SpaceTime d) := {p | p.1.1 = p.2.1}

theorem ae_no_time_ties (d : ℕ) : ∀ᵐ ω ∂processLaw (intensity d), pairCount (sameTime d) ω = 0 := by
  apply ae_no_pairs
  · exact measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
  · intro a
    rw [show Prod.mk a ⁻¹' sameTime d = univ ×ˢ {a.2} by ext b; simp [sameTime,eq_comm],
      intensity,Measure.prod_prod,measure_singleton,mul_zero]

theorem ae_no_space_ties (d : ℕ) (hd : 0 < d) :
    ∀ᵐ ω ∂processLaw (intensity d), pairCount (sameSpace d) ω = 0 := by
  letI : NeZero d := ⟨hd.ne'⟩
  apply ae_no_pairs
  · exact measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  · intro a
    rw [show Prod.mk a ⁻¹' sameSpace d = {a.1} ×ˢ univ by ext b; simp [sameSpace,eq_comm],
      intensity,Measure.prod_prod,measure_singleton,zero_mul]

theorem ae_simple (d : ℕ) (hd : 0 < d) : ∀ᵐ ω ∂processLaw (intensity d),
    Function.Injective (fun s : Slot ω => (point ω s).1) ∧
    Function.Injective (fun s : Slot ω => (point ω s).2) ∧ Function.Injective (point ω) := by
  filter_upwards [ae_no_space_ties d hd, ae_no_time_ties d] with ω hs ht
  have htime : Function.Injective (fun s : Slot ω => (point ω s).2) := by
    intro s t h
    by_contra hne
    exact pair_zero_point ht hne h
  refine ⟨?_,htime,fun _ _ he => htime (congrArg Prod.snd he)⟩
  intro s t h
  by_contra hne
  exact pair_zero_point hs hne h

/-- The same full-measure event works for every thinning of the table. -/
theorem ae_thinning_simple (d : ℕ) (hd : 0 < d) : ∀ᵐ ω ∂processLaw (intensity d),
    ∀ A : Set (Slot ω), Set.InjOn (fun s => (point ω s).1) A ∧
      Set.InjOn (fun s => (point ω s).2) A := by
  filter_upwards [ae_simple d hd] with ω h
  exact fun _ => ⟨h.1.injOn,h.2.1.injOn⟩

#print axioms Slot
#print axioms point
#print axioms pairCount
#print axioms visit_zero
#print axioms visit_zero_point
#print axioms pair_zero_point
#print axioms pairCount_meas
#print axioms ae_no_pairs
#print axioms sameTime
#print axioms sameSpace
#print axioms ae_no_time_ties
#print axioms ae_no_space_ties
#print axioms ae_simple
#print axioms ae_thinning_simple
end Paper3.PoissonSimple
end
