import Pilot.Paper1Tail.QuartetReserve

/-! Events determined by disjoint finite sets of labels are independent.
Applied to any finite family of separated starts this gives the exact
probability of simultaneous reservation, including triples. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
noncomputable section
namespace Paper1Tail.Reserve
variable {d : ℕ}

def reads {I A : Type} (S : Finset I) (E : Set (I → A)) : Prop :=
  ∀ ω ω', (∀ i ∈ S, ω i = ω' i) → (ω ∈ E ↔ ω' ∈ E)

theorem pullback {I A : Type} [MeasurableSpace A] [Nonempty A] {S : Finset I}
    {E : Set (I → A)} (hm : MeasurableSet E) (hr : reads S E) :
    ∃ B : Set (S → A), MeasurableSet B ∧ E = (fun ω i => ω i.val) ⁻¹' B := by
  classical
  let a : A := Classical.choice inferInstance
  let f : (S → A) → I → A := fun y i => if h : i ∈ S then y ⟨i,h⟩ else a
  have hf : Measurable f := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i ∈ S
    · simpa only [f,dif_pos h] using (measurable_pi_apply (⟨i,h⟩ : S) (X:=fun _ => A))
    · simp only [f,dif_neg h]
      exact measurable_const
  refine ⟨f ⁻¹' E,hf hm,?_⟩
  ext ω
  exact hr ω (f (fun i => ω i.val)) fun i hi => by simp [f,hi]

theorem independent {I A : Type} [MeasurableSpace A] [Nonempty A] (μ : Measure A)
    [IsProbabilityMeasure μ] {S T : Finset I} {E F : Set (I → A)} (hd : Disjoint S T)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hr : reads S E) (hs : reads T F) :
    (iid μ I).real (E ∩ F) = (iid μ I).real E * (iid μ I).real F := by
  obtain ⟨B,hB,rfl⟩ := pullback hm hr
  obtain ⟨C,hC,rfl⟩ := pullback hn hs
  have hh := (independent_labels μ I).indepFun_finset S T hd (fun i => measurable_pi_apply i)
  exact (congrArg ENNReal.toReal (hh.measure_inter_preimage_eq_mul B C hB hC)).trans ENNReal.toReal_mul

theorem separated {x y : Grid d} {r : ℕ} (h : y-x ∉ box d (2*r)) :
    Disjoint (window x r) (window y r) := by
  refine disjoint_left.mpr fun z hz hw => h ((box_mem _).mpr fun i => ?_)
  have ha := (box_mem _).mp (window_mem.mp hz) i
  have hb := (box_mem _).mp (window_mem.mp hw) i
  simp only [Pi.sub_apply] at ha hb ⊢
  omega

theorem joint_start (r : ℕ) (S : Finset (Grid d))
    (hs : ∀ x ∈ S, ∀ y ∈ S, y ≠ x → y-x ∉ box d (2*r)) :
    (iid uniformMark (Grid d)).real (⋂ x ∈ S, start x r) = (1/((2:ℝ)*r+1)^d)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hh (x) (hx : x ∈ S) (y) (hy : y ∈ S) := hs x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    have hd : Disjoint (window a r) (S.biUnion (fun x => window x r)) := by
      apply disjoint_left.mpr
      intro z hz hw
      obtain ⟨y,hy,hz'⟩ := mem_biUnion.mp hw
      have hne : y ≠ a := fun e => ha (e ▸ hy)
      exact disjoint_left.mp (separated (hs a (mem_insert_self _ _) y (mem_insert_of_mem hy) hne)) hz hz'
    have hr : reads (S.biUnion (fun x => window x r)) (⋂ x ∈ S, start x r) := by
      intro ω ω' he
      simp only [Set.mem_iInter]
      exact forall_congr' fun x => forall_congr' fun hx => start_local
        (fun i hi => he i (mem_biUnion.mpr ⟨x,hx,hi⟩))
    rw [Finset.set_biInter_insert,card_insert_of_not_mem ha,pow_succ',
      independent uniformMark hd (start_meas a r) (show MeasurableSet (⋂ x ∈ S, start x r) from
        MeasurableSet.biInter S.countable_toSet fun x _ => start_meas x r) (fun _ _ h => start_local h) hr,start_density,ih hh]

#print axioms pullback
#print axioms independent
#print axioms separated
#print axioms joint_start
end Paper1Tail.Reserve
end
