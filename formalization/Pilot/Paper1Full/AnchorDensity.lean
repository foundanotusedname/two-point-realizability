import Pilot.Paper1Full.Conservation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Paper 1, Section 3. Local minimum-mark anchors. A measurable tie-breaking
rule depends only on relative displacements. Comparing reflected subcubes
bounds the probability of using the origin as an anchor.
-/
open MeasureTheory Finset ProbabilityTheory Filter
open Paper1Full.Resampling Paper1Full.Conservation
noncomputable section
namespace Paper1Full.AnchorDensity
set_option maxHeartbeats 700000
variable {I : Type} {d l : ℕ}

theorem choose_min [MeasurableSpace I] (s : Finset I) (hs : s.Nonempty) :
    ∃ f : (I → ℝ) → I, Measurable f ∧ ∀ w, f w ∈ s ∧ ∀ j ∈ s, w (f w) ≤ w j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨g,hg,hm⟩ := ih ht
      let P := fun w : I → ℝ => ∀ j ∈ t, w a ≤ w j
      have hp : MeasurableSet {w | P w} := by
        rw [show {w | P w} = ⋂ j ∈ t, {w : I → ℝ | w a ≤ w j} by ext; simp [P]]
        exact MeasurableSet.biInter t.countable_toSet fun j _ =>
          measurableSet_le (measurable_pi_apply a) (measurable_pi_apply j)
      refine ⟨fun w => if P w then a else g w, Measurable.ite hp measurable_const hg,?_⟩
      intro w
      by_cases hw : P w
      · simp only [if_pos hw]
        refine ⟨mem_insert_self _ _,fun j hj => ?_⟩
        rcases mem_insert.mp hj with rfl|hj
        · exact le_rfl
        · exact hw j hj
      · simp only [if_neg hw]
        refine ⟨mem_insert_of_mem (hm w).1,fun j hj => ?_⟩
        rcases mem_insert.mp hj with rfl|hj
        · unfold P at hw
          push_neg at hw
          obtain ⟨k,hk,hlt⟩ := hw
          exact ((hm w).2 k hk).trans hlt.le
        · exact (hm w).2 j hj
    · rw [not_nonempty_iff_eq_empty.mp ht]
      exact ⟨fun _ => a,measurable_const,by simp⟩

theorem cube_zero (d : ℕ) (hl : 0 < l) : (0 : Grid d) ∈ cube d l := by
  rw [cube_mem]
  simp [hl]

theorem displacement_exists (d : ℕ) (hl : 0 < l) :
    ∃ f : (cube d l → ℝ) → cube d l, Measurable f ∧ ∀ (w : cube d l → ℝ) j, w (f w) ≤ w j := by
  have hn : (univ : Finset (cube d l)).Nonempty := ⟨⟨0,cube_zero d hl⟩,mem_univ _⟩
  obtain ⟨f,hf,h⟩ := choose_min _ hn
  exact ⟨f,hf,fun w j => (h w).2 j (mem_univ j)⟩

def displacement (d : ℕ) (hl : 0 < l) := Classical.choose (displacement_exists d hl)

def anchor (hl : 0 < l) (x : Grid d) (ω : Grid d → ℝ) : Grid d :=
  x - (displacement d hl (fun u => ω (x-u.val))).val

theorem anchor_meas (hl : 0 < l) (x : Grid d) : Measurable (anchor hl x) := by
  have hf : Measurable (displacement d hl) := (Classical.choose_spec (displacement_exists d hl)).1
  have hsub : Measurable (fun u : cube d l => x-u.val) := measurable_of_countable _
  exact hsub.comp (hf.comp (measurable_pi_lambda _ (fun u => measurable_pi_apply (x-u.val))))

theorem displacement_mem (hl : 0 < l) (x : Grid d) (ω : Grid d → ℝ) :
    x - anchor hl x ω ∈ cube d l := by
  unfold anchor
  rw [sub_sub_cancel]
  exact Subtype.property _

theorem anchor_min (hl : 0 < l) (x y : Grid d) (hy : x-y ∈ cube d l) (ω : Grid d → ℝ) :
    ω (anchor hl x ω) ≤ ω y := by
  have h := (Classical.choose_spec (displacement_exists d hl)).2
    (fun u => ω (x-u.val)) ⟨x-y,hy⟩
  simpa only [anchor,displacement,sub_sub_cancel] using h

theorem anchor_shift (hl : 0 < l) (x z : Grid d) (ω : Grid d → ℝ) :
    anchor hl (z+x) ω = z + anchor hl x (shift z ω) := by
  simp only [anchor,shift,add_sub_assoc]

theorem anchor_local (hl : 0 < l) (x : Grid d) (ω ω' : Grid d → ℝ)
    (h : ∀ u ∈ cube d l, ω (x-u) = ω' (x-u)) : anchor hl x ω = anchor hl x ω' := by
  unfold anchor
  rw [show (fun u : cube d l => ω (x-u.val)) = fun u : cube d l => ω' (x-u.val) from
    funext (fun u => h _ u.property)]

def used (hl : 0 < l) (z : Grid d) := {ω : Grid d → ℝ | ∃ x, anchor hl x ω = z}

theorem used_meas (hl : 0 < l) (z : Grid d) : MeasurableSet (used hl z) := by
  rw [show used hl z = ⋃ x, {ω | anchor hl x ω = z} by ext ω; simp [used]]
  exact MeasurableSet.iUnion (fun x => (anchor_meas hl x) (measurableSet_singleton z))

def reflMap (σ : Fin d → Bool) (u : Grid d) : Grid d := fun i => if σ i then u i else -u i

theorem refl_inj (σ : Fin d → Bool) : Function.Injective (reflMap σ) := by
  intro u v h
  funext i
  have hi := congrFun h i
  cases e : σ i <;> simpa [reflMap,e] using hi

def half (l : ℕ) := (l+1)/2

def corner (l : ℕ) (σ : Fin d → Bool) := (cube d (half l)).image (reflMap σ)

theorem corner_card (l : ℕ) (σ : Fin d → Bool) : (corner l σ).card = (half l)^d := by
  rw [corner,card_image_of_injective _ (refl_inj σ),cube_card]

theorem corner_zero (hl : 0 < l) (σ : Fin d → Bool) : (0 : Grid d) ∈ corner l σ := by
  exact mem_image.mpr ⟨0,cube_zero d (show 0 < half l by unfold half; omega),by ext i; simp [reflMap]⟩

theorem longer_side {x : Grid d} (hx : x ∈ cube d l) :
    ∃ σ : Fin d → Bool, ∀ y ∈ corner l σ, x-y ∈ cube d l := by
  refine ⟨fun i => decide ((half l:ℤ) ≤ x i + 1),?_⟩
  intro y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  apply (cube_mem _ _).mpr
  intro i
  have hu' := (cube_mem _ _).mp hu i
  have hx' := (cube_mem _ _).mp hx i
  simp only [Pi.sub_apply,reflMap,decide_eq_true_eq]
  unfold half at *
  split <;> omega

def minimum (s : Finset I) (i : I) := {w : I → ℝ | ∀ j ∈ s, w i ≤ w j}

theorem corner_bound (hl : 0 < l) :
    used hl (0 : Grid d) ⊆ ⋃ σ : Fin d → Bool, minimum (corner l σ) 0 := by
  rintro ω ⟨x,hx⟩
  have hc := displacement_mem hl x ω
  rw [hx,sub_zero] at hc
  obtain ⟨σ,hσ⟩ := longer_side hc
  apply Set.mem_iUnion.mpr
  refine ⟨σ,fun y hy => ?_⟩
  simpa only [hx] using anchor_min hl x y (hσ _ hy) ω

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem minimum_meas (s : Finset I) (i : I) : MeasurableSet (minimum s i) := by
  rw [show minimum s i = ⋂ j ∈ s, {w : I → ℝ | w i ≤ w j} by ext; simp [minimum]]
  exact MeasurableSet.biInter s.countable_toSet fun j _ =>
    measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)

theorem minimum_swap (s : Finset I) {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
    (iid μ I).real (minimum s i) = (iid μ I).real (minimum s j) := by
  classical
  let p := Equiv.swap i j
  have hp : MeasurePreserving (fun ω : I → ℝ => ω ∘ p) (iid μ I) (iid μ I) :=
    ⟨measurable_pi_lambda _ (fun k => measurable_pi_apply (p k)), injective_law μ p p.injective⟩
  have hs (k : I) (hk : k ∈ s) : p k ∈ s := by
    by_cases h : k = i
    · subst k; simpa [p] using hj
    by_cases h' : k = j
    · subst k; simpa [p] using hi
    simpa [p,Equiv.swap_apply_of_ne_of_ne h h'] using hk
  have he : (fun ω : I → ℝ => ω ∘ p) ⁻¹' minimum s j = minimum s i := by
    ext ω
    change (∀ k ∈ s, ω (p j) ≤ ω (p k)) ↔ ∀ k ∈ s, ω i ≤ ω k
    constructor
    · intro h k hk
      simpa [p] using h (p k) (hs k hk)
    · intro h k hk
      simpa [p] using h (p k) (hs k hk)
  rw [← he]
  exact hp.measureReal_preimage (minimum_meas s j).nullMeasurableSet

variable [NoAtoms μ]
theorem labels_ne {i j : I} (h : i ≠ j) : ∀ᵐ ω ∂iid μ I, ω i ≠ ω j := by
  let E := {p : ℝ × ℝ | p.1 = p.2}
  have hm : MeasurableSet E := measurableSet_eq_fun measurable_fst measurable_snd
  have hz : μ.prod μ E = 0 := by
    rw [Measure.prod_apply hm]
    have hzero (a : ℝ) : μ (Prod.mk a ⁻¹' E) = 0 := by
      rw [show Prod.mk a ⁻¹' E = {a} by ext b; simp [E,eq_comm]]
      exact measure_singleton _
    simp [hzero]
  have hi : IndepFun (fun ω : I → ℝ => ω i) (fun ω => ω j) (iid μ I) :=
    (independent_labels μ I).indepFun h
  have he := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).mp hi
  rw [eval_law,eval_law] at he
  rw [← he,Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hm] at hz
  rw [ae_iff]
  simpa [E,Set.preimage] using hz

#print axioms choose_min
#print axioms cube_zero
#print axioms displacement_exists
#print axioms anchor_meas
#print axioms displacement_mem
#print axioms anchor_min
#print axioms anchor_shift
#print axioms anchor_local
#print axioms used_meas
#print axioms refl_inj
#print axioms corner_card
#print axioms corner_zero
#print axioms longer_side
#print axioms corner_bound
#print axioms minimum_meas
#print axioms minimum_swap
#print axioms labels_ne

theorem minimum_probability (s : Finset I) {i : I} (hi : i ∈ s) :
    (iid μ I).real (minimum s i) = 1 / s.card := by
  have hdis : Set.Pairwise (s : Set I) (fun a b => AEDisjoint (iid μ I) (minimum s a) (minimum s b)) := by
    intro a ha b hb hab
    have hn := labels_ne μ hab
    rw [ae_iff] at hn
    apply measure_mono_null _ hn
    intro ω hω
    exact not_not.mpr (le_antisymm (hω.1 b hb) (hω.2 a ha))
  have he : (⋃ j ∈ s, minimum s j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    obtain ⟨a,ha,hmin⟩ := exists_min_image s ω ⟨i,hi⟩
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,hmin⟩⟩
  have hc : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
  rw [eq_div_iff hc.ne',mul_comm,← nsmul_eq_mul,← sum_const]
  calc
    _ = ∑ j ∈ s, (iid μ I).real (minimum s j) := sum_congr rfl (fun j hj => minimum_swap μ s hi hj)
    _ = _ := by
      rw [← measureReal_biUnion_finset₀ hdis (fun j _ => (minimum_meas s j).nullMeasurableSet),he]
      simp

theorem origin_bound (d : ℕ) (hl : 0 < l) :
    (iid μ (Grid d)).real (used hl 0) ≤ (4:ℝ)^d / (l:ℝ)^d := by
  have hhalf : 0 < (half l : ℝ) := by exact_mod_cast (show 0 < half l by unfold half; omega)
  have hpos : 0 < (l : ℝ) := by exact_mod_cast hl
  have hle : (l:ℝ) ≤ 2 * (half l:ℝ) := by exact_mod_cast (show l ≤ 2*half l by unfold half; omega)
  refine (measureReal_mono (μ:=iid μ (Grid d)) (corner_bound hl)).trans
    ((measureReal_iUnion_fintype_le _).trans ?_)
  calc
    _ = ∑ _ : Fin d → Bool, (1:ℝ) / (half l:ℝ)^d := by
      apply sum_congr rfl
      intro σ _
      rw [minimum_probability μ _ (corner_zero hl σ),corner_card,Nat.cast_pow]
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
        Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
        ← mul_pow,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) d

omit [NoAtoms μ] in
theorem used_stationary (hl : 0 < l) (z : Grid d) :
    (iid μ (Grid d)).real (used hl z) = (iid μ (Grid d)).real (used hl 0) := by
  have hm : MeasurePreserving (shift z) (iid μ (Grid d)) (iid μ (Grid d)) :=
    ⟨shift_meas _,injective_law μ _ (fun _ _ h => add_left_cancel h)⟩
  have he : used hl z = shift z ⁻¹' used hl 0 := by
    ext ω
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨x-z,?_⟩
      have ht := anchor_shift hl (x-z) z ω
      rw [add_sub_cancel, hx] at ht
      exact add_left_cancel (ht.symm.trans (add_zero _).symm)
    · rintro ⟨x,hx⟩
      exact ⟨z+x,by rw [anchor_shift,hx,add_zero]⟩
  rw [he]
  exact hm.measureReal_preimage (used_meas hl 0).nullMeasurableSet

theorem anchor_density (hl : 0 < l) (z : Grid d) :
    (iid μ (Grid d)).real (used hl z) ≤ (4:ℝ)^d / (l:ℝ)^d :=
  (used_stationary μ hl z).le.trans (origin_bound μ d hl)

abbrev uniformMark : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico 0 1)

instance uniform_probability : IsProbabilityMeasure uniformMark :=
  ⟨by simp [uniformMark,Real.volume_Ico]⟩

theorem uniform_marks (hl : 0 < l) (z : Grid d) :
    (iid uniformMark (Grid d)).real (used hl z) ≤ (4:ℝ)^d / (l:ℝ)^d :=
  anchor_density uniformMark hl z

#print axioms minimum_probability
#print axioms origin_bound
#print axioms used_stationary
#print axioms anchor_density
#print axioms uniform_marks

/-- The cell assigned to an anchor is represented by displacements from that anchor. -/
def cell (hl : 0 < l) (z : Grid d) (ω : Grid d → ℝ) : Finset (Grid d) :=
  (cube d l).filter (fun u => anchor hl (z + u) ω = z)

theorem cell_mem (hl : 0 < l) (x z : Grid d) (ω : Grid d → ℝ) :
    x-z ∈ cell hl z ω ↔ anchor hl x ω = z := by
  rw [cell,mem_filter,add_sub_cancel]
  exact ⟨And.right,fun h => ⟨h ▸ displacement_mem hl x ω,h⟩⟩

theorem cell_nonempty (hl : 0 < l) (z : Grid d) (ω : Grid d → ℝ) :
    (cell hl z ω).Nonempty ↔ ω ∈ used hl z := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨z+u,(mem_filter.mp hu).2⟩
  · rintro ⟨x,hx⟩
    exact ⟨x-z,(cell_mem hl x z ω).mpr hx⟩

theorem cell_card (hl : 0 < l) (z : Grid d) (ω : Grid d → ℝ) :
    (cell hl z ω).card ≤ l^d := by
  rw [← cube_card d l]
  exact card_le_card (filter_subset _ _)

theorem cell_shift (hl : 0 < l) (x z : Grid d) (ω : Grid d → ℝ) :
    cell hl (z+x) ω = cell hl x (shift z ω) := by
  ext u
  simp only [cell,mem_filter,add_assoc,anchor_shift hl (x+u) z ω,add_right_inj]

theorem cell_local (hl : 0 < l) (x : Grid d) (ω ω' : Grid d → ℝ)
    (h : ∀ u ∈ box d (2*l), ω (x+u) = ω' (x+u)) :
    anchor hl x ω = anchor hl x ω' ∧ cell hl (anchor hl x ω) ω = cell hl (anchor hl x ω') ω' := by
  have h1 : anchor hl x ω = anchor hl x ω' := by
    apply anchor_local
    intro u hu
    rw [sub_eq_add_neg]
    apply h
    apply (box_mem _).mpr
    intro i
    have hi := (cube_mem _ _).mp hu i
    rw [Pi.neg_apply]
    omega
  refine ⟨h1,?_⟩
  rw [← h1]
  let z := anchor hl x ω
  have hx : x-z ∈ cube d l := displacement_mem hl x ω
  ext u
  simp only [cell,mem_filter]
  apply and_congr_right
  intro hu
  have he : anchor hl (z+u) ω = anchor hl (z+u) ω' := by
    apply anchor_local
    intro v hv
    rw [show z+u-v = x+(z+u-v-x) by abel]
    apply h
    apply (box_mem _).mpr
    intro i
    have hi := (cube_mem _ _).mp hu i
    have hj := (cube_mem _ _).mp hv i
    have hk := (cube_mem _ _).mp hx i
    simp only [Pi.sub_apply,Pi.add_apply] at hk ⊢
    omega
  exact iff_of_eq (congrArg (fun a => a = z) he)

def usedCount (hl : 0 < l) (B : Finset (Grid d)) (ω : Grid d → ℝ) : ℝ :=
  ∑ z ∈ B, (used hl z).indicator (fun _ => (1:ℝ)) ω

omit [NoAtoms μ] in
theorem usedCount_integrable (hl : 0 < l) (B : Finset (Grid d)) :
    Integrable (usedCount hl B) (iid μ (Grid d)) :=
  integrable_finset_sum B (fun z _ => (integrable_const _).indicator (used_meas hl z))

theorem usedCount_bound (hl : 0 < l) (B : Finset (Grid d)) :
    (∫ ω, usedCount hl B ω ∂iid μ (Grid d)) ≤ (B.card:ℝ) * ((4:ℝ)^d / (l:ℝ)^d) := by
  unfold usedCount
  rw [integral_finset_sum _ (fun z _ => (integrable_const _).indicator (used_meas hl z)),
      ← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z _
  rw [integral_indicator (used_meas hl z),setIntegral_const,smul_eq_mul,mul_one]
  exact anchor_density μ hl z

#print axioms uniform_probability
#print axioms cell_mem
#print axioms cell_nonempty
#print axioms cell_card
#print axioms cell_shift
#print axioms cell_local
#print axioms usedCount_integrable
#print axioms usedCount_bound

end Paper1Full.AnchorDensity
end
