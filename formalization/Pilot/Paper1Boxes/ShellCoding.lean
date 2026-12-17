import Pilot.Paper1Boxes.LocalShell

/-! A finite family of old-group queries determines the new group. All choices
of finite partitions are made by a single map on a countable space. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation Paper1.Boxes.CoreLabels
open scoped Classical
noncomputable section
namespace Paper1.Boxes.ShellGroups
set_option maxHeartbeats 1200000
variable {d q k D a l : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem response_meas (L : Ω → Tag d l) (C : Ω → Groups d)
    (hl : @Measurable _ _ inferInstance ⊤ L)
    (hc : ∀ x S, MeasurableSet {w | C w x = S}) (q k D : ℕ) (S : Finset (Grid d)) :
    MeasurableSet {w | response q k D (L w) (C w) = S} := by
  let W := probes d l q k D
  let T := Tag d l × (W → Finset (Grid d))
  let obs (w : Ω) : T := (L w,fun z => C w z.val)
  have hm (t : T) : MeasurableSet {w | obs w = t} := by
    have he : {w | obs w = t} = (L ⁻¹' {t.1}) ∩ ⋂ z : W, {w | C w z.val = t.2 z} := by
      ext w
      simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter]
      constructor
      · intro h
        exact ⟨congrArg Prod.fst h,fun z => congrFun (congrArg Prod.snd h) z⟩
      · intro h
        exact Prod.ext h.1 (funext h.2)
    rw [he]
    exact (hl (show @MeasurableSet _ ⊤ {t.1} from trivial)).inter
      (MeasurableSet.iInter fun z : W => hc z.val (t.2 z))
  let good : Set T := obs '' {w | response q k D (L w) (C w) = S}
  have he : {w | response q k D (L w) (C w) = S} = ⋃ t : good, {w | obs w = t.val} := by
    ext w
    simp only [Set.mem_setOf_eq,Set.mem_iUnion]
    constructor
    · exact fun h => ⟨⟨obs w,⟨w,h,rfl⟩⟩,rfl⟩
    · rintro ⟨⟨t,z,hz,rfl⟩,ht⟩
      have hL : L w = L z := congrArg Prod.fst ht
      rw [hL]
      apply Eq.trans _ hz
      apply response_local
      intro v hv
      exact congrFun (congrArg Prod.snd ht) ⟨v,hv⟩
  rw [he]
  exact MeasurableSet.iUnion fun t => hm t.val

theorem update_meas (marks : Ω → Marks d) (C : Ω → Groups d) (hm : Measurable marks)
    (hc : ∀ x S, MeasurableSet {w | C w x = S}) (q k D a : ℕ) (hl : 0 < l)
    (x : Grid d) (S : Finset (Grid d)) :
    MeasurableSet {w | update q k D a hl (marks w) (C w) x = S} := by
  apply response_meas (fun w => field a hl (marks w) x) (fun w z => C w (x+z))
  · intro s hs
    have hms : Measurable (fun w => shift x (marks w)) :=
      measurable_pi_lambda _ (fun i => (measurable_pi_apply (x+i)).comp hm)
    exact hms (label_meas a d hl hs)
  · exact fun z => hc (x+z)

def Determined {A B : Type} (f : (Grid d → A) → B) (w : Grid d → A) :=
  ∃ s : Finset (Grid d), ∀ w', (∀ i ∈ s, w i = w' i) → f w = f w'

theorem update_local {A : Type} (m : A → ℝ) (C : (Grid d → A) → Groups d)
    (w : Grid d → A) (hc : ∀ x, Determined (fun w => C w x) w) (q k D a : ℕ)
    (hl : 0 < l) (x : Grid d) :
    Determined (fun w => update q k D a hl (m ∘ w) (C w) x) w := by
  unfold Determined at hc
  choose s hs using hc
  refine ⟨((box d (a+l)).image (x+·)) ∪ ((probes d l q k D).biUnion fun z => s (x+z)),?_⟩
  intro w' hw
  have he : field a hl (m ∘ w) x = field a hl (m ∘ w') x := by
    apply label_local
    intro i hi
    exact congrArg m (hw (x+i) (mem_union.mpr (Or.inl (mem_image_of_mem _ hi))))
  simp only [update,he]
  apply response_local
  intro z hz
  apply hs (x+z) w'
  intro j hj
  exact hw j (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨z,hz,hj⟩)))

theorem update_finitary {A : Type} [MeasurableSpace A] {μ : Measure (Grid d → A)}
    (m : A → ℝ) (C : (Grid d → A) → Groups d)
    (hc : ∀ x, ∀ᵐ w ∂μ, Determined (fun w => C w x) w) (q k D a : ℕ) (hl : 0 < l) :
    ∀ᵐ w ∂μ, ∀ x, Determined (fun w => update q k D a hl (m ∘ w) (C w) x) w := by
  filter_upwards [ae_all_iff.mpr hc] with w hw
  exact update_local m C w hw q k D a hl

#print axioms response_meas
#print axioms update_meas
#print axioms Determined
#print axioms update_local
#print axioms update_finitary
end Paper1.Boxes.ShellGroups
end
