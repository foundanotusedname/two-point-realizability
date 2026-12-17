import Pilot.Paper1Tail.PlanarSlots

/-! A countable code for each finite family of children suffices. The full
ancestral sequence need not take countably many values. -/
open MeasureTheory Finset Paper1Phase.FluxReal Paper1Full.Resampling
open scoped Classical
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {P I J G : Type} [MeasurableSpace G] [MeasurableSpace J] [Countable J]
  [MeasurableSingletonClass J] [MeasurableSpace I] [MeasurableSingletonClass I]
  (p : J → P) (i : J → I) (s : J → Finset I) (w : J → I → ℝ)
  (d : G → ℕ → J) (hd : ∀ k, Measurable (fun g => d g k))

def exitCode (c : Fin 4) (z : G × Pool P) :=
  slot (p ∘ d z.1) (i ∘ d z.1) (s ∘ d z.1) (w ∘ d z.1) c z.2

def lastCode (z : G × Pool P) :=
  lastSlot (p ∘ d z.1) (i ∘ d z.1) (s ∘ d z.1) (w ∘ d z.1) z.2

include hd in
theorem exitCode_meas (c : Fin 4) : Measurable (exitCode p i s w d c) := by
  let F (k : ℕ) (z : G × Pool P) := fails (i ∘ d z.1) (s ∘ d z.1) (w ∘ d z.1) k
    (readLine (p ∘ d z.1) c z.2)
  have hf (k) : MeasurableSet {z | F k z} := by
    let A (j : J) := promoted (i j) (s j) (w j)
    have he : {z | F k z} = ⋃ j : J, {z : G × Pool P | d z.1 k = j} ∩
        {z : G × Pool P | z.2 (c,k,p j) ∉ A j} := by
      ext z
      simp [F,fails,A,readLine]
    rw [he]
    exact MeasurableSet.iUnion fun j => (((hd k).comp measurable_fst)
      (measurableSet_singleton j)).inter (((measurable_pi_apply (c,k,p j)).comp
      (show Measurable (fun z : G × Pool P => z.2) from measurable_snd))
        (promoted_meas (i j) (s j) (w j)).compl)
  have hm : MeasurableSet {z | ∃ k, F k z} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion hf
  apply measurable_to_countable'
  intro n
  have he : {z | exitCode p i s w d c z = n} =
      ({z | F n z} ∩ ⋂ j : ℕ, ⋂ _ : j < n, {z | F j z}ᶜ) ∪
      ({z | ∃ j, F j z}ᶜ ∩ {z | 0 = n}) := by
    ext z
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_compl_iff]
    change (if h : ∃ j, F j z then Nat.find h else 0) = n ↔ _
    by_cases h : ∃ j, F j z
    · simp only [dif_pos h,h,not_true_eq_false,false_and,or_false]
      exact Nat.find_eq_iff h
    · have hh : ¬F n z := fun hn => h ⟨n,hn⟩
      simp [h,hh]
  change MeasurableSet {z | exitCode p i s w d c z = n}
  rw [he]
  exact ((hf n).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (hf j).compl)).union (hm.compl.inter (by by_cases h : 0 = n <;> simp [h]))

include hd in
theorem lastCode_meas : Measurable (lastCode p i s w d) := by
  have h : Measurable (fun z => fun c => exitCode p i s w d c z) :=
    measurable_pi_lambda _ (exitCode_meas p i s w d hd)
  exact (measurable_of_countable (fun f : Fin 4 → ℕ => Finset.univ.sup f)).comp h

include hd in
theorem pool_radius [DecidableEq I] {μ : Measure G} [IsProbabilityMeasure μ]
    {b B C : ℝ} (hb : 0 < b) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (W : ℕ → G → ℝ) (R : G × Pool P → ℝ) (hm : ∀ j, Measurable (W j))
    (hr : ∀ᵐ z ∂μ.prod (poolLaw P), ∃ j ≤ lastCode p i s w d z, R z ≤ W j z.1)
    (hgeo : ∀ᵐ g ∂μ, ∃ a : ℕ → ℝ, (∀ k, i (d g k) ∈ s (d g k)) ∧
      (∀ k, ∀ j ∈ s (d g k), 0 ≤ w (d g k) j) ∧ (∀ k, w (d g k) (i (d g k)) = a k) ∧
      (∀ k, ∑ j ∈ s (d g k), w (d g k) j = a (k+1)) ∧ a 0 ≤ 64*b*B^2 ∧
      (∀ k, b*(B*100^k)^2 ≤ a k))
    (hc : ∀ j t, 0 < t → μ.real {g | t < W j g} ≤ C * (B*100^j/t)^4)
    {t : ℝ} (ht : 0 ≤ t) :
    (μ.prod (poolLaw P)).real {z | t < R z} ≤ 3*(256*C)*(101*B)^2/(1+t)^2 := by
  refine conditional_radius hB hC (fun c g u => exitCode p i s w d c (g,u))
    (lastCode p i s w d) W R (lastCode_meas p i s w d hd) hm hr
    (fun g u => lastSlot_spec (p ∘ d g) (i ∘ d g) (s ∘ d g) (w ∘ d g) u) ?_ hc ht
  intro j
  filter_upwards [hgeo] with g hg c
  obtain ⟨a,hi,hw,hx,hs,hu,hl⟩ := hg
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have ha (k) : 0 < a k := lt_of_lt_of_le (by positivity) (hl k)
  exact slot_bound (p ∘ d g) (i ∘ d g) (s ∘ d g) (w ∘ d g) a ha hi hw hx hs hb hB' hu hl c j

#print axioms exitCode_meas
#print axioms lastCode_meas
#print axioms pool_radius
end Paper1Tail.Planar
end
