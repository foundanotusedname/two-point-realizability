import Pilot.Paper1Tail.QuartetSpinBalance

/-! Paper 1, signed groups. A directed start is counted once for each
relative position that can be translated to the observation site. -/
open MeasureTheory Paper1Full.Resampling Finset Filter Topology
noncomputable section
namespace Paper1Tail.QuartetSpin
set_option maxHeartbeats 1800000
variable {d : ℕ} {G Ω : Type} {E : G → Grid d → Set Ω} {T : G → Finset (Grid d)}
  {x : Grid d} {A : Set Ω} {ω : Ω}

def Covers (E : G → Grid d → Set Ω) (T : G → Finset (Grid d))
    (x : Grid d) (A : Set Ω) (ω : Ω) : Prop :=
  (ω ∈ A ↔ ∃ g a, a ∈ T g ∧ ω ∈ E g (x - a)) ∧
  ∀ g a, a ∈ T g → ω ∈ E g (x - a) →
    ∀ g' a', a' ∈ T g' → ω ∈ E g' (x - a') → g' = g ∧ a' = a

def partialWeight (E : G → Grid d → Set Ω) (T : G → Finset (Grid d))
    (x : Grid d) (w : G → Grid d → ℝ) (s : Finset G) (ω : Ω) : ℝ :=
  ∑ g ∈ s, ∑ a ∈ T g, (E g (x - a)).indicator (fun _ => w g a) ω

variable {w : G → Grid d → ℝ} {f : Ω → ℝ}

theorem partialWeight_hit (hc : Covers E T x A ω)
    (hw : ∀ g a, a ∈ T g → ω ∈ E g (x - a) → w g a = f ω)
    {g : G} {a : Grid d} (ha : a ∈ T g) (he : ω ∈ E g (x - a))
    (s : Finset G) (hs : g ∈ s) : partialWeight E T x w s ω = f ω := by
  classical
  unfold partialWeight
  rw [sum_eq_single_of_mem g hs]
  · rw [sum_eq_single_of_mem a ha]
    · rw [Set.indicator_of_mem he,hw g a ha he]
    · intro b hb hne
      exact Set.indicator_of_not_mem (fun h => hne (hc.2 g a ha he g b hb h).2) _
  · intro j _ hne
    apply sum_eq_zero
    intro b hb
    exact Set.indicator_of_not_mem (fun h => hne (hc.2 g a ha he j b hb h).1) _

theorem partialWeight_miss (s : Finset G)
    (h : ¬ ∃ g ∈ s, ∃ a ∈ T g, ω ∈ E g (x - a)) : partialWeight E T x w s ω = 0 := by
  apply sum_eq_zero
  intro g hg
  apply sum_eq_zero
  intro a ha
  exact Set.indicator_of_not_mem (fun he => h ⟨g,hg,a,ha,he⟩) _

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem equal_start_mass (τ : Grid d → Ω → Ω)
    (hp : ∀ b, MeasurePreserving (τ b) μ μ)
    (hm : ∀ g b, MeasurableSet (E g b))
    (ht : ∀ g b, E g b = τ b ⁻¹' E g 0) (g : G) (b : Grid d) :
    μ.real (E g b) = μ.real (E g 0) := by
  rw [ht g b,Measure.real,Measure.real,(hp b).measure_preimage (hm g 0).nullMeasurableSet]

variable [Countable G]

theorem group_weight (hA : MeasurableSet A) (hm : ∀ g b, MeasurableSet (E g b))
    (ht : ∀ g b, μ.real (E g b) = μ.real (E g 0))
    (hc : ∀ᵐ ω ∂μ, Covers E T x A ω) (hf : Integrable f μ)
    (hw : ∀ᵐ ω ∂μ, ∀ g a, a ∈ T g → ω ∈ E g (x - a) → w g a = f ω) :
    HasSum (fun g => μ.real (E g 0) * ∑ a ∈ T g, w g a) (∫ ω in A, f ω ∂μ) := by
  classical
  have hi (g : G) (a : Grid d) : Integrable ((E g (x - a)).indicator (fun _ => w g a)) μ :=
    (integrable_const _).indicator (hm _ _)
  have hj (g : G) : Integrable (fun ω => ∑ a ∈ T g,
      (E g (x - a)).indicator (fun _ => w g a) ω) μ :=
    integrable_finset_sum _ fun a _ => hi g a
  have hk (s : Finset G) : Integrable (partialWeight E T x w s) μ :=
    integrable_finset_sum _ fun g _ => hj g
  have hb (s : Finset G) : ∀ᵐ ω ∂μ, ‖partialWeight E T x w s ω‖ ≤ ‖f ω‖ := by
    filter_upwards [hc,hw] with ω h k
    by_cases hs : ∃ g ∈ s, ∃ a ∈ T g, ω ∈ E g (x - a)
    · obtain ⟨g,hg,a,ha,he⟩ := hs
      exact le_of_eq (congrArg norm (partialWeight_hit h k ha he s hg))
    · rw [partialWeight_miss s hs,norm_zero]
      exact norm_nonneg _
  have hl : ∀ᵐ ω ∂μ, Tendsto (fun s => partialWeight E T x w s ω) atTop (𝓝 (A.indicator f ω)) := by
    filter_upwards [hc,hw] with ω h k
    apply tendsto_const_nhds.congr'
    by_cases ho : ω ∈ A
    · obtain ⟨g,a,ha,he⟩ := h.1.mp ho
      filter_upwards [eventually_ge_atTop ({g} : Finset G)] with s hs
      rw [Set.indicator_of_mem ho]
      exact (partialWeight_hit h k ha he s (hs (mem_singleton_self g))).symm
    · exact Eventually.of_forall fun s => by
        rw [Set.indicator_of_not_mem ho]
        exact (partialWeight_miss s (by
          rintro ⟨g,_,a,ha,he⟩
          exact ho (h.1.mpr ⟨g,a,ha,he⟩))).symm
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (F:=partialWeight E T x w)
    (f:=A.indicator f) (fun ω => ‖f ω‖) (Eventually.of_forall fun s => (hk s).aestronglyMeasurable)
    (Eventually.of_forall hb) hf.norm hl
  have he (s : Finset G) : (∫ ω, partialWeight E T x w s ω ∂μ) =
      ∑ g ∈ s, μ.real (E g 0) * ∑ a ∈ T g, w g a := by
    unfold partialWeight
    rw [integral_finset_sum _ (fun g _ => hj g)]
    apply sum_congr rfl
    intro g _
    rw [integral_finset_sum _ (fun a _ => hi g a),mul_sum]
    apply sum_congr rfl
    intro a _
    rw [integral_indicator (hm _ _),setIntegral_const,smul_eq_mul,ht]
  simp only [he,integral_indicator hA] at h
  exact h

theorem group_intensity (hA : MeasurableSet A) (hm : ∀ g b, MeasurableSet (E g b))
    (ht : ∀ g b, μ.real (E g b) = μ.real (E g 0))
    (hc : ∀ᵐ ω ∂μ, Covers E T x A ω) :
    HasSum (fun g => ((T g).card : ℝ) * μ.real (E g 0)) (μ.real A) := by
  have h := group_weight (w:=fun _ _ => (1:ℝ)) (f:=fun _ => (1:ℝ)) hA hm ht hc
    (integrable_const _) (Eventually.of_forall fun _ _ _ _ _ => rfl)
  simpa [setIntegral_const,smul_eq_mul,mul_comm] using h

#print axioms partialWeight_hit
#print axioms partialWeight_miss
#print axioms equal_start_mass
#print axioms group_weight
#print axioms group_intensity
end Paper1Tail.QuartetSpin
end
