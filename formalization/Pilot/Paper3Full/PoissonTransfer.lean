import Pilot.Paper3Full.PoissonSweep
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Transfer through a common observable by Lusin separation. This avoids choosing
an enumeration of an unordered configuration measurably. -/
open MeasureTheory Set Paper3.PoissonSample Paper3.PoissonSweep Filter
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonTransfer
variable {E : Type} [MeasurableSpace E]

def decode (z : (ℕ → E) × ℕ) : Batch E := ⟨z.2,fun i => z.1 i.val⟩

theorem decode_meas : Measurable (decode (E:=E)) := by
  apply measurable_from_prod_countable
  intro n
  exact (include_meas n).comp (measurable_pi_lambda _ fun i : Fin n => measurable_pi_apply i.val)

omit [MeasurableSpace E] in
theorem decode_surj [Nonempty E] : Function.Surjective (decode (E:=E)) := by
  rintro ⟨n,x⟩
  refine ⟨(fun i => if h : i < n then x ⟨i,h⟩ else Classical.choice inferInstance,n),?_⟩
  simp [decode]

variable [Nonempty E] [StandardBorelSpace E] {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

omit [T2Space Y] in
theorem analytic_image {s : Set (Table E)} (hs : MeasurableSet s) {f : Table E → Y}
    (hf : Measurable f) : AnalyticSet (f '' s) := by
  let d : (ℕ → ((ℕ → E) × ℕ)) → Table E := fun z i => decode (z i)
  have hd : Measurable d := measurable_pi_lambda _ fun i => decode_meas.comp (measurable_pi_apply i)
  have hs' : Function.Surjective d := by
    intro ω
    choose z hz using fun i => decode_surj (ω i)
    exact ⟨z,funext hz⟩
  have h := (hd hs).analyticSet_image (hf.comp hd)
  rwa [Set.image_comp,Set.image_preimage_eq s hs'] at h

variable {μ : Measure (Table E)} {X Y' : Table E → Y} {P : Table E → Prop}

theorem transfer_le (hP : ∀ᵐ ω ∂μ, P ω) (hX : Measurable X) (hY : Measurable Y')
    (hlaw : μ.map X = μ.map Y') {A B : Set (Table E)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ ω η, P ω → P η → X ω = Y' η → ω ∈ A → η ∈ B) : μ A ≤ μ B := by
  obtain ⟨N,hN,hNm,hNz⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hn : ∀ᵐ ω ∂μ, ω ∉ N := by simpa [ae_iff] using hNz
  have hg : ∀ ω, ω ∉ N → P ω := fun _ hx => by_contra fun he => hx (hN he)
  have hs : Disjoint (X '' (A ∩ Nᶜ)) (Y' '' (Bᶜ ∩ Nᶜ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨ω,⟨ha,ho⟩,rfl⟩ ⟨η,⟨hb,he⟩,eq⟩
    exact hb (h ω η (hg ω ho) (hg η he) eq.symm ha)
  obtain ⟨U,hu,hd,hm⟩ := (analytic_image (hA.inter hNm.compl) hX).measurablySeparable
    (analytic_image (hB.compl.inter hNm.compl) hY) hs
  calc
    μ A ≤ μ (X ⁻¹' U) := measure_mono_ae (hn.mono fun ω hw ha => hu ⟨ω,⟨ha,hw⟩,rfl⟩)
    _ = μ (Y' ⁻¹' U) := by rw [← Measure.map_apply hX hm,hlaw,Measure.map_apply hY hm]
    _ ≤ μ B := by
      apply measure_mono_ae
      filter_upwards [hn] with η he hy
      by_contra hnot
      exact Set.disjoint_left.mp hd ⟨η,⟨hnot,he⟩,rfl⟩ hy

theorem transfer_integral (hP : ∀ᵐ ω ∂μ, P ω) (hX : Measurable X) (hY : Measurable Y')
    (hlaw : μ.map X = μ.map Y') {f g : Table E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ ω η, P ω → P η → X ω = Y' η → f ω = g η) :
    (∫⁻ ω, f ω ∂μ) = ∫⁻ η, g η ∂μ := by
  have he : μ.map f = μ.map g := by
    ext s hs
    rw [Measure.map_apply hf hs,Measure.map_apply hg hs]
    exact le_antisymm (transfer_le hP hX hY hlaw (hf hs) (hg hs)
      (fun ω η ho he eq => by simp only [mem_preimage,h ω η ho he eq,imp_self]))
      (transfer_le hP hY hX hlaw.symm (hg hs) (hf hs)
      (fun η ω he ho eq => by simp only [mem_preimage,h ω η ho he eq.symm,imp_self]))
  calc
    _ = ∫⁻ x, id x ∂(μ.map f) := (lintegral_map measurable_id hf).symm
    _ = ∫⁻ x, id x ∂(μ.map g) := by rw [he]
    _ = _ := lintegral_map measurable_id hg

#print axioms decode_meas
#print axioms decode_surj
#print axioms analytic_image
#print axioms transfer_le
#print axioms transfer_integral
end Paper3.PoissonTransfer
end
