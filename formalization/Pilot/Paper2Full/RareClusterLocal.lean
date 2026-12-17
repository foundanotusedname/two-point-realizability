import Pilot.Paper2Full.RareClusterIndependence

/-! Passing independence from void events to observables depending only on
the unordered configuration in each of a family of disjoint Borel sets. -/
open MeasureTheory MeasurableSpace ProbabilityTheory Set
open Paper3.PoissonSweep Paper3.PoissonSample Paper3.PoissonSimple
open Paper3.PoissonVoid Paper3.PoissonBits Paper3.PoissonCode Paper3.PoissonTransfer
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Rare.Cox
set_option maxHeartbeats 250000
variable {E ι Y : Type} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
variable [MeasurableSpace Y] {A : Set E} {D : ι → Set E}

omit [SecondCountableTopology E] in
theorem masked_closed (A : Set E) (ω : Table E)
    (hω : ∀ B : Set E, Bornology.IsBounded B → counting ω B < ∞) :
    IsClosed (range (point ω) ∩ A) := by
  apply isClosed_of_closure_subset
  intro x hx
  have hf := finite_points Metric.isOpen_ball.measurableSet ω
    (hω (Metric.ball x 1) Metric.isBounded_ball)
  have h' : ((range (point ω) ∩ A) ∩ Metric.ball x 1).Finite :=
    hf.subset (fun _ h => ⟨h.1.1,h.2⟩)
  have hx' : x ∈ closure ((range (point ω) ∩ A) ∩ Metric.ball x 1) := by
    rw [mem_closure_iff]
    intro U hU hxu
    obtain ⟨y,⟨hy,hyb⟩,hyr⟩ := mem_closure_iff.mp hx (U ∩ Metric.ball x 1)
      (hU.inter Metric.isOpen_ball) ⟨hxu,Metric.mem_ball_self zero_lt_one⟩
    exact ⟨y,hy,hyr,hyb⟩
  rw [h'.isClosed.closure_eq] at hx'
  exact hx'.1

omit [MeasurableSpace E] [BorelSpace E] in
theorem mask_subset {ω η : Table E} (he : mask A ω = mask A η)
    (hc : IsClosed (range (point η) ∩ A)) : range (point ω) ∩ A ⊆ range (point η) ∩ A := by
  rintro _ ⟨⟨s,rfl⟩,hs⟩
  by_contra hn
  obtain ⟨i,hi,hsub⟩ := cell_basis hc.isOpen_compl (mem_compl hn)
  have hf : mask A η i = true := (mask_true A η i).mpr
    (fun t ht => hsub ht.2 ⟨⟨t,rfl⟩,ht.1⟩)
  rw [← he] at hf
  exact (mask_true A ω i).mp hf s ⟨hs,hi⟩

variable [Nonempty E] [ProperSpace E] {ν : Measure E} [SigmaFinite ν] [IsLocallyFiniteMeasure ν]

theorem ae_mask_event {G : Table E → Prop} (hg : ∀ᵐ ω ∂processLaw ν, G ω)
    (ha : MeasurableSet A) {S : Set (Table E)} (hs : MeasurableSet S)
    (h : ∀ ω η, G ω → G η → range (point ω) ∩ A = range (point η) ∩ A → ω ∈ S → η ∈ S) :
    ∃ U : Set (Idx E → Bool), MeasurableSet U ∧ S =ᵐ[processLaw ν] mask A ⁻¹' U := by
  have hc : ∀ᵐ ω ∂processLaw ν, IsClosed (range (point ω) ∩ A) :=
    (bounded_counts ν (Classical.arbitrary E)).mono (masked_closed A)
  obtain ⟨N,hN,hNm,hNz⟩ := exists_measurable_superset_of_null (ae_iff.mp (hg.and hc))
  have hn : ∀ᵐ ω ∂processLaw ν, ω ∉ N := by simpa [ae_iff] using hNz
  have good : ∀ ω, ω ∉ N → G ω ∧ IsClosed (range (point ω) ∩ A) :=
    fun _ hx => by_contra fun he => hx (hN he)
  have hd : Disjoint (mask A '' (S ∩ Nᶜ)) (mask A '' (Sᶜ ∩ Nᶜ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨ω,⟨hω,ho⟩,rfl⟩ ⟨η,⟨hη,he⟩,eq⟩
    have h1 := good ω ho
    have h2 := good η he
    have hu := Set.Subset.antisymm (mask_subset eq.symm h2.2) (mask_subset eq h1.2)
    exact hη (h ω η h1.1 h2.1 hu hω)
  obtain ⟨U,hu,hd',hm⟩ := (analytic_image (hs.inter hNm.compl) (mask_meas ha)).measurablySeparable
    (analytic_image (hs.compl.inter hNm.compl) (mask_meas ha)) hd
  refine ⟨U,hm,?_⟩
  filter_upwards [hn] with ω hw
  apply propext
  change ω ∈ S ↔ mask A ω ∈ U
  refine ⟨fun hω => hu ⟨ω,⟨hω,hw⟩,rfl⟩,fun hy => ?_⟩
  by_contra hω
  exact Set.disjoint_left.mp hd' ⟨ω,⟨hω,hw⟩,rfl⟩ hy

theorem local_independence (ν : Measure E) [SigmaFinite ν] [IsLocallyFiniteMeasure ν]
    {G : Table E → Prop} (hg : ∀ᵐ ω ∂processLaw ν, G ω)
    (hD : ∀ i, MeasurableSet (D i)) (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (F : ι → Table E → Y) (hf : ∀ i, Measurable (F i))
    (h : ∀ i ω η, G ω → G η → range (point ω) ∩ D i = range (point η) ∩ D i → F i ω = F i η) :
    iIndepFun F (processLaw ν) := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s f hs
  have hex (i : ι) : ∃ U : Set (Idx E → Bool), MeasurableSet U ∧
      (i ∈ s → F i ⁻¹' f i =ᵐ[processLaw ν] mask (D i) ⁻¹' U) := by
    by_cases hi : i ∈ s
    · obtain ⟨U,hm,hu⟩ := ae_mask_event hg (hD i) (hf i (hs i hi)) (by
        intro ω η ho he eq
        simp only [mem_preimage,h i ω η ho he eq,imp_self])
      exact ⟨U,hm,fun _ => hu⟩
    · exact ⟨∅,MeasurableSet.empty,by simp [hi]⟩
  choose U hm he using hex
  have hs' : (⋂ i ∈ s, F i ⁻¹' f i) =ᵐ[processLaw ν] ⋂ i ∈ s, mask (D i) ⁻¹' U i := by
    have hh : ∀ᵐ ω ∂processLaw ν, ∀ i : s, (F i ⁻¹' f i) ω = (mask (D i) ⁻¹' U i) ω :=
      ae_all_iff.mpr fun i => he i i.property
    filter_upwards [hh] with ω hω
    apply propext
    change (ω ∈ ⋂ i ∈ s, F i ⁻¹' f i) ↔ (ω ∈ ⋂ i ∈ s, mask (D i) ⁻¹' U i)
    simp only [mem_iInter]
    exact forall_congr' fun i => forall_congr' fun hi => Iff.of_eq (hω ⟨i,hi⟩)
  rw [measure_congr hs',(masks_independent ν hD hd).measure_inter_preimage_eq_mul s
    (sets:=U) (fun i _ => hm i)]
  exact Finset.prod_congr rfl fun i hi => (measure_congr (he i hi)).symm

#print axioms masked_closed
#print axioms mask_subset
#print axioms ae_mask_event
#print axioms local_independence
end Paper2.Rare.Cox
end
