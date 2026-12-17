import Pilot.Paper2Full.SaturationProbe

/-! Finite projections of the orbit are compact. Equality of all finite
projections with those of possibly different copies forces one common copy. -/
open TopologicalSpace Set Matrix Filter Metric MeasureTheory Paper2.Period
open scoped Topology
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 1700000
variable {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}
  {X Y : Set (Fin d → ℝ)} {p q : Fin d → ℝ} {r : ℝ}

theorem probe_insert (p x : Fin d → ℝ) (X : Set (Fin d → ℝ)) :
    probe (insert x X) p = min (dist p x) (probe X p) := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · rcases probe_lt.mp h with h1 | ⟨y,hy,hy'⟩
    · exact (not_lt_of_ge (min_le_of_right_le probe_le)) h1
    rcases hy with rfl | hy
    · exact (not_lt_of_ge (min_le_left _ _)) hy'
    · exact (not_lt_of_ge (min_le_of_right_le (probe_le_dist hy))) hy'
  · rcases min_lt_iff.mp h with h1 | h1
    · exact (not_le.mpr h1) (probe_le_dist (mem_insert _ _))
    rcases probe_lt.mp h1 with h2 | ⟨y,hy,hy'⟩
    · exact (not_le.mpr h2) probe_le
    · exact (not_le.mpr hy') (probe_le_dist (mem_insert_of_mem _ hy))

theorem probe_finite_continuous {T ι : Type} [TopologicalSpace T]
    (f : T → ι → Fin d → ℝ) (hf : ∀ i, Continuous (fun z => f z i))
    (p : Fin d → ℝ) (s : Finset ι) :
    Continuous (fun z => probe (f z '' (s : Set ι)) p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.coe_empty,image_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp only [Finset.coe_insert,image_insert_eq,probe_insert]
    exact (continuous_const.dist (hf a)).min ih

theorem probe_orbit (hv : generic V) (p : Fin d → ℝ) :
    ContinuousOn (fun z => probe (orbitAt V z) p) (params d) := by
  let f := fun z : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) => fun a => z.1 *ᵥ point V z.2 a
  have hf : ∀ a, Continuous (fun z => f z a) := fun a =>
    continuous_fst.matrix_mulVec ((continuous_point a).comp
      (continuous_const.prodMk continuous_snd))
  let r := dist p 0 + 1
  obtain ⟨s,hs⟩ := orbit_finite_labels hv (isCompact_closedBall 0 r)
  refine (probe_finite_continuous f hf p s).continuousOn.congr ?_
  intro z hz
  apply probe_local (le_refl r)
  rw [orbit_image]
  change Set.range (f z) ∩ _ = f z '' (s : Set _) ∩ _
  ext x
  constructor
  · rintro ⟨⟨a,rfl⟩,hx⟩
    exact ⟨⟨a,hs z hz a hx,rfl⟩,hx⟩
  · rintro ⟨⟨a,_,rfl⟩,hx⟩
    exact ⟨⟨a,rfl⟩,hx⟩

theorem supported_closed [Nonempty (Fin d)] (hv : generic V) (hx : supported V X) :
    IsClosed X := by
  obtain ⟨_,_,H⟩ := packing hv
  apply isClosed_of_closure_subset
  intro x hx'
  obtain ⟨n,hn⟩ := (radius_top.eventually (eventually_gt_atTop (dist x 0))).exists
  have he : x ∈ closure (X ∩ cube d n) := by
    apply closure_mono (Set.inter_subset_inter_right X ball_subset_closedBall)
    rw [inter_comm]
    exact isOpen_ball.inter_closure ⟨mem_ball.mpr hn,hx'⟩
  rw [(H X hx n).1.isClosed.closure_eq] at he
  exact he.1

theorem probe_zero (hx : IsClosed X) (p : Fin d → ℝ) : probe X p ≤ 0 ↔ p ∈ X := by
  constructor
  · intro h
    rw [← hx.closure_eq,Metric.mem_closure_iff]
    intro ε hε
    have hm : probe X p < min 1 ε := h.trans_lt (lt_min zero_lt_one hε)
    rcases probe_lt.mp hm with h1 | ⟨x,hx,hx'⟩
    · exact False.elim ((not_le.mpr h1) (min_le_left _ _))
    · exact ⟨x,hx,hx'.trans_le (min_le_right _ _)⟩
  · intro h
    simpa only [dist_self] using probe_le_dist (p:=p) h

def proj (s : Finset ℕ) (X : Set (Fin d → ℝ)) : ↥s → ℝ :=
  fun i => probe X (denseSeq (Fin d → ℝ) i)

def orbitProj (V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ) (s : Finset ℕ) :=
  (fun z => proj s (orbitAt V z)) '' params d

theorem orbitProj_compact (hv : generic V) (s : Finset ℕ) : IsCompact (orbitProj V s) := by
  refine (params_compact d).image_of_continuousOn ?_
  exact continuousOn_pi.mpr fun i => probe_orbit hv _

theorem all_projections [Nonempty (Fin d)] (hv : generic V) (hx : supported V X)
    (h : ∀ s : Finset ℕ, proj s X ∈ orbitProj V s) :
    ∃ z ∈ params d, X = orbitAt V z := by
  let K := ↥(params d)
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp (params_compact d)
  let t := fun i : ℕ => {z : K | probe (orbitAt V z.val) (denseSeq _ i) = probe X (denseSeq _ i)}
  have ht : ∀ i, IsClosed (t i) := fun i => isClosed_eq
    (continuousOn_iff_continuous_restrict.mp (probe_orbit hv (denseSeq _ i))) continuous_const
  have hs : ∀ s : Finset ℕ, ((univ : Set K) ∩ ⋂ i ∈ s, t i).Nonempty := by
    intro s
    obtain ⟨z,hz,he⟩ := h s
    refine ⟨⟨z,hz⟩,mem_univ _,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
    exact congrFun he ⟨i,hi⟩
  obtain ⟨z,_,hz⟩ := isCompact_univ.inter_iInter_nonempty t ht hs
  have he : probe (orbitAt V z.val) = probe X := by
    apply (denseRange_denseSeq (Fin d → ℝ)).equalizer (continuous_probe _) (continuous_probe _)
    funext i
    exact mem_iInter.mp hz i
  have hy : IsClosed (orbitAt V z.val) := supported_closed hv (copy_supported V z.property.1 _)
  refine ⟨z.val,z.property,?_⟩
  ext x
  rw [← probe_zero (supported_closed hv hx),← probe_zero hy,he]

#print axioms probe_insert
#print axioms probe_finite_continuous
#print axioms probe_orbit
#print axioms supported_closed
#print axioms probe_zero
#print axioms orbitProj_compact
#print axioms all_projections
end Paper2.Saturation
end
