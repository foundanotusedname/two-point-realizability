import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

/-! Real linear combinations of the orbit and of its Fourier monomials.
Equality on the Gram entries gives an isometry for every finite combination,
then completeness gives the random variable paired with a spectral limit. -/
open Set Filter
open scoped InnerProductSpace Topology
noncomputable section
namespace Paper1Phase.Spectral
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def graphSpan (x : ℕ → E) (y : ℕ → F) : Submodule ℝ (E × F) :=
  Submodule.span ℝ (Set.range fun n => (x n, y n))

variable {x : ℕ → E} {y : ℕ → F}

theorem orbit_mem (x : ℕ → E) (y : ℕ → F) (n : ℕ) : (x n, y n) ∈ graphSpan x y :=
  Submodule.subset_span ⟨n,rfl⟩

theorem pair_against {u : E} {v : F}
    (h : ∀ j, ⟪x j,u⟫_ℝ = ⟪y j,v⟫_ℝ)
    {p : E × F} (hp : p ∈ graphSpan x y) : ⟪p.1,u⟫_ℝ = ⟪p.2,v⟫_ℝ := by
  unfold graphSpan at hp
  induction hp using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨n,rfl⟩ := ha
    exact h n
  | zero => simp
  | add a b _ _ ha hb => simp only [Prod.fst_add, Prod.snd_add, inner_add_left, ha, hb]
  | smul c a _ ha => simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, ha]

theorem graph_inner (h : ∀ i j, ⟪x i,x j⟫_ℝ = ⟪y i,y j⟫_ℝ)
    {p q : E × F} (hp : p ∈ graphSpan x y) (hq : q ∈ graphSpan x y) :
    ⟪p.1,q.1⟫_ℝ = ⟪p.2,q.2⟫_ℝ := by
  apply pair_against _ hp
  intro i
  exact (real_inner_comm q.1 (x i)).trans
    ((pair_against (fun j => h j i) hq).trans (real_inner_comm q.2 (y i)).symm)

theorem graph_norm (h : ∀ i j, ⟪x i,x j⟫_ℝ = ⟪y i,y j⟫_ℝ)
    {p : E × F} (hp : p ∈ graphSpan x y) : ‖p.1‖ = ‖p.2‖ := by
  have he := graph_inner h hp hp
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg p.1,norm_nonneg p.2]

theorem graph_dist (h : ∀ i j, ⟪x i,x j⟫_ℝ = ⟪y i,y j⟫_ℝ)
    {p q : E × F} (hp : p ∈ graphSpan x y) (hq : q ∈ graphSpan x y) :
    dist p.1 q.1 = dist p.2 q.2 := by
  rw [dist_eq_norm,dist_eq_norm]
  exact graph_norm h ((graphSpan x y).sub_mem hp hq)

theorem graph_complete [CompleteSpace E]
    (h : ∀ i j, ⟪x i,x j⟫_ℝ = ⟪y i,y j⟫_ℝ)
    {u : ℕ → E} {v : ℕ → F} {g : F}
    (hp : ∀ n, (u n,v n) ∈ graphSpan x y) (hv : Tendsto v atTop (𝓝 g)) :
    ∃ f : E, Tendsto u atTop (𝓝 f) ∧ ‖f‖ = ‖g‖ := by
  have hu : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq ε hε
    refine ⟨N,fun i hi j hj => ?_⟩
    change dist (u i,v i).1 (u j,v j).1 < ε
    rw [graph_dist h (hp i) (hp j)]
    exact hN i hi j hj
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨f,hf,tendsto_nhds_unique hf.norm ?_⟩
  exact hv.norm.congr' (Eventually.of_forall fun n => (graph_norm h (hp n)).symm)

theorem graph_shift {U : E →L[ℝ] E} {V : F →L[ℝ] F}
    (hx : ∀ n, U (x n) = x (n+1)) (hy : ∀ n, V (y n) = y (n+1))
    {p : E × F} (hp : p ∈ graphSpan x y) : (U p.1,V p.2) ∈ graphSpan x y := by
  unfold graphSpan at hp
  induction hp using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨n,rfl⟩ := ha
    change (U (x n),V (y n)) ∈ graphSpan x y
    rw [hx,hy]
    exact orbit_mem x y _
  | zero =>
    change (U 0,V 0) ∈ graphSpan x y
    rw [map_zero,map_zero]
    exact (graphSpan x y).zero_mem
  | add a b _ _ ha hb =>
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    exact (graphSpan x y).add_mem ha hb
  | smul c a _ ha =>
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul]
    exact (graphSpan x y).smul_mem c ha

#print axioms orbit_mem
#print axioms pair_against
#print axioms graph_inner
#print axioms graph_norm
#print axioms graph_dist
#print axioms graph_complete
#print axioms graph_shift
end Paper1Phase.Spectral
end
