import Pilot.Paper2Full.PeriodDense

/-!
# A countable system inducing the vague topology

The majorant is included among the chosen coordinates. Its convergence
bounds the error of replacing an arbitrary positive kernel by a member of
the dense system, even along a general neighbourhood filter.
-/

open Set Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2500000

abbrev CoordinateIndex := ℕ ⊕ (ℕ × ℕ)
abbrev CompactCube (I : Type) := I → Set.Icc (0 : ℝ) 1

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
  [SecondCountableTopology E] [ProperSpace E]

theorem inducing_coordinates (L : X → (E → ℝ) → ℝ)
    (hc : ∀ f, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) → Continuous (fun x => L x f))
    (hn : ∀ f, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) → ∀ x, 0 ≤ L x f)
    (hlim : ∀ (x : X) (t : Filter X),
      (∀ f, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
        Tendsto (fun z => L z f) t (𝓝 (L x f))) → t ≤ 𝓝 x)
    (hb : ∀ f g h : E → ℝ, Continuous f → HasCompactSupport f →
      Continuous g → HasCompactSupport g → Continuous h → HasCompactSupport h →
      ∀ δ : ℝ, 0 < δ → (∀ y, |f y - g y| ≤ h y * δ) → ∀ x, |L x f - L x g| ≤ L x h * δ) :
    ∃ (F : CoordinateIndex → E → ℝ) (e : X → CompactCube CoordinateIndex),
      (∀ i, Continuous (F i) ∧ HasCompactSupport (F i) ∧ ∀ y, 0 ≤ F i y) ∧
      (∀ x i, (e x i).val = Real.exp (-L x (F i))) ∧ Topology.IsInducing e := by
  classical
  obtain ⟨G,H,hG,hH,ha⟩ := covering_family (E := E) (fun f => ∀ y, 0 ≤ f y) (fun _ => le_rfl)
  let F : CoordinateIndex → E → ℝ := Sum.elim H (fun z => G z.1 z.2)
  have hF (i : CoordinateIndex) : Continuous (F i) ∧ HasCompactSupport (F i) ∧ ∀ y, 0 ≤ F i y := by
    rcases i with n | ⟨n,j⟩
    · exact hH n
    · exact hG n j
  let e (x : X) (i : CoordinateIndex) : Set.Icc (0 : ℝ) 1 :=
    ⟨Real.exp (-L x (F i)),(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (hn _ (hF i).1 (hF i).2.1 (hF i).2.2 x))⟩
  have he : Continuous e := continuous_pi fun i =>
    (hc _ (hF i).1 (hF i).2.1 (hF i).2.2).neg.rexp.subtype_mk _
  refine ⟨F,e,hF,fun _ _ => rfl,Topology.isInducing_iff_nhds.mpr ?_⟩
  intro x
  refine le_antisymm (tendsto_iff_comap.mp (he.tendsto x)) ?_
  let t := Filter.comap e (𝓝 (e x))
  have ht : Tendsto e t (𝓝 (e x)) := tendsto_iff_comap.mpr le_rfl
  have hi (i : CoordinateIndex) : Tendsto (fun z => L z (F i)) t (𝓝 (L x (F i))) := by
    have hev : Continuous (fun u : CompactCube CoordinateIndex => (u i).val) :=
      continuous_subtype_val.comp (continuous_apply i)
    have h : Tendsto (fun z => Real.exp (-L z (F i))) t (𝓝 (Real.exp (-L x (F i)))) :=
      (hev.tendsto (e x)).comp ht
    simpa only [Function.comp_def,Real.log_exp,neg_neg] using
      (((Real.continuousAt_log (Real.exp_pos (-L x (F i))).ne').tendsto.comp h).neg)
  apply hlim x t
  intro f hf hs hp
  obtain ⟨n,happrox⟩ := ha f hf hs hp
  have hM : Tendsto (fun z => L z (H n)) t (𝓝 (L x (H n))) := hi (.inl n)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := |L x (H n)| + 1
  have hC : 0 < C := by unfold C; positivity
  have hxc : L x (H n) < C := lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
  let δ := (ε / 3) / C
  have hd : 0 < δ := by unfold δ; positivity
  have heq : C * δ = ε / 3 := mul_div_cancel₀ _ hC.ne'
  obtain ⟨j,hj⟩ := happrox δ hd
  have hB := hb f (G n j) (H n) hf hs (hG n j).1 (hG n j).2.1
    (hH n).1 (hH n).2.1 δ hd hj
  have hq : Tendsto (fun z => L z (G n j)) t (𝓝 (L x (G n j))) := hi (.inr (n,j))
  filter_upwards [hM.eventually (gt_mem_nhds hxc),Metric.tendsto_nhds.mp hq (ε/3)
    (by positivity)] with z hz hclose
  change L z (H n) < C at hz
  rw [Real.dist_eq] at hclose ⊢
  have h1 := abs_le.mp ((hB x).trans (mul_le_mul_of_nonneg_right hxc.le hd.le))
  have h2 := abs_le.mp ((hB z).trans (mul_le_mul_of_nonneg_right hz.le hd.le))
  have h3 := abs_lt.mp hclose
  rw [abs_lt]
  rw [heq] at h1 h2
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

#print axioms inducing_coordinates

end Paper2.Period
