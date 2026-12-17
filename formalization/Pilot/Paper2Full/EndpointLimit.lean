import Pilot.Paper2Full.WordLimit

/-! Subsequence selection with a comparison law allowed to vanish on some
edges. The endpoint dimer law has zeros, so positivity is only transferred
along edges of its support. -/
open Filter Topology Real Finset
noncomputable section
namespace Paper2.Lattice
variable {r : ℕ}

theorem supported_limit {s : ℝ}
    (v : Edge r → ℝ) (hv : matching Prod.fst arrive v) (hv1 : ∑ e, v e = 1)
    (hv0 : ∀ e, 0 ≤ v e) (hx : ∀ i, avg v (features i) = desired s i)
    (m : ℕ → Word (r+1) → ℝ) (p : ℕ → Word (r+1) → Bool → ℝ)
    (hm0 : ∀ n w, 0 ≤ m n w) (hm : ∀ n, ∑ w, m n w = 1)
    (h0 : ∀ n w b, 0 < p n w b) (hs : ∀ n w, p n w false + p n w true = 1)
    (hb : ∀ n, matching Prod.fst arrive (edgeWeight (m n) (p n)))
    (hlog : ∀ n, rowLog (p n))
    (hmean : Tendsto (fun n => ∑ w, m n w * obs w) atTop (𝓝 0))
    (hlag : Tendsto (fun n => lag (m n) (p n) 1) atTop (𝓝 (-s/2)))
    (htail : ∀ k ≥ 2, Tendsto (fun n => lag (m n) (p n) k) atTop (𝓝 0)) :
    ∃ (M : Word (r+1) → ℝ) (P : Word (r+1) → Bool → ℝ),
      (∀ w, 0 ≤ M w) ∧ (∑ w, M w = 1) ∧ (∀ w b, 0 ≤ P w b) ∧
      (∀ w, P w false + P w true = 1) ∧ matching Prod.fst arrive (edgeWeight M P) ∧
      lag M P 1 = -s/2 ∧ (∀ k ≥ 2, lag M P k = 0) ∧
      ∀ e : Edge r, 0 < v e → 0 < P e.1 e.2 := by
  obtain ⟨M,P,φ,hφ,hM,hP⟩ := chain_subseq m p hm0 hm h0 hs
  have htp := hφ.tendsto_atTop
  have hM1 : ∑ w, M w = 1 := by
    have h := tendsto_finset_sum univ (fun w _ => hM w)
    simp only [hm] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hPs (w) : P w false + P w true = 1 := by
    have h := (hP w false).add (hP w true)
    simp only [hs] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hlim : ∀ i, avg (edgeWeight M P) (features i) = avg v (features i) := by
    intro i
    rw [hx]
    exact tendsto_nhds_unique (edge_avg_limit (p := p ∘ φ) (m := m ∘ φ) hP hM (features i))
      ((desired_limit hs hb hmean hlag htail i).comp htp)
  have h1 : lag M P 1 = -s/2 := tendsto_nhds_unique
    (lag_limit (p := p ∘ φ) (m := m ∘ φ) hP hM 1) (hlag.comp htp)
  have hbal := matching_limit (p := p ∘ φ) (m := m ∘ φ) hP hM (fun n => hb (φ n))
  refine ⟨M,P,fun w => ge_of_tendsto (hM w) (Eventually.of_forall fun n => hm0 (φ n) w),
    hM1,fun w b => ge_of_tendsto (hP w b) (Eventually.of_forall fun n => (h0 (φ n) w b).le),
    hPs,hbal,h1,?_,?_⟩
  · intro k hk
    exact tendsto_nhds_unique (lag_limit (p := p ∘ φ) (m := m ∘ φ) hP hM k)
      ((htail k hk).comp htp)
  · exact transition_positive (p := p ∘ φ) (P := P) (fun n => h0 (φ n))
      (fun n => hs (φ n)) (fun n => hlog (φ n)) hP hbal (edge_one hPs hM1) hv hv1 hv0 hlim

theorem endpoint_bond_nn (phase a b : Bool) : 0 ≤ bond 1 phase a b := by
  cases phase <;> cases a <;> cases b <;> norm_num [bond,spin]

theorem endpoint_weight_nn (q : Bool) (w : Word (r+1)) : 0 ≤ weight 1 r q w := by
  induction r generalizing q with
  | zero => norm_num [weight]
  | succ r ih =>
    rw [weight]
    exact mul_nonneg (ih _ _) (endpoint_bond_nn _ _ _)

theorem endpoint_mixed_nn (e : Edge r) : 0 ≤ mixed 1 e :=
  div_nonneg (add_nonneg (endpoint_weight_nn _ _) (endpoint_weight_nn _ _)) (by norm_num)

theorem endpoint_limit
    (m : ℕ → Word (r+1) → ℝ) (p : ℕ → Word (r+1) → Bool → ℝ)
    (hm0 : ∀ n w, 0 ≤ m n w) (hm : ∀ n, ∑ w, m n w = 1)
    (h0 : ∀ n w b, 0 < p n w b) (hs : ∀ n w, p n w false + p n w true = 1)
    (hb : ∀ n, matching Prod.fst arrive (edgeWeight (m n) (p n)))
    (hlog : ∀ n, rowLog (p n))
    (hmean : Tendsto (fun n => ∑ w, m n w * obs w) atTop (𝓝 0))
    (hlag : Tendsto (fun n => lag (m n) (p n) 1) atTop (𝓝 (-1/2)))
    (htail : ∀ k ≥ 2, Tendsto (fun n => lag (m n) (p n) k) atTop (𝓝 0)) :
    ∃ (M : Word (r+1) → ℝ) (P : Word (r+1) → Bool → ℝ),
      (∀ w, 0 ≤ M w) ∧ (∑ w, M w = 1) ∧ (∀ w b, 0 ≤ P w b) ∧
      (∀ w, P w false + P w true = 1) ∧ matching Prod.fst arrive (edgeWeight M P) ∧
      lag M P 1 = -1/2 ∧ (∀ k ≥ 2, lag M P k = 0) ∧
      ∀ e : Edge r, 0 < mixed 1 e → 0 < P e.1 e.2 := by
  exact supported_limit (s := 1) (mixed 1) (mixed_matching 1) (mixed_one 1)
    endpoint_mixed_nn (mixed_desired 1) m p hm0 hm h0 hs hb hlog hmean hlag htail

theorem step_mass_positive {M : Word (r+1) → ℝ} {P : Word (r+1) → Bool → ℝ}
    (hM : ∀ w, 0 ≤ M w) (hP : ∀ w b, 0 ≤ P w b)
    (hs : ∀ w, P w false + P w true = 1)
    (hb : matching Prod.fst arrive (edgeWeight M P)) {w : Word (r+1)} {b : Bool}
    (hw : 0 < M w) (hp : 0 < P w b) : 0 < M (advance w b) := by
  classical
  let y := advance w b
  let g := fun u : Word (r+1) => if u = y then (1:ℝ) else 0
  have hf : avg (edgeWeight M P) (g ∘ Prod.fst) = M y := by
    unfold avg
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,Function.comp_apply,edgeWeight]
    have h (x : Word (r+1)) :
        M x * P x true * g x + M x * P x false * g x = M x * g x := by
      rw [← add_mul,← mul_add,add_comm,hs x,mul_one]
    simp_rw [h]
    simp [g]
  have hi : 0 < avg (edgeWeight M P) (g ∘ arrive) := by
    unfold avg
    refine sum_pos' (fun e _ => mul_nonneg (mul_nonneg (hM _) (hP _ _)) ?_) ?_
    · simp only [Function.comp_apply,g]
      split <;> norm_num
    · refine ⟨(w,b),mem_univ _,?_⟩
      simpa [Function.comp_apply,g,arrive,y,edgeWeight] using mul_pos hw hp
  have he : avg (edgeWeight M P) (g ∘ Prod.fst) = avg (edgeWeight M P) (g ∘ arrive) := hb g
  rw [← he,hf] at hi
  exact hi

theorem independent_limit_impossible {s : ℝ} (hs : 0 < s) {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 (-s/2)))
    (hi : ∀ᶠ n in atTop, a n * a n = b n) : False := by
  have he := tendsto_nhds_unique_of_eventuallyEq (ha.mul ha) hb hi
  linarith

theorem pair_eventual_positive {I : Type} [Fintype I] (m : ℕ → ℝ) (K : ℕ → I → ℝ)
    (k : I → ℝ) (hm : Tendsto m atTop (𝓝 0))
    (hK : ∀ i, Tendsto (fun n => K n i) atTop (𝓝 (k i))) (hk : ∀ i, |k i| ≤ 1/2) :
    ∀ᶠ n in atTop, ∀ i : I, ∀ a b : Bool,
      0 < (1 + (spin a + spin b) * m n + spin a * spin b * K n i) / 4 := by
  apply eventually_all.mpr
  intro i
  have hm' : ∀ᶠ n in atTop, m n ∈ Set.Ioo (-(1/16):ℝ) (1/16) :=
    hm.eventually (isOpen_Ioo.mem_nhds (by constructor <;> norm_num))
  have hk' : ∀ᶠ n in atTop, K n i ∈ Set.Ioo (-(3/4):ℝ) (3/4) := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hk i)
    exact (hK i).eventually (isOpen_Ioo.mem_nhds (by constructor <;> linarith))
  filter_upwards [hm',hk'] with n h1 h2
  rcases h1 with ⟨h1,h2'⟩
  rcases h2 with ⟨h3,h4⟩
  intro a b
  cases a <;> cases b <;> norm_num [spin] <;> linarith

#print axioms supported_limit
#print axioms endpoint_bond_nn
#print axioms endpoint_weight_nn
#print axioms endpoint_mixed_nn
#print axioms endpoint_limit
#print axioms step_mass_positive
#print axioms independent_limit_impossible
#print axioms pair_eventual_positive
end Paper2.Lattice
end
