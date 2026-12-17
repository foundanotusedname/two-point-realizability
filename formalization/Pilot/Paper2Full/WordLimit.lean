import Pilot.Paper2Full.LatticeLimit

/-! Limits on the binary word graph.  The coefficient vectors need not be
bounded.  Once the limiting transitions are positive, the logarithms converge
in the closed space of fields, pair potentials, constants and coboundaries. -/
open Filter Topology Real Finset
noncomputable section
namespace Paper2.Lattice
set_option maxHeartbeats 800000
variable {r : ℕ}

abbrev Edge (r : ℕ) := Word (r+1) × Bool
abbrev arrive (e : Edge r) : Word (r+1) := advance e.1 e.2

def features (i : Option (Fin (r+1))) (e : Edge r) : ℝ :=
  match i with
  | none => spin e.2
  | some j => spin (e.1 j) * spin e.2

def logSpace (r : ℕ) : Submodule ℝ (Edge r → ℝ) where
  carrier := {f | ∃ (c : ℝ) (θ : Option (Fin (r+1)) → ℝ) (g : Word (r+1) → ℝ),
      ∀ e, f e = potential Prod.fst arrive features c θ g e}
  zero_mem' := by
    refine ⟨0,0,0,?_⟩
    intro e
    simp [potential]
  add_mem' := by
    rintro f k ⟨c,θ,g,hf⟩ ⟨d,η,h,hk⟩
    refine ⟨c+d,θ+η,g+h,?_⟩
    intro e
    simp only [Pi.add_apply,hf,hk,potential,add_mul,sum_add_distrib]
    ring
  smul_mem' := by
    rintro a f ⟨c,θ,g,hf⟩
    refine ⟨a*c,a • θ,a • g,?_⟩
    intro e
    simp only [Pi.smul_apply,smul_eq_mul,hf,potential,mul_add,mul_sum,mul_sub,mul_assoc]

theorem rowLog_iff_logSpace (p : Word (r+1) → Bool → ℝ) :
    rowLog p ↔ (fun e : Edge r => log (p e.1 e.2)) ∈ logSpace r := by
  constructor
  · rintro ⟨c,h,J,g,H⟩
    refine ⟨c,(fun i => Option.elim i h J),g,?_⟩
    rintro ⟨w,b⟩
    simp [H,potential,field,Fintype.sum_option,features,arrive,Option.elim,sum_mul,
      mul_assoc,add_mul]
    ring
  · rintro ⟨c,θ,g,H⟩
    refine ⟨c,θ none,fun i => θ (some i),g,?_⟩
    intro w b
    specialize H (w,b)
    simp [potential,field,Fintype.sum_option,features,arrive,sum_mul,
      mul_assoc,add_mul] at H ⊢
    linarith

theorem rowLog_limit (p : ℕ → Word (r+1) → Bool → ℝ) (P : Word (r+1) → Bool → ℝ)
    (h : ∀ n, rowLog (p n)) (hp : ∀ w b, 0 < P w b)
    (ht : ∀ w b, Tendsto (fun n => p n w b) atTop (𝓝 (P w b))) : rowLog P := by
  apply (rowLog_iff_logSpace P).mpr
  exact (logSpace r).closed_of_finiteDimensional.mem_of_tendsto
    (f := fun n (e : Edge r) => log (p n e.1 e.2))
    (tendsto_pi_nhds.mpr fun e => (ht e.1 e.2).log (hp _ _).ne')
    (Eventually.of_forall fun n => (rowLog_iff_logSpace _).mp (h n))

def edgeWeight (m : Word (r+1) → ℝ) (p : Word (r+1) → Bool → ℝ) (e : Edge r) :=
  m e.1 * p e.1 e.2

def spinTest (m : Word (r+1) → ℝ) : (Word (r+1) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ w, m w * obs w * f w
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro a f
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun w _ => by ring

def lag (m : Word (r+1) → ℝ) (p : Word (r+1) → Bool → ℝ) (k : ℕ) :=
  spinTest m ((step p)^[k] obs)

theorem spinTest_obs {m : Word (r+1) → ℝ} (h : ∑ w, m w = 1) : spinTest m obs = 1 := by
  change (∑ w, m w * obs w * obs w) = 1
  refine Eq.trans (sum_congr rfl ?_) h
  intro w _
  unfold obs spin
  split <;> ring

theorem iterate_limit {p : ℕ → Word (r+1) → Bool → ℝ} {P : Word (r+1) → Bool → ℝ}
    (ht : ∀ w b, Tendsto (fun n => p n w b) atTop (𝓝 (P w b))) (k : ℕ) (w : Word (r+1)) :
    Tendsto (fun n => ((step (p n))^[k] obs) w) atTop (𝓝 (((step P)^[k] obs) w)) := by
  induction k generalizing w with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact ((ht w false).mul (ih (advance w false))).add ((ht w true).mul (ih (advance w true)))

theorem lag_limit {p : ℕ → Word (r+1) → Bool → ℝ} {P : Word (r+1) → Bool → ℝ}
    {m : ℕ → Word (r+1) → ℝ} {M : Word (r+1) → ℝ}
    (ht : ∀ w b, Tendsto (fun n => p n w b) atTop (𝓝 (P w b)))
    (hm : ∀ w, Tendsto (fun n => m n w) atTop (𝓝 (M w))) (k : ℕ) :
    Tendsto (fun n => lag (m n) (p n) k) atTop (𝓝 (lag M P k)) := by
  simp only [lag,spinTest,LinearMap.coe_mk,AddHom.coe_mk]
  exact tendsto_finset_sum _ fun w _ => ((hm w).mul_const _).mul (iterate_limit ht k w)


theorem transition_positive {p : ℕ → Word (r+1) → Bool → ℝ} {P : Word (r+1) → Bool → ℝ}
    {M : Word (r+1) → ℝ} {v : Edge r → ℝ}
    (h0 : ∀ n w b, 0 < p n w b) (hs : ∀ n w, p n w false + p n w true = 1)
    (hlog : ∀ n, rowLog (p n))
    (ht : ∀ w b, Tendsto (fun n => p n w b) atTop (𝓝 (P w b)))
    (hw : matching Prod.fst arrive (edgeWeight M P)) (hw1 : ∑ e, edgeWeight M P e = 1)
    (hv : matching Prod.fst arrive v) (hv1 : ∑ e, v e = 1) (hv0 : ∀ e, 0 ≤ v e)
    (hx : ∀ i, avg (edgeWeight M P) (features i) = avg v (features i))
    (e : Edge r) (he : 0 < v e) : 0 < P e.1 e.2 := by
  refine gibbs_limit_support (p := fun n (e : Edge r) => p n e.1 e.2)
    (P := fun e => P e.1 e.2) (mass := M) (fun n e => h0 n e.1 e.2) ?_
    (fun e => ht _ _) ?_ hw hv hw1 hv1 (fun _ => rfl) hv0 hx e he
  · rintro n ⟨w,b⟩
    have hf := h0 n w false
    have hg := h0 n w true
    cases b <;> dsimp <;> linarith [hs n w]
  · exact fun n => (rowLog_iff_logSpace _).mp (hlog n)

/-- A full-support comparison edge law need not itself be Markov. -/
theorem comparison_obstruction {p : ℕ → Word (r+1) → Bool → ℝ} {P : Word (r+1) → Bool → ℝ}
    {M : Word (r+1) → ℝ} {v : Edge r → ℝ}
    (h0 : ∀ n w b, 0 < p n w b) (hs : ∀ n w, p n w false + p n w true = 1)
    (hlog : ∀ n, rowLog (p n))
    (ht : ∀ w b, Tendsto (fun n => p n w b) atTop (𝓝 (P w b)))
    (hM : ∑ w, M w = 1)
    (hw : matching Prod.fst arrive (edgeWeight M P)) (hw1 : ∑ e, edgeWeight M P e = 1)
    (hv : matching Prod.fst arrive v) (hv1 : ∑ e, v e = 1) (hv0 : ∀ e, 0 < v e)
    (hx : ∀ i, avg (edgeWeight M P) (features i) = avg v (features i))
    (hone : lag M P 1 ≠ 0) : ∃ k ≥ 2, lag M P k ≠ 0 := by
  have hpos : ∀ w b, 0 < P w b := fun w b =>
    transition_positive h0 hs hlog ht hw hw1 hv hv1 (fun e => (hv0 e).le) hx (w,b) (hv0 _)
  have hsum (w) : P w false + P w true = 1 := by
    have H := (ht w false).add (ht w true)
    simp only [hs] at H
    exact tendsto_nhds_unique H tendsto_const_nhds
  exact word_obstruction P hpos hsum (rowLog_limit p P hlog hpos ht)
    (spinTest M) (spinTest_obs hM) hone


theorem edge_avg (m : Word (r+1) → ℝ) (p : Word (r+1) → Bool → ℝ) (f : Edge r → ℝ) :
    avg (edgeWeight m p) f =
      ∑ w, m w * (p w false * f (w,false) + p w true * f (w,true)) := by
  unfold avg edgeWeight
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  rw [Fintype.sum_bool]
  dsimp
  ring

theorem source_avg (m : Word (r+1) → ℝ) {p : Word (r+1) → Bool → ℝ}
    (hs : ∀ w, p w false + p w true = 1) (g : Word (r+1) → ℝ) :
    avg (edgeWeight m p) (g ∘ Prod.fst) = ∑ w, m w * g w := by
  rw [edge_avg]
  simp only [Function.comp_apply, ← add_mul, hs, one_mul]

theorem edge_one {m : Word (r+1) → ℝ} {p : Word (r+1) → Bool → ℝ}
    (hs : ∀ w, p w false + p w true = 1) (hm : ∑ w, m w = 1) :
    ∑ e, edgeWeight m p e = 1 := by
  simpa [avg,Function.comp_def,hm] using source_avg m hs (fun _ => 1)

theorem last_advance (w : Word (r+1)) (b : Bool) : obs (advance w b) = spin b := by
  unfold obs advance back
  rw [Fin.snoc_last]

theorem mean_feature {m : Word (r+1) → ℝ} {p : Word (r+1) → Bool → ℝ}
    (hs : ∀ w, p w false + p w true = 1) (hb : matching Prod.fst arrive (edgeWeight m p)) :
    avg (edgeWeight m p) (features none) = ∑ w, m w * obs w := by
  rw [← source_avg m hs, hb]
  congr 1
  ext e
  exact (last_advance _ _).symm

theorem coordinate_lag {m : Word (r+1) → ℝ} {p : Word (r+1) → Bool → ℝ}
    (hs : ∀ w, p w false + p w true = 1) (hb : matching Prod.fst arrive (edgeWeight m p))
    (i : Fin (r+1)) (k : ℕ) :
    (∑ w, m w * spin (w i) * ((step p)^[k] obs) w) = lag m p (r - i.val + k) := by
  induction i using Fin.reverseInduction generalizing k with
  | last => simp only [Fin.val_last,Nat.sub_self,zero_add]; rfl
  | cast i ih =>
    rw [show r - i.castSucc.val + k = r - i.succ.val + (k+1) by
      change r - i.val + k = r - (i.val + 1) + (k+1); omega, ← ih (k+1)]
    let g := fun w : Word (r+1) => spin (w i.castSucc) * ((step p)^[k] obs) w
    calc
      _ = avg (edgeWeight m p) (g ∘ Prod.fst) := by
        rw [source_avg m hs]
        simp only [g, mul_assoc]
      _ = _ := by
        rw [hb, edge_avg]
        apply sum_congr rfl
        intro w _
        have hc (b : Bool) : advance w b i.castSucc = w i.succ := by
          unfold advance back
          rw [Fin.snoc_castSucc]
          rfl
        rw [Function.iterate_succ_apply']
        simp only [g,Function.comp_apply,arrive,hc,step,binaryTransfer,LinearMap.coe_mk,
          AddHom.coe_mk]
        ring

theorem pair_feature {m : Word (r+1) → ℝ} {p : Word (r+1) → Bool → ℝ}
    (hs : ∀ w, p w false + p w true = 1) (hb : matching Prod.fst arrive (edgeWeight m p))
    (i : Fin (r+1)) :
    avg (edgeWeight m p) (features (some i)) = lag m p (r - i.val + 1) := by
  rw [edge_avg, ← coordinate_lag hs hb i 1]
  apply sum_congr rfl
  intro w _
  simp only [features,Function.iterate_one,step,binaryTransfer,LinearMap.coe_mk,
    AddHom.coe_mk,last_advance]
  ring

theorem edge_avg_limit {p : ℕ → Word (r+1) → Bool → ℝ} {P : Word (r+1) → Bool → ℝ}
    {m : ℕ → Word (r+1) → ℝ} {M : Word (r+1) → ℝ}
    (ht : ∀ w b, Tendsto (fun n => p n w b) atTop (𝓝 (P w b)))
    (hm : ∀ w, Tendsto (fun n => m n w) atTop (𝓝 (M w))) (f : Edge r → ℝ) :
    Tendsto (fun n => avg (edgeWeight (m n) (p n)) f) atTop (𝓝 (avg (edgeWeight M P) f)) := by
  unfold avg edgeWeight
  exact tendsto_finset_sum _ fun e _ => ((hm e.1).mul (ht e.1 e.2)).mul_const _

theorem matching_limit {p : ℕ → Word (r+1) → Bool → ℝ} {P : Word (r+1) → Bool → ℝ}
    {m : ℕ → Word (r+1) → ℝ} {M : Word (r+1) → ℝ}
    (ht : ∀ w b, Tendsto (fun n => p n w b) atTop (𝓝 (P w b)))
    (hm : ∀ w, Tendsto (fun n => m n w) atTop (𝓝 (M w)))
    (hb : ∀ n, matching Prod.fst arrive (edgeWeight (m n) (p n))) :
    matching Prod.fst arrive (edgeWeight M P) := by
  intro g
  exact tendsto_nhds_unique_of_eventuallyEq
    (edge_avg_limit ht hm (g ∘ Prod.fst)) (edge_avg_limit ht hm (g ∘ arrive))
    (Eventually.of_forall fun n => hb n g)


theorem stochastic_upper {p : Word (r+1) → Bool → ℝ}
    (h0 : ∀ w b, 0 < p w b) (hs : ∀ w, p w false + p w true = 1)
    (w : Word (r+1)) (b : Bool) : p w b ≤ 1 := by
  cases b <;> linarith [h0 w true,h0 w false,hs w]

theorem chain_subseq (m : ℕ → Word (r+1) → ℝ) (p : ℕ → Word (r+1) → Bool → ℝ)
    (hm0 : ∀ n w, 0 ≤ m n w) (hm : ∀ n, ∑ w, m n w = 1)
    (h0 : ∀ n w b, 0 < p n w b) (hs : ∀ n w, p n w false + p n w true = 1) :
    ∃ (M : Word (r+1) → ℝ) (P : Word (r+1) → Bool → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ w, Tendsto (fun n => m (φ n) w) atTop (𝓝 (M w))) ∧
      (∀ w b, Tendsto (fun n => p (φ n) w b) atTop (𝓝 (P w b))) := by
  have hm' (n) (w) : m n w ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨hm0 n w,?_⟩
    exact (single_le_sum (f := m n) (fun z _ => hm0 n z) (mem_univ w)).trans_eq (hm n)
  obtain ⟨M,φ,hφ,hM⟩ := compact_subsequence m hm'
  obtain ⟨P,ψ,hψ,hP⟩ := compact_subsequence (fun n (e : Edge r) => p (φ n) e.1 e.2)
    (fun n e => ⟨(h0 _ _ _).le, stochastic_upper (h0 _) (hs _) _ _⟩)
  exact ⟨M,fun w b => P (w,b),φ ∘ ψ,hφ.comp hψ,fun w => (hM w).comp hψ.tendsto_atTop,
    fun w b => hP (w,b)⟩

/-- The coordinate `i` of an oldest-first word is at distance `r-i+1`
from the newly appended spin. -/
def desired (s : ℝ) (i : Option (Fin (r+1))) : ℝ :=
  match i with
  | none => 0
  | some j => if j.val = r then -s/2 else 0

theorem desired_limit {s : ℝ} {m : ℕ → Word (r+1) → ℝ} {p : ℕ → Word (r+1) → Bool → ℝ}
    (hs : ∀ n w, p n w false + p n w true = 1)
    (hb : ∀ n, matching Prod.fst arrive (edgeWeight (m n) (p n)))
    (hmean : Tendsto (fun n => ∑ w, m n w * obs w) atTop (𝓝 0))
    (hlag : Tendsto (fun n => lag (m n) (p n) 1) atTop (𝓝 (-s/2)))
    (htail : ∀ k ≥ 2, Tendsto (fun n => lag (m n) (p n) k) atTop (𝓝 0))
    (i : Option (Fin (r+1))) :
    Tendsto (fun n => avg (edgeWeight (m n) (p n)) (features i)) atTop (𝓝 (desired s i)) := by
  cases i with
  | none => simpa only [fun n => mean_feature (hs n) (hb n),desired] using
      (show Tendsto (fun n => avg (edgeWeight (m n) (p n)) (features none)) atTop (𝓝 0) from by
        simp only [fun n => mean_feature (hs n) (hb n)]; exact hmean)
  | some i =>
    simp only [fun n => pair_feature (hs n) (hb n) i,desired]
    split
    · rename_i hi
      simpa [hi] using hlag
    · exact htail _ (by omega)

/-- No sequence of positive pair-potential word chains approaches the
specified moments if a strictly positive stationary flow matches the first
`r+1` correlations. The comparison flow is independent of the sequence. -/
theorem no_chain_limit {s : ℝ} (hs0 : 0 < s)
    (v : Edge r → ℝ) (hv : matching Prod.fst arrive v) (hv1 : ∑ e, v e = 1)
    (hv0 : ∀ e, 0 < v e) (hx : ∀ i, avg v (features i) = desired s i)
    (m : ℕ → Word (r+1) → ℝ) (p : ℕ → Word (r+1) → Bool → ℝ)
    (hm0 : ∀ n w, 0 ≤ m n w) (hm : ∀ n, ∑ w, m n w = 1)
    (h0 : ∀ n w b, 0 < p n w b) (hs : ∀ n w, p n w false + p n w true = 1)
    (hb : ∀ n, matching Prod.fst arrive (edgeWeight (m n) (p n)))
    (hlog : ∀ n, rowLog (p n))
    (hmean : Tendsto (fun n => ∑ w, m n w * obs w) atTop (𝓝 0))
    (hlag : Tendsto (fun n => lag (m n) (p n) 1) atTop (𝓝 (-s/2)))
    (htail : ∀ k ≥ 2, Tendsto (fun n => lag (m n) (p n) k) atTop (𝓝 0)) : False := by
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
  obtain ⟨k,hk,hk'⟩ := comparison_obstruction (p := p ∘ φ) (P := P)
    (fun n => h0 (φ n)) (fun n => hs (φ n)) (fun n => hlog (φ n)) hP hM1
    (matching_limit (p := p ∘ φ) (m := m ∘ φ) hP hM (fun n => hb (φ n)))
    (edge_one hPs hM1) hv hv1 hv0 hlim (by rw [h1]; linarith)
  exact hk' (tendsto_nhds_unique (lag_limit (p := p ∘ φ) (m := m ∘ φ) hP hM k)
    ((htail k hk).comp htp))

#print axioms stochastic_upper
#print axioms chain_subseq
#print axioms desired_limit
#print axioms no_chain_limit
#print axioms edge_avg
#print axioms source_avg
#print axioms edge_one
#print axioms last_advance
#print axioms mean_feature
#print axioms coordinate_lag
#print axioms pair_feature

#print axioms edge_avg_limit
#print axioms matching_limit
#print axioms transition_positive
#print axioms comparison_obstruction
#print axioms rowLog_iff_logSpace
#print axioms rowLog_limit
#print axioms spinTest_obs
#print axioms iterate_limit
#print axioms lag_limit

/-! Two alternating matchings. The active bond has correlation `-s`, and
an inactive bond uses a fresh fair sign. Averaging the two choices of phase
makes the word law stationary. -/

def bond (s : ℝ) (q a b : Bool) : ℝ := (1 - (if q then s else 0) * spin a * spin b) / 2

theorem bond_sum (s : ℝ) (q a : Bool) : bond s q a false + bond s q a true = 1 := by
  simp [bond,spin]
  ring

theorem bond_first (s : ℝ) (q b : Bool) : bond s q false b + bond s q true b = 1 := by
  cases b <;> simp [bond,spin] <;> ring

theorem bond_pos {s : ℝ} (hs : 0 < s) (hs' : s < 1) (q a b : Bool) : 0 < bond s q a b := by
  cases q <;> cases a <;> cases b <;> norm_num [bond,spin] <;> linarith

def weight (s : ℝ) : (n : ℕ) → Bool → Word (n+1) → ℝ
  | 0, _, _ => 1/2
  | n+1, q, w => weight s n (!q) (Fin.init w) *
      bond s q ((Fin.init w) (Fin.last n)) (w (Fin.last (n+1)))

theorem weight_back (s : ℝ) (q : Bool) (w : Word (r+1)) (b : Bool) :
    weight s (r+1) q (back w b) = weight s r (!q) w * bond s q (w (Fin.last r)) b := by
  rw [weight]
  simp [back,Fin.init_snoc]

theorem weight_pos {s : ℝ} (hs : 0 < s) (hs' : s < 1) (q : Bool) (w : Word (r+1)) :
    0 < weight s r q w := by
  induction r generalizing q with
  | zero => norm_num [weight]
  | succ r ih =>
    obtain ⟨v,b,rfl⟩ := back_onto w
    rw [weight_back]
    exact mul_pos (ih _ _) (bond_pos hs hs' _ _ _)

theorem front_back (u : Word r) (a b : Bool) : front (back u b) a = back (front u a) b := by
  unfold front back
  exact Fin.cons_snoc_eq_snoc_cons _ _ _

theorem weight_front (s : ℝ) (q : Bool) (w : Word (r+1)) :
    weight s (r+1) q (front w true) + weight s (r+1) q (front w false) = weight s r q w := by
  induction r generalizing q with
  | zero =>
    obtain ⟨u,b,rfl⟩ := back_onto w
    rw [front_back,front_back,weight_back,weight_back,weight,weight,weight]
    have hf (a : Bool) : front u a (Fin.last 0) = a := by
      change front u a 0 = a
      simp [front]
    rw [hf,hf]
    linarith [bond_first s q b]
  | succ r ih =>
    obtain ⟨u,b,rfl⟩ := back_onto w
    rw [front_back,front_back,weight_back,weight_back,weight_back]
    have hf (a : Bool) : front u a (Fin.last (r+1)) = u (Fin.last r) := by
      change front u a (Fin.last r).succ = _
      exact Fin.cons_succ _ _ _
    rw [hf,hf,← add_mul,ih]

theorem sum_back (f : Word (r+1) → ℝ) :
    ∑ w, f w = ∑ v : Word r, (f (back v true) + f (back v false)) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (r+1) => Bool)) f, Fintype.sum_prod_type,
      Fintype.sum_bool, sum_add_distrib]
  rfl

theorem sum_front (f : Word (r+1) → ℝ) :
    ∑ w, f w = ∑ v : Word r, (f (front v true) + f (front v false)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r+1) => Bool)) f, Fintype.sum_prod_type,
      Fintype.sum_bool, sum_add_distrib]
  rfl

theorem weight_sum (s : ℝ) (q : Bool) (n : ℕ) : ∑ w, weight s n q w = 1 := by
  induction n with
  | zero => simp [weight,Word,Fintype.card_fun]
  | succ n ih => rw [sum_front]; simp_rw [weight_front]; exact ih

def phaseLaw (s : ℝ) (q : Bool) (e : Edge r) := weight s (r+1) q (back e.1 e.2)

theorem phase_src (s : ℝ) (q : Bool) (g : Word (r+1) → ℝ) :
    avg (phaseLaw s q) (g ∘ Prod.fst) = ∑ w, weight s r (!q) w * g w := by
  unfold avg
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  rw [Fintype.sum_bool]
  simp only [phaseLaw,weight_back,Function.comp_apply,← add_mul,← mul_add]
  rw [add_comm (bond _ _ _ true),bond_sum,mul_one]

theorem phase_dst (s : ℝ) (q : Bool) (g : Word (r+1) → ℝ) :
    avg (phaseLaw s q) (g ∘ arrive) = ∑ w, weight s r q w * g w := by
  unfold avg
  rw [Fintype.sum_prod_type, sum_front, sum_back (fun w => weight s r q w * g w)]
  apply sum_congr rfl
  intro v _
  simp only [Fintype.sum_bool,Function.comp_apply,phaseLaw,arrive,advance_front,
    ← front_back]
  rw [add_add_add_comm,← add_mul,← add_mul,weight_front,weight_front]

#print axioms bond_sum
#print axioms bond_first
#print axioms bond_pos
#print axioms weight_back
#print axioms weight_pos
#print axioms front_back
#print axioms weight_front
#print axioms sum_back
#print axioms sum_front
#print axioms weight_sum
#print axioms phase_src
#print axioms phase_dst

def mixed (s : ℝ) (e : Edge r) := (phaseLaw s true e + phaseLaw s false e)/2

theorem mixed_avg (s : ℝ) (f : Edge r → ℝ) :
    avg (mixed s) f = (avg (phaseLaw s true) f + avg (phaseLaw s false) f)/2 := by
  unfold avg mixed
  rw [← sum_add_distrib, Finset.sum_div]
  exact sum_congr rfl fun e _ => by ring

theorem mixed_matching (s : ℝ) : matching Prod.fst arrive (mixed (r := r) s) := by
  intro g
  rw [mixed_avg,mixed_avg,phase_src,phase_src,phase_dst,phase_dst]
  simp only [Bool.not_true,Bool.not_false]
  rw [add_comm]

theorem mixed_one (s : ℝ) : ∑ e : Edge r, mixed s e = 1 := by
  have h := mixed_avg s ((fun _ : Word (r+1) => (1 : ℝ)) ∘ (Prod.fst : Edge r → Word (r+1)))
  rw [phase_src,phase_src] at h
  simpa [Function.comp_def,avg,weight_sum] using h

theorem mixed_pos {s : ℝ} (hs : 0 < s) (hs' : s < 1) (e : Edge r) : 0 < mixed s e := by
  exact div_pos (add_pos (weight_pos hs hs' _ _) (weight_pos hs hs' _ _)) (by norm_num)

theorem phase_spin (s : ℝ) (q : Bool) (f : Word (r+1) → ℝ) :
    avg (phaseLaw s q) (fun e => f e.1 * spin e.2) =
      ∑ w, weight s r (!q) w * f w * (-(if q then s else 0) * obs w) := by
  unfold avg
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  rw [Fintype.sum_bool]
  simp only [phaseLaw,weight_back,bond,obs]
  rw [show spin true = 1 by rfl, show spin false = -1 by rfl]
  ring

theorem free_orthogonal (s : ℝ) (f : Word (r+1) → ℝ)
    (hf : ∀ v : Word r, f (back v true) = f (back v false)) :
    (∑ w, weight s r false w * f w * obs w) = 0 := by
  rw [sum_back]
  apply sum_eq_zero
  intro v _
  rw [hf]
  have hh : weight s r false (back v true) = weight s r false (back v false) := by
    cases r with
    | zero => simp [weight]
    | succ n => simp [weight_back,bond]
  rw [hh]
  have hf' (b) : obs (back v b) = spin b := by unfold obs back; rw [Fin.snoc_last]
  rw [hf',hf',show spin true = 1 by rfl,show spin false = -1 by rfl]
  ring

theorem mixed_spin (s : ℝ) (f : Word (r+1) → ℝ) :
    avg (mixed s) (fun e => f e.1 * spin e.2) =
      (-s/2) * ∑ w, weight s r false w * f w * obs w := by
  rw [mixed_avg,phase_spin,phase_spin]
  simp only [Bool.not_true, Bool.false_eq_true,↓reduceIte,neg_zero,zero_mul,mul_zero,
    sum_const_zero,add_zero]
  rw [Finset.sum_div,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem mixed_desired (s : ℝ) (i : Option (Fin (r+1))) :
    avg (mixed s) (features i) = desired s i := by
  cases i with
  | none =>
    have h := mixed_spin s (fun _ : Word (r+1) => 1)
    rw [free_orthogonal s _ (fun _ => rfl),mul_zero] at h
    simpa [features,desired] using h
  | some j =>
    change avg (mixed s) (fun e : Edge r => spin (e.1 j) * spin e.2) = _
    rw [mixed_spin s (fun w : Word (r+1) => spin (w j))]
    induction j using Fin.reverseInduction with
    | last =>
      have h : (∑ w, weight s r false w * spin (w (Fin.last r)) * obs w) = 1 := by
        refine Eq.trans (sum_congr rfl ?_) (weight_sum s false r)
        intro w _
        unfold obs spin
        split <;> ring
      rw [h,mul_one]
      simp [desired]
    | cast j _ =>
      rw [free_orthogonal s _ (fun v => by simp only [back,Fin.snoc_castSucc]),mul_zero]
      simp [desired, j.isLt.ne]

theorem no_word_sequence {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (m : ℕ → Word (r+1) → ℝ) (p : ℕ → Word (r+1) → Bool → ℝ)
    (hm0 : ∀ n w, 0 ≤ m n w) (hm : ∀ n, ∑ w, m n w = 1)
    (h0 : ∀ n w b, 0 < p n w b) (hs : ∀ n w, p n w false + p n w true = 1)
    (hb : ∀ n, matching Prod.fst arrive (edgeWeight (m n) (p n)))
    (hlog : ∀ n, rowLog (p n))
    (hmean : Tendsto (fun n => ∑ w, m n w * obs w) atTop (𝓝 0))
    (hlag : Tendsto (fun n => lag (m n) (p n) 1) atTop (𝓝 (-s/2)))
    (htail : ∀ k ≥ 2, Tendsto (fun n => lag (m n) (p n) k) atTop (𝓝 0)) : False := by
  exact no_chain_limit hs0 (mixed s) (mixed_matching s) (mixed_one s)
    (mixed_pos hs0 hs1) (mixed_desired s) m p hm0 hm h0 hs hb hlog hmean hlag htail

#print axioms mixed_avg
#print axioms mixed_matching
#print axioms mixed_one
#print axioms mixed_pos
#print axioms phase_spin
#print axioms free_orthogonal
#print axioms mixed_spin
#print axioms mixed_desired
#print axioms no_word_sequence

/-- The positive word chains include the fair independent chain in every memory length. -/
theorem fair_chain (r : ℕ) :
    ∃ (m : Word (r+1) → ℝ) (p : Word (r+1) → Bool → ℝ),
      (∀ w, 0 < m w) ∧ (∑ w, m w = 1) ∧ (∀ w b, p w b = 1/2) ∧
      (∀ w b, 0 < p w b) ∧ (∀ w, p w false + p w true = 1) ∧
      matching Prod.fst arrive (edgeWeight m p) ∧ rowLog p := by
  have hz (n : ℕ) (q : Bool) (w : Word (n+1)) : weight 0 n q w = (1/2:ℝ)^(n+1) := by
    induction n generalizing q with
    | zero => simp [weight]
    | succ n ih =>
      obtain ⟨u,b,rfl⟩ := back_onto w
      rw [weight_back,ih, pow_succ _ (n+1)]
      simp [bond]
  let m := weight 0 r true
  let p := fun (_ : Word (r+1)) (_ : Bool) => (1/2:ℝ)
  refine ⟨m,p,fun w => by unfold m; rw [hz]; positivity,weight_sum _ _ _,fun _ _ => rfl,
    fun _ _ => by norm_num [p],fun _ => by norm_num [p],?_,?_⟩
  · have he : edgeWeight m p = mixed 0 := by
      ext e
      simp only [edgeWeight,m,p,mixed,phaseLaw,hz,pow_succ _ (r+1)]
      ring
    rw [he]
    exact mixed_matching _
  · refine ⟨log (1/2),0,0,0,?_⟩
    intro w b
    simp [field,p]

#print axioms fair_chain
end Paper2.Lattice