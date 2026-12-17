import Pilot.Paper2Full.EndpointLimit
import Pilot.Paper2Full.OddWindow
import Pilot.Paper2Full.DimerWords
import Pilot.Paper2Full.DimerSplice

/-! Endpoint argument by splicing words. Positive stationary mass supplies a
positive predecessor at each step, allowing every odd subword to be tested. -/
open Filter Topology Finset
noncomputable section
namespace Paper2.Lattice
variable {r : ℕ} {M : Word (r+1) → ℝ} {P : Word (r+1) → Bool → ℝ}

theorem mass_predecessor (hp : ∀ w b, 0 ≤ P w b)
    (hs : ∀ w, P w false + P w true = 1)
    (hb : matching Prod.fst arrive (edgeWeight M P)) (w : Word (r+1)) (hw : 0 < M w) :
    ∃ u b, 0 < M u ∧ 0 < P u b ∧ advance u b = w := by
  classical
  let g := fun x : Word (r+1) => if x = w then (1:ℝ) else 0
  have ha : avg (edgeWeight M P) (g ∘ Prod.fst) = M w := by
    rw [edge_avg]
    simp only [Function.comp_apply,← add_mul,hs,one_mul]
    simp [g]
  have ht : 0 < avg (edgeWeight M P) (g ∘ arrive) := by rw [← hb g,ha]; exact hw
  by_contra hn
  apply (not_le.mpr ht)
  refine sum_nonpos fun e _ => ?_
  change M e.1 * P e.1 e.2 * (if advance e.1 e.2 = w then (1:ℝ) else 0) ≤ 0
  split
  next he =>
    rw [mul_one]
    by_cases h : 0 < M e.1
    · have h' : ¬0 < P e.1 e.2 := fun b => hn ⟨e.1,e.2,h,b,he⟩
      exact mul_nonpos_of_nonneg_of_nonpos h.le (le_of_not_gt h')
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (hp _ _)
  next => simp

theorem path_snoc {u : Word (r+1)} {l : List Bool} (h : pathAllowed P u l)
    {b : Bool} (hp : 0 < P (l.foldl advance u) b) : pathAllowed P u (l ++ [b]) := by
  induction l generalizing u with
  | nil => exact ⟨hp,trivial⟩
  | cons a l ih => exact ⟨h.1,ih h.2 hp⟩

theorem spin_shift (u : Word (r+1)) (b : Bool) {i : ℕ} (hi : i < r) :
    wordSpin (advance u b) i = wordSpin u (i+1) := by
  have h1 : i < r+1 := by omega
  have h2 : i+1 < r+1 := by omega
  simp only [wordSpin,dif_pos h1,dif_pos h2]
  change spin (advance u b (Fin.castSucc (⟨i,hi⟩ : Fin r))) = _
  unfold advance back
  rw [Fin.snoc_castSucc]
  rfl

theorem spin_terminal (u : Word (r+1)) (b : Bool) : wordSpin (advance u b) r = spin b := by
  simp only [wordSpin,dif_pos (Nat.lt_succ_self r)]
  exact last_advance u b

theorem prefix_emission (hprev : ∀ w, 0 < M w → ∃ u b, 0 < M u ∧ 0 < P u b ∧ advance u b = w)
    (n i : ℕ) (he : i+n = r+1) (w : Word (r+1)) (hw : 0 < M w) :
    ∃ u l, 0 < M u ∧ pathAllowed P u l ∧ l.length = n ∧ l.foldl advance u = w ∧
      (l.map spin).sum = ∑ j ∈ range n, wordSpin w (i+j) := by
  induction n generalizing i w with
  | zero => exact ⟨w,[],hw,trivial,rfl,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨v,b,hv,hb,rfl⟩ := hprev w hw
    obtain ⟨u,l,hu,ha,hl,heq,hval⟩ := ih (i+1) (by omega) v hv
    have hp : 0 < P (l.foldl advance u) b := by rwa [heq]
    refine ⟨u,l ++ [b],hu,path_snoc ha hp,by simp [hl],by simp [heq],?_⟩
    rw [List.map_append,List.sum_append,hval,sum_range_succ,show i+n=r by omega,spin_terminal]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [spin_shift v b (by have := mem_range.mp hj; omega),show i+1+j=i+j+1 by omega]

theorem all_emissions (hprev : ∀ w, 0 < M w → ∃ u b, 0 < M u ∧ 0 < P u b ∧ advance u b = w)
    (n i : ℕ) (he : i+n ≤ r+1) (w : Word (r+1)) (hw : 0 < M w) :
    ∃ u l, 0 < M u ∧ pathAllowed P u l ∧ l.length = n ∧
      (l.map spin).sum = ∑ j ∈ range n, wordSpin w (i+j) := by
  by_cases h : i+n = r+1
  · obtain ⟨u,l,hu,ha,hl,_,hv⟩ := prefix_emission hprev n i h w hw
    exact ⟨u,l,hu,ha,hl,hv⟩
  obtain ⟨v,b,hv,_,rfl⟩ := hprev w hw
  obtain ⟨u,l,hu,ha,hl,hval⟩ := all_emissions hprev n (i+1) (by omega) v hv
  refine ⟨u,l,hu,ha,hl,hval.trans ?_⟩
  refine sum_congr rfl fun j hj => ?_
  rw [spin_shift v b (by have := mem_range.mp hj; omega),show i+1+j=i+j+1 by omega]
termination_by r+1-(i+n)

theorem supported_dimer (hm : ∀ w, 0 ≤ M w) (h1 : ∑ w, M w = 1) (hp : ∀ w b, 0 ≤ P w b)
    (hs : ∀ w, P w false + P w true = 1) (hb : matching Prod.fst arrive (edgeWeight M P))
    (hc : lag M P 1 = -1/2) (ht : ∀ k ≥ 2, lag M P k = 0) (w : Word (r+1)) (hw : 0 < M w) :
    ∃ q, 0 < weight 1 r q w := by
  apply dimer_of_odd
  intro i n hi ho
  obtain ⟨u,l,hu,ha,hl,hval⟩ := all_emissions (mass_predecessor hp hs hb) n i hi w hw
  rw [← hval]
  rcases odd_window hm h1 hp hs hb hc ht hu ha (hl.symm ▸ ho) with h|h <;> rw [h] <;> norm_num

theorem no_word_endpoint
    (m : ℕ → Word (r+1) → ℝ) (p : ℕ → Word (r+1) → Bool → ℝ)
    (hm0 : ∀ n w, 0 ≤ m n w) (hm : ∀ n, ∑ w, m n w = 1)
    (h0 : ∀ n w b, 0 < p n w b) (hs : ∀ n w, p n w false + p n w true = 1)
    (hb : ∀ n, matching Prod.fst arrive (edgeWeight (m n) (p n)))
    (hlog : ∀ n, rowLog (p n))
    (hmean : Tendsto (fun n => ∑ w, m n w * obs w) atTop (𝓝 0))
    (hlag : Tendsto (fun n => lag (m n) (p n) 1) atTop (𝓝 (-1/2)))
    (htail : ∀ k ≥ 2, Tendsto (fun n => lag (m n) (p n) k) atTop (𝓝 0)) : False := by
  obtain ⟨m',p',hm',h1,hp',hs',hb',hc,ht,htr⟩ :=
    endpoint_limit m p hm0 hm h0 hs hb hlog hmean hlag htail
  have hpos : ∃ w, 0 < m' w := by
    by_contra! hh
    have hle : (∑ w, m' w) ≤ 0 := sum_nonpos (fun w _ => hh w)
    linarith
  obtain ⟨w,hw⟩ := hpos
  obtain ⟨q,hq⟩ := supported_dimer hm' h1 hp' hs' hb' hc ht w hw
  obtain ⟨l,ha,ho,h3⟩ := Splice.splice_from_supported (P := pathAllowed p') htr
    (fun _ => trivial) (fun _ _ _ h h' => ⟨h,h'⟩) hq
  rcases odd_window hm' h1 hp' hs' hb' hc ht hw ha ho with hv | hv <;> linarith

theorem no_word_sequence_closed {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (m : ℕ → Word (r+1) → ℝ) (p : ℕ → Word (r+1) → Bool → ℝ)
    (hm0 : ∀ n w, 0 ≤ m n w) (hm : ∀ n, ∑ w, m n w = 1)
    (h0 : ∀ n w b, 0 < p n w b) (hs : ∀ n w, p n w false + p n w true = 1)
    (hb : ∀ n, matching Prod.fst arrive (edgeWeight (m n) (p n)))
    (hlog : ∀ n, rowLog (p n))
    (hmean : Tendsto (fun n => ∑ w, m n w * obs w) atTop (𝓝 0))
    (hlag : Tendsto (fun n => lag (m n) (p n) 1) atTop (𝓝 (-s/2)))
    (htail : ∀ k ≥ 2, Tendsto (fun n => lag (m n) (p n) k) atTop (𝓝 0)) : False := by
  rcases hs1.eq_or_lt with h | h
  · subst s
    exact no_word_endpoint m p hm0 hm h0 hs hb hlog hmean hlag htail
  · exact no_word_sequence hs0 h m p hm0 hm h0 hs hb hlog hmean hlag htail

#print axioms no_word_endpoint
#print axioms no_word_sequence_closed
#print axioms mass_predecessor
#print axioms path_snoc
#print axioms spin_shift
#print axioms spin_terminal
#print axioms prefix_emission
#print axioms all_emissions
#print axioms supported_dimer
end Paper2.Lattice
end
