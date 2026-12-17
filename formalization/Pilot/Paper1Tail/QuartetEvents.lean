import Pilot.Paper1Tail.QuartetRequest
import Pilot.Paper1Tail.QuartetShape

/-! Exact probabilities for the two kinds of request, at every displacement
including those outside the active region. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Tail.QuartetMesh
open scoped Classical
noncomputable section
namespace Paper1Tail.Request
variable {K d : ℕ} {L A : ℝ} {e : Grid d}

def level (L : ℝ) (h : Grid d) :=
  if hl : 1 ≤ L ∧ L ≤ ‖h‖ then (shell_cover hl.1 hl.2).choose else 0

def size (L : ℝ) (h : Grid d) := L*2^(level L h)

theorem size_bounds (hl : 1 ≤ L) {h : Grid d} (hh : L ≤ ‖h‖) :
    L ≤ size L h ∧ size L h ≤ ‖h‖ ∧ ‖h‖ < 2 * size L h := by
  have hp : L ≤ size L h := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
  refine ⟨hp,(shell_mem (hl.trans hp) h).mp ?_⟩
  rw [size,level,dif_pos (And.intro hl hh)]
  exact (shell_cover hl hh).choose_spec

def longEdge (K : ℕ) (L : ℝ) (P : Grid d → ℝ) (x h : Grid d) :=
  keep K x (duo x h) (pairRole x) (size L h) (P h / 2)

def four (K : ℕ) (A L : ℝ) (e x h y : Grid d) :=
  keep K x (trio x h y) (tripleRole x h) (size L h) (weight A L e h y / 2)

theorem keep_zero (K : ℕ) (x : Grid d) (S : Finset (Grid d)) (r : Grid d → Fin 5) (s : ℝ) :
    keep K x S r s 0 = ∅ := by
  ext ω
  exact ⟨fun h => ((lt_irrefl _) (keep_info h).1).elim,fun h => h.elim⟩

theorem longEdge_prob (hd : 0 < d) (hl : 200000 ≤ L) (hk : 2*(K:ℝ) ≤ L)
    (hc : 5^d*A ≤ K * (gain d)^2) (P : Grid d → ℝ) (x h : Grid d)
    (hp : 0 ≤ P h) (ht : P h ≤ 5^d * (A/(‖h‖^2)^d)) (hr : P h ≠ 0 → L ≤ ‖h‖) :
    (source d).real (longEdge K L P x h) = P h / 2 := by
  unfold longEdge
  by_cases hz : P h = 0
  · simp [hz,keep_zero]
  have hh := hr hz
  have hf : 6 < ‖h‖ := by linarith
  obtain ⟨hs,hb,_⟩ := size_bounds (by linarith : 1 ≤ L) hh
  refine keep_prob (B:=5^d*A) hd (by linarith) (hk.trans hs) (duo_mem.mpr (Or.inl rfl)) _
    (duo_sep x hf) hb ?_ (by positivity) ?_
  · rwa [duo_card x hf]
  · rw [duo_card x hf,mul_div_assoc]
    exact div_le_div_of_nonneg_right ht (by norm_num)

theorem four_prob (hd : 0 < d) (hl : 200000 ≤ L) (hk : 2*(K:ℝ) ≤ L)
    (hc : A ≤ K * (gain d)^3) (hA : 0 ≤ A) (he : ‖e‖ ≤ 1) (x h y : Grid d) :
    (source d).real (four K A L e x h y) = weight A L e h y / 2 := by
  unfold four
  by_cases hz : L ≤ ‖h‖ ∧ near e h y
  · have hf : 6 < ‖h‖ := by linarith [hz.1]
    obtain ⟨hs,hb,_⟩ := size_bounds (by linarith : 1 ≤ L) hz.1
    obtain ⟨hy,_,hy',_⟩ := middle_bounds he (hl.trans hz.1) hz.2
    refine keep_prob (B:=A) hd (by linarith) (hk.trans hs) (trio_mem.mpr (Or.inl rfl)) _
      (trio_sep x hf hy hy') hb ?_ (div_nonneg (weight_nonneg hA L e h y) (by norm_num)) ?_
    · rwa [trio_card x hf hy hy']
    · rw [trio_card x hf hy hy',weight,if_pos hz]
  · simp only [weight,if_neg hz,zero_div,keep_zero,measureReal_empty]

#print axioms size_bounds
#print axioms keep_zero
#print axioms longEdge_prob
#print axioms four_prob
end Paper1Tail.Request
end
