import Pilot.Paper2Full.PeriodMotif

/-!
# Jointly measurable cell addresses

Use the floor of the lower corner of the window and every binary offset.
The same list of box addresses works for all choices of the samples.
-/

open MeasureTheory Set
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1800000

variable {d Ω : Type} [Fintype d] {K : ℕ}

def address (a r : ℝ) (x : d → ℝ) (b : d → Bool) (i : d) : ℤ :=
  ⌊(x i - r) / a⌋ + if b i then 1 else 0

omit [Fintype d] in
theorem address_covers {a r : ℝ} (ha : 0 < a) (hr : 2*r < a) (x : d → ℝ)
    (z : d → ℤ) (y : d → ℝ) (hy : y ∈ tile a z) (hw : ∀ i, |y i - x i| ≤ r) :
    ∃ b : d → Bool, address a r x b = z := by
  classical
  let l (i : d) : ℤ := ⌊(x i - r) / a⌋
  have hz (i : d) : l i ≤ z i ∧ z i ≤ l i + 1 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hw i)
    have hbase : a * (l i : ℝ) ≤ x i - r := by
      rw [mul_comm]
      exact (le_div_iff₀ ha).mp (Int.floor_le _)
    have htop : x i - r < a * ((l i : ℝ) + 1) := by
      rw [mul_comm]
      exact (div_lt_iff₀ ha).mp (Int.lt_floor_add_one _)
    have hlow : (l i : ℝ) < (z i : ℝ) + 1 := by
      apply lt_of_mul_lt_mul_left _ ha.le
      linarith [(hy i).2]
    have hhigh : (z i : ℝ) < (l i : ℝ) + 2 := by
      apply lt_of_mul_lt_mul_left _ ha.le
      linarith [(hy i).1]
    have h₃ : l i < z i + 1 := by exact_mod_cast hlow
    have h₄ : z i < l i + 2 := by exact_mod_cast hhigh
    omega
  refine ⟨fun i => decide (z i ≠ l i), ?_⟩
  funext i
  have hi := hz i
  change l i + (if decide (z i ≠ l i) then (1 : ℤ) else 0) = z i
  by_cases h : z i = l i <;> simp [h]
  omega

omit [Fintype d] in
theorem measurable_address (a r : ℝ) (b : d → Bool) :
    Measurable (fun x : d → ℝ => address a r x b) := by
  apply measurable_pi_lambda
  intro i
  unfold address
  have hc : Measurable (fun x : d → ℝ => x i) := measurable_pi_apply i
  exact (((hc.sub_const r).div_const a).floor).add_const (if b i then (1 : ℤ) else 0)

variable [MeasurableSpace Ω]

omit [Fintype d] in
theorem measurable_lookup {Y : Type} [MeasurableSpace Y] (j : Y → ℕ) (hj : Measurable j) :
    Measurable (fun p : Y × (ℕ → Ω) => p.2 (j p.1)) := by
  have h : Measurable (fun z : (ℕ → Ω) × ℕ => z.1 z.2) :=
    measurable_from_prod_countable fun n => measurable_pi_apply n
  exact h.comp (measurable_snd.prodMk (hj.comp measurable_fst))

/-- The address can be reduced modulo the period by any fixed lookup table.
Sample indices need only be countable. -/
theorem measurable_shifted_count (a r : ℝ) (b : d → Bool) (idx : (d → ℤ) → ℕ)
    {T : (d → ℝ) → Ω → Ω} (ht : Measurable T.uncurry)
    {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (fun p : (d → ℝ) × (ℕ → Ω) =>
      f (T (fun i => p.1 i - a * (address a r p.1 b i : ℝ))
        (p.2 (idx (address a r p.1 b))))) := by
  have had := measurable_address a r b
  have hidx := (measurable_of_countable idx).comp had
  have hv : Measurable (fun x : d → ℝ => fun i => x i - a * (address a r x b i : ℝ)) := by
    apply measurable_pi_lambda
    intro i
    exact (measurable_pi_apply i).sub (measurable_const.mul
      ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp ((measurable_pi_apply i).comp had)))
  exact hf.comp (ht.comp ((hv.comp measurable_fst).prodMk (measurable_lookup _ hidx)))

#print axioms address
#print axioms address_covers
#print axioms measurable_address
#print axioms measurable_lookup
#print axioms measurable_shifted_count

end Paper2.Period
