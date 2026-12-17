import Pilot.Paper3Full.PoissonMarked

/-! Measurable marked sums, with a fixed parameter and a random index set. -/
open MeasureTheory Paper3.PoissonSweep Paper3.PoissonSample Paper3.PoissonSimple
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonMarked
variable {E W : Type} [MeasurableSpace E] [Nonempty E] [MeasurableSpace W]

theorem variable_sum (ω : W → Table E) (hω : Measurable ω)
    (F : Key → E → W → ℝ≥0∞) (hf : ∀ k, Measurable (Function.uncurry (F k))) :
    Measurable (fun z => ∑' s : Slot (ω z), F (key s) (point (ω z) s) z) := by
  let G (i : ℕ) (p : W × Batch E) := ∑ j : Fin p.2.1, F (i,j.val) (p.2.2 j) p.1
  have hg (i : ℕ) : Measurable (G i) := by
    apply product_batch
    intro n
    change Measurable (fun p : W × (Fin n → E) => ∑ j : Fin n, F (i,j.val) (p.2 j) p.1)
    apply Finset.measurable_sum
    intro j _
    have hh : Measurable (fun q : W × (Fin n → E) => (q.2 j,q.1)) :=
      ((measurable_pi_apply j).comp measurable_snd).prodMk measurable_fst
    exact (hf (i,j.val)).comp hh
  have he (z : W) : (∑' s : Slot (ω z), F (key s) (point (ω z) s) z) =
      ∑' i, G i (z,ω z i) := by
    rw [ENNReal.tsum_sigma']
    exact tsum_congr fun i => tsum_fintype _
  simp_rw [he]
  exact Measurable.ennreal_tsum (fun i => (hg i).comp
    (measurable_id.prodMk ((measurable_pi_apply i).comp hω)))

variable {p : E → ℝ} {g : E → E → ℝ}

def active (p : E → ℝ) (g : E → E → ℝ) (k : Key) (a : E) (z : Sample E) : ℝ≥0∞ :=
  {q : E × Sample E | pass p g k q.1 q.2}.indicator (fun _ => 1) (a,z)

theorem active_meas (hp : Measurable p) (hg : Measurable (Function.uncurry g)) (k : Key) :
    Measurable (Function.uncurry (active p g k)) :=
  measurable_const.indicator (measurable_pass hp hg k)

def kept (p : E → ℝ) (g : E → E → ℝ) (ω : Table E) (s : Slot ω) (u : Marks) : ℝ≥0∞ :=
  {v | test p g ω s v}.indicator (fun _ => 1) u

omit [MeasurableSpace E] [Nonempty E] in
theorem active_key (ω : Table E) (s : Slot ω) (u : Marks) :
    active p g (key s) (point ω s) (ω,u) = kept p g ω s u := by
  classical
  simp only [active,kept,Set.indicator_apply,Set.mem_setOf_eq,pass_iff]

def sum_one (p : E → ℝ) (g : E → E → ℝ) (w : E → ℝ≥0∞) (z : Sample E) : ℝ≥0∞ :=
  ∑' s : Slot z.1, w (point z.1 s) * kept p g z.1 s z.2

def sum_two (p : E → ℝ) (g : E → E → ℝ) (w : E → E → ℝ≥0∞) (z : Sample E) : ℝ≥0∞ :=
  ∑' s : Slot z.1, ∑' t : Slot z.1, if key s = key t then 0 else
    w (point z.1 s) (point z.1 t) * (kept p g z.1 s z.2 * kept p g z.1 t z.2)

theorem sum_one_meas (hp : Measurable p) (hg : Measurable (Function.uncurry g))
    {w : E → ℝ≥0∞} (hw : Measurable w) : Measurable (sum_one p g w) := by
  have h := variable_sum (E:=E) (W:=Sample E) Prod.fst measurable_fst
    (fun k a z => w a * active p g k a z) (fun k => (hw.comp measurable_fst).mul (active_meas hp hg k))
  unfold sum_one
  simp_rw [← active_key]
  exact h

theorem sum_two_meas (hp : Measurable p) (hg : Measurable (Function.uncurry g))
    {w : E → E → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) : Measurable (sum_two p g w) := by
  let H (k l : Key) (b : E) (q : E × Sample E) : ℝ≥0∞ := if k = l then 0 else
    w q.1 b * (active p g k q.1 q.2 * active p g l b q.2)
  have hm (k l : Key) : Measurable (Function.uncurry (H k l)) := by
    by_cases h : k = l
    · simp only [Function.uncurry,H,if_pos h]; exact measurable_const
    simp only [Function.uncurry,H,if_neg h]
    exact (hw.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
      (((active_meas hp hg k).comp measurable_snd).mul ((active_meas hp hg l).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  let F (k : Key) (a : E) (z : Sample E) := ∑' t : Slot z.1, H k (key t) (point z.1 t) (a,z)
  have hf (k : Key) : Measurable (Function.uncurry (F k)) :=
    variable_sum (fun q : E × Sample E => q.2.1) (measurable_fst.comp measurable_snd) (H k) (hm k)
  have h := variable_sum (E:=E) (W:=Sample E) Prod.fst measurable_fst F hf
  unfold sum_two
  simp_rw [← active_key]
  exact h

#print axioms variable_sum
#print axioms active_meas
#print axioms active_key
#print axioms sum_one_meas
#print axioms sum_two_meas
end Paper3.PoissonMarked
end
