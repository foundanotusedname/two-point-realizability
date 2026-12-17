import Pilot.Paper3Full.GhostOverlap

/-! Paper 3, criterion for the independent blocking class. A measurable
supersolution need only dominate almost everywhere. Passing the iteration
means a mass constraint at every index, with no assumed fixed point. -/
open MeasureTheory Real Set Filter Paper3.Ghost Paper3.GhostOverlap
open Paper3.BallSlice (E V)
open scoped Topology
noncomputable section
namespace Paper3.ModelDominated
set_option maxHeartbeats 1500000
variable {d : ℕ} {h B D : ℝ} {b c : E d → ℝ}

def kernel (d : ℕ) (h B : ℝ) (n : ℕ) : E d → ℝ :=
  (update volume h B (unitKernel d))^[n] (unitKernel d)

def Passes (d : ℕ) (h B : ℝ) : Prop := ∀ n, (∫ x, kernel d h B n x) ≤ B

theorem kernel_zero : kernel d h B 0 = unitKernel d := rfl

theorem kernel_succ (n : ℕ) : kernel d h B (n+1) =
    update volume h B (unitKernel d) (kernel d h B n) := Function.iterate_succ_apply' _ _ _

/-- Translating a null set after reflection preserves nullness for each x.
No common exceptional set over an uncountable family of x is needed. -/
theorem conv_mono_ae (hb : Good volume B b) (hc : Good volume B c) (hle : b ≤ᵐ[volume] c) :
    conv volume b ≤ conv volume c := by
  intro x
  have hp : MeasurePreserving (fun y : E d => x-y) volume volume := by
    have hn : MeasurePreserving (fun y : E d => -y) volume volume :=
      (LinearIsometryEquiv.neg ℝ).measurePreserving
    simpa only [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left volume x).comp hn
  have hx : ∀ᵐ y ∂volume, b (x-y) ≤ c (x-y) := hp.quasiMeasurePreserving.ae hle
  apply integral_mono_ae (slice_int hb x) (slice_int hc x)
  filter_upwards [hle,hx] with y hy hxy
  exact mul_le_mul hy hxy (hb.box _).1 (hc.box _).1

theorem update_mono_ae (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hb : Good volume B b)
    (hc : Good volume B c) (hle : b ≤ᵐ[volume] c) :
    update volume h B (unitKernel d) b ≤ update volume h B (unitKernel d) c := by
  intro x
  have h1 : 0 ≤ conv volume b x/B := (ratio_mem hB hb x).1
  have h2 : 0 ≤ conv volume c x/B := (ratio_mem hB hc x).1
  exact add_le_add_left (mul_le_mul_of_nonneg_left (response_mono hh h1 h2
    (div_le_div_of_nonneg_right (conv_mono_ae hb hc hle x) hB.le))
    (sub_nonneg.mpr (unit_box d _).2)) _

theorem unit_good (hc : Good volume B c) (hj : unitKernel d ≤ᵐ[volume] c) :
    Good volume B (unitKernel d) := ⟨unit_meas d,unit_box d,unit_integrable d,
      (integral_mono_ae (unit_integrable d) hc.int hj).trans hc.mass⟩

/-- Simultaneous induction controls integrability, mass and domination.
The input contains no bound on iterates. -/
theorem dominated_iterates (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B)
    (hc : Good volume B c) (hj : unitKernel d ≤ᵐ[volume] c)
    (hs : update volume h B (unitKernel d) c ≤ᵐ[volume] c) (n : ℕ) :
    Good volume B (kernel d h B n) ∧ unitKernel d ≤ kernel d h B n ∧ kernel d h B n ≤ᵐ[volume] c := by
  have hJ := unit_good hc hj
  induction n with
  | zero => exact ⟨hJ,le_rfl,hj⟩
  | succ n ih =>
    rw [kernel_succ]
    have hle : update volume h B (unitKernel d) (kernel d h B n) ≤ᵐ[volume] c := by
      filter_upwards [hs] with x hx
      exact (update_mono_ae hh hB ih.1 hc ih.2.2 x).trans hx
    obtain ⟨hm,hx,hi,_⟩ := update_mass hh hB hJ ih.1 ih.2.1
    exact ⟨⟨hm,hx,hi,(integral_mono_ae hi hc.int hle).trans hc.mass⟩,
      update_lower hh hB hJ ih.1,hle⟩

theorem passes_of_dominated (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B)
    (hc : Good volume B c) (hj : unitKernel d ≤ᵐ[volume] c)
    (hs : update volume h B (unitKernel d) c ≤ᵐ[volume] c) : Passes d h B :=
  fun n => (dominated_iterates hh hB hc hj hs n).1.mass

/-- From mass tests alone, integrability at n+1 is obtained before using
its integral. This avoids reliance on values of undefined integrals. -/
theorem iterate_good (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hp : Passes d h B) (n : ℕ) :
    Good volume B (kernel d h B n) ∧ unitKernel d ≤ kernel d h B n := by
  have hJ : Good volume B (unitKernel d) := ⟨unit_meas d,unit_box d,unit_integrable d,hp 0⟩
  induction n with
  | zero => exact ⟨hJ,le_rfl⟩
  | succ n ih =>
    obtain ⟨hm,hx,hi,_⟩ := update_mass hh hB hJ ih.1 ih.2
    have hn := hp (n+1)
    rw [kernel_succ] at hn ⊢
    exact ⟨⟨hm,hx,hi,hn⟩,update_lower hh hB hJ ih.1⟩

/-- Criterion, passing direction. This supplies the least pointwise solution
and simultaneous comparison with every almost everywhere supersolution. -/
theorem least_of_passes (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hp : Passes d h B) :
    ∃ u : E d → ℝ, Good volume B u ∧ unitKernel d ≤ u ∧
      u = update volume h B (unitKernel d) u ∧
      (∀ x y, ‖x‖ = ‖y‖ → u x = u y) ∧ (∀ x, u (-x) = u x) ∧
      (∀ b, Good volume B b → unitKernel d ≤ b → b = update volume h B (unitKernel d) b → u ≤ b) ∧
      ∀ c, Good volume B c → unitKernel d ≤ᵐ[volume] c →
        update volume h B (unitKernel d) c ≤ᵐ[volume] c → u ≤ᵐ[volume] c := by
  let u := kernel d h B
  have hu : ∀ n, Good volume B (u n) := fun n => (iterate_good hh hB hp n).1
  have hj : Good volume B (unitKernel d) := hu 0
  have hs : ∀ n, u (n+1) = update volume h B (unitKernel d) (u n) := kernel_succ
  have hm : Monotone u := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => rw [hs]; exact update_lower hh hB hj hj
    | succ n ih =>
      have hh := update_mono hh hB hj (hu n) (hu (n+1)) ih
      rwa [← hs n, ← hs (n+1)] at hh
  let v := fun x => ⨆ n, u n x
  have hv : Good volume B v := limit_good hB hu hm
  have hbd : ∀ x, BddAbove (range (fun n => u n x)) := by
    intro x
    exact ⟨1,by rintro _ ⟨n,rfl⟩; exact ((hu n).box x).2⟩
  have hl : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)) :=
    fun x => tendsto_atTop_ciSup (fun _ _ h => hm h x) (hbd x)
  have hjv : unitKernel d ≤ v := fun x => le_ciSup (hbd x) 0
  have he : v = update volume h B (unitKernel d) v := by
    funext x
    have hc : Tendsto (fun n => conv volume (u n) x) atTop (𝓝 (conv volume v x)) := by
      apply tendsto_integral_of_dominated_convergence (F:=fun n y => u n y * u n (x-y))
        (f:=fun y => v y * v (x-y)) v
        (fun n => (slice_int (hu n) x).aestronglyMeasurable) hv.int
      · intro n
        filter_upwards with y
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ((hu n).box y).1 ((hu n).box (x-y)).1)]
        exact (mul_le_of_le_one_right ((hu n).box y).1 ((hu n).box _).2).trans
          (le_ciSup (hbd y) n)
      · exact Eventually.of_forall fun y => (hl y).mul (hl (x-y))
    have hf := (response_cont hh (div_nonneg (conv_box hv x).1 hB.le)).tendsto.comp (hc.div_const B)
    have hr : Tendsto (fun n => update volume h B (unitKernel d) (u n) x) atTop (𝓝 (update volume h B (unitKernel d) v x)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hf)
    simp_rw [← hs] at hr
    exact tendsto_nhds_unique ((hl x).comp (tendsto_add_atTop_nat 1)) hr
  have hlmin : ∀ b, Good volume B b → unitKernel d ≤ b →
      b = update volume h B (unitKernel d) b → v ≤ b := by
    intro c hc hjc he
    have hle : ∀ n, u n ≤ c := by
      intro n
      induction n with
      | zero => exact hjc
      | succ n ih =>
        rw [hs]
        exact (update_mono hh hB hj (hu n) hc ih).trans_eq he.symm
    intro x
    exact ciSup_le fun n => hle n x

  have hr := radial hv hjv he hlmin
  refine ⟨v,hv,hjv,he,hr,fun x => hr (-x) x (norm_neg _),hlmin,?_⟩
  intro c hc hjc hsc
  have hle : ∀ᵐ x ∂volume, ∀ n, u n x ≤ c x :=
    ae_all_iff.mpr (fun n => (dominated_iterates hh hB hc hjc hsc n).2.2)
  filter_upwards [hle] with x hx
  exact ciSup_le hx

theorem least_of_dominated (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B)
    (hc : Good volume B c) (hj : unitKernel d ≤ᵐ[volume] c)
    (hs : update volume h B (unitKernel d) c ≤ᵐ[volume] c) :
    ∃ u : E d → ℝ, Good volume B u ∧ unitKernel d ≤ u ∧
      u = update volume h B (unitKernel d) u ∧
      (∀ x y, ‖x‖ = ‖y‖ → u x = u y) ∧ (∀ x, u (-x) = u x) ∧ u ≤ᵐ[volume] c ∧
      ∀ b, Good volume B b → unitKernel d ≤ b → b = update volume h B (unitKernel d) b → u ≤ b := by
  obtain ⟨u,hu,hju,he,hr,hev,hl,hae⟩ :=
    least_of_passes hh hB (passes_of_dominated hh hB hc hj hs)
  exact ⟨u,hu,hju,he,hr,hev,hae c hc hj hs,hl⟩

theorem passes_iff (d : ℕ) (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) :
    Passes d h B ↔ ∃ c : E d → ℝ, Good volume B c ∧ unitKernel d ≤ᵐ[volume] c ∧
      update volume h B (unitKernel d) c ≤ᵐ[volume] c := by
  constructor
  · intro hp
    obtain ⟨u,hu,hju,he,_⟩ := least_of_passes hh hB hp
    exact ⟨u,hu,Eventually.of_forall hju,Eventually.of_forall he.ge⟩
  · rintro ⟨c,hc,hj,hs⟩
    exact passes_of_dominated hh hB hc hj hs

/-- Increasing the denominator decreases the response at every point. -/
theorem update_antitone (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hle : B ≤ D)
    (hb : Good volume B b) :
    update volume h D (unitKernel d) b ≤ update volume h B (unitKernel d) b := by
  intro x
  have hnn := (conv_box hb x).1
  have h1 := div_nonneg hnn (hB.le.trans hle)
  have h2 := div_nonneg hnn hB.le
  exact add_le_add_left (mul_le_mul_of_nonneg_left (response_mono hh h1 h2
    (div_le_div_of_nonneg_left hnn hB hle)) (sub_nonneg.mpr (unit_box d _).2)) _

theorem passes_mono (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hle : B ≤ D)
    (hp : Passes d h B) : Passes d h D := by
  obtain ⟨u,hu,hju,he,_⟩ := least_of_passes hh hB hp
  have hu' : Good volume D u := ⟨hu.meas,hu.box,hu.int,hu.mass.trans hle⟩
  have hsup := (update_antitone hh hB hle hu).trans_eq he.symm
  exact passes_of_dominated hh (hB.trans_le hle) hu' (Eventually.of_forall hju)
    (Eventually.of_forall hsup)

theorem passes_smaller_r {r s : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) (hs : 0 < s) (hsr : s ≤ r)
    (hp : Passes d h (V d/r)) : Passes d h (V d/s) :=
  passes_mono hh (div_pos (BallSlice.V_pos d) (hs.trans_le hsr))
    (div_le_div_of_nonneg_left (BallSlice.V_pos d).le hs hsr) hp

/-- The two bounds from eq:early give the required supersolution. -/
theorem passes_of_early (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hc : Good volume B c)
    (hin : ∀ᵐ x ∂volume, ‖x‖ ≤ 1 → c x = 1)
    (hout : ∀ᵐ x ∂volume, 1 < ‖x‖ → response h (conv volume c x/B) ≤ c x) :
    Passes d h B := by
  have hj : unitKernel d ≤ᵐ[volume] c := by
    filter_upwards [hin] with x hx
    by_cases ht : ‖x‖ ≤ 1
    · simp [unitKernel,BallSlice.B,Metric.mem_closedBall,dist_zero_right,ht,hx ht]
    · simpa [unitKernel,BallSlice.B,Metric.mem_closedBall,dist_zero_right,ht] using (hc.box x).1
  apply passes_of_dominated hh hB hc hj
  filter_upwards [hin,hout] with x hi ho
  by_cases ht : ‖x‖ ≤ 1
  · simp [update,unitKernel,BallSlice.B,Metric.mem_closedBall,dist_zero_right,ht,hi ht]
  · simpa [update,unitKernel,BallSlice.B,Metric.mem_closedBall,dist_zero_right,ht] using
      ho (lt_of_not_ge ht)

/-- Comparison of the iterates themselves when the budget increases. -/
theorem kernel_antitone (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hle : B ≤ D)
    (hp : Passes d h B) (n : ℕ) : kernel d h D n ≤ kernel d h B n := by
  have hD := hB.trans_le hle
  have hp' := passes_mono hh hB hle hp
  have hj : Good volume D (unitKernel d) := (iterate_good hh hD hp' 0).1
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hn := (iterate_good hh hB hp n).1
    have hn' : Good volume D (kernel d h B n) := ⟨hn.meas,hn.box,hn.int,hn.mass.trans hle⟩
    rw [kernel_succ,kernel_succ]
    exact (update_mono hh hD hj (iterate_good hh hD hp' n).1 hn' ih).trans
      (update_antitone hh hB hle hn)

#print axioms kernel
#print axioms Passes
#print axioms kernel_zero
#print axioms kernel_succ
#print axioms conv_mono_ae
#print axioms update_mono_ae
#print axioms unit_good
#print axioms dominated_iterates
#print axioms passes_of_dominated
#print axioms iterate_good
#print axioms least_of_passes
#print axioms least_of_dominated
#print axioms passes_iff
#print axioms update_antitone
#print axioms passes_mono
#print axioms passes_smaller_r
#print axioms passes_of_early
#print axioms kernel_antitone
end Paper3.ModelDominated
end
