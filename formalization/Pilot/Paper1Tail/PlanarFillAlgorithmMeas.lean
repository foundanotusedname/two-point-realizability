import Pilot.Paper1Tail.PlanarMeasurable
import Pilot.Paper1Tail.PlanarLatticeData
import Pilot.Paper1Tail.PlanarCountMeas
import Pilot.Paper1Tail.PlanarReadEvent

/-! All components of the lattice count are measurable in the priorities,
votes, positions, table choices and rounding marks, jointly. -/
open MeasureTheory Paper1Tail.Kernel Finset
open scoped Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice.Algorithm
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 160000
abbrev State := Priorities × Marks × Aux
variable (B J ε φ Λ : ℝ)

theorem at_level {Ω : Type} [MeasurableSpace Ω] {l : Ω → ℕ} (hl : Measurable l)
    (E : Ω → ℕ → Prop) (h : ∀ j, MeasurableSet {z | E z j}) :
    MeasurableSet {z | E z (l z)} := by
  have he : {z | E z (l z)} = ⋃ j, {z | l z = j} ∩ {z | E z j} := by
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff]
    exact ⟨fun hz => ⟨_,rfl,hz⟩,by rintro ⟨j,hj,hz⟩; rwa [hj]⟩
  rw [he]
  exact MeasurableSet.iUnion fun j => (hl (measurableSet_singleton j)).inter (h j)

theorem L_meas (n : Post) : Measurable (fun z : State => L B z.1 z.2.1 n) := by
  unfold L
  have hh : Measurable (fun z : State => (z.1,z.2.1.1)) := measurable_fst.prodMk measurable_snd.fst.fst
  simpa only [Function.comp_def] using (level_meas B n.2 n.1).comp hh

theorem X_meas (n : Post) : Measurable (fun z : State => X B z.1 z.2.1 n) := by
  unfold X
  have hh : Measurable (fun z : State => (z.1,z.2.1.2)) := measurable_fst.prodMk measurable_snd.fst.snd
  simpa only [Function.comp_def] using (spot_meas B n.1 n.2).comp hh

theorem ticket_event (c : Fin 4) (x : Site) (j : ℕ) :
    MeasurableSet {z : State | ticket B z.1 z.2.1.1 c x j} := by
  simp only [ticket,← certifiedExit_iff,Set.setOf_and]
  exact (measurable_fst (mesh_meas point B 1 x)).inter
    ((measurable_fst.prodMk measurable_snd.fst.fst) (certifiedExit_event B x c j))

theorem P_event (n m : Post) : MeasurableSet {z : State | m ∈ P B J z.1 z.2.1 n} := by
  apply at_level (L_meas B n) (fun z j => m ∈ incoming B J z.1 z.2.1.1 n j)
  rintro (_|j)
  · simp [incoming]
  · simp only [incoming,mem_filter,Set.setOf_and]
    exact (MeasurableSet.const _).inter (ticket_event B m.1 m.2 j)

theorem T_event (n : Post) (b : Triple) : MeasurableSet {z : State | b ∈ T B J z.1 z.2.1 n} := by
  apply at_level (L_meas B n) (fun z j => b ∈ triples B J z.1 z.2.1.1 n j)
  intro j
  simp only [triples,Fintype.mem_piFinset,search,mem_filter,Set.setOf_forall,Set.setOf_and]
  exact MeasurableSet.iInter fun t => (MeasurableSet.const _).inter
    (ticket_event B (n.1.succAbove t) (n.2+b t) (j+1))

theorem area_meas (x : Site) (j : ℕ) : Measurable fun r => area B r x j :=
  read_site (ancestor_meas B (j+1) x) (f:=fun r y => mass B r j y) (mass_meas B j)

theorem pay_meas (x : Site) (j : ℕ) : Measurable (fun z : State => pay B z.1 x j) :=
  ((area_meas B x j).div (measurable_const.sub ((area_meas B x j).div
    (area_meas B x (j+1))))).comp measurable_fst

theorem charge_meas (n : Post) (b : Triple) (j : ℕ) :
    Measurable (fun z : State => chargeWeight B J ε z.1 (X B z.1 z.2.1) n j b) := by
  unfold chargeWeight entry mass4
  have hm := (pay_meas B n.2 j).mul (Finset.measurable_prod univ
    (fun t _ => pay_meas B (recipient n b t).2 (j+1)))
  have hu : Measurable (fun z : State => (X B z.1 z.2.1 n,
      fun t => X B z.1 z.2.1 (recipient n b t))) :=
    (X_meas B n).prodMk (measurable_pi_lambda _ fun t => X_meas B (recipient n b t))
  have hc := (candidate_meas ε (J*(B*100^j))).comp hu
  simpa only [Function.comp_def,Function.uncurry] using hm.mul hc

theorem W_meas (n : Post) (b : Triple) : Measurable (fun z : State => W B J ε z.1 z.2.1 n b) := by
  have h : Measurable (fun u : State × ℕ =>
      chargeWeight B J ε u.1.1 (X B u.1.1 u.1.2.1) n u.2 b) :=
    measurable_from_prod_countable (charge_meas B J ε n b)
  unfold W
  simpa only [Function.comp_def,id_eq] using h.comp (measurable_id.prodMk (L_meas B n))

theorem V_meas (n : Post) : Measurable (fun z : State => V B J ε Λ z.1 z.2.1 n) :=
  measurable_const.mul (Field.random_sum_meas (s:=fun z : State => T B J z.1 z.2.1 n)
    (f:=fun z => W B J ε z.1 z.2.1 n) (T_event B J n) (W_meas B J ε n))

theorem rates_meas (n : Post) (b : Triple) (m : Post) :
    Measurable (fun z : State => rates B z.1 z.2.1 n b m) := by
  unfold rates arrows
  apply Finset.measurable_sum
  intro t _
  by_cases he : recipient n b t = m
  · simp only [if_pos he]
    have hd : Measurable (fun z : State => displacement (X B z.1 z.2.1) recipient n b) :=
      measurable_pi_lambda _ fun i => (X_meas B (recipient n b i)).sub (X_meas B n)
    simpa only [Function.comp_def] using (bary_meas t).comp hd
  · simp only [if_neg he]
    exact measurable_const

theorem beta_meas (n m : Post) : Measurable (fun z : State => beta B J ε z.1 z.2.1 z.2.2.1 n m) := by
  have hp : Measurable (fun z : State => Planar.select (0:Triple)
      (T B J z.1 z.2.1) (W B J ε z.1 z.2.1) z.2.2.1 n) :=
    random_table_meas (s:=fun z : State => T B J z.1 z.2.1 n) (w:=fun z => W B J ε z.1 z.2.1 n)
      measurable_const (T_event B J n) (W_meas B J ε n)
      ((measurable_pi_apply n).comp measurable_snd.snd.fst)
  have h : Measurable (fun u : State × Triple => rates B u.1.1 u.1.2.1 n u.2 m) :=
    measurable_from_prod_countable fun b => rates_meas B n b m
  unfold beta
  simpa only [Function.comp_def,id_eq] using h.comp (measurable_id.prodMk hp)

theorem total_meas (k : ℕ) (a : Site) :
    Measurable (fun z : State => total B J ε φ Λ z.1 z.2.1 k z.2.2 a) :=
  Field.count_meas k (L:=fun z : State => L B z.1 z.2.1) (P:=fun z => P B J z.1 z.2.1)
    (β:=fun z => beta B J ε z.1 z.2.1 z.2.2.1) (b:=fun z => baseLoad B φ z.1)
    (V:=fun z => V B J ε Λ z.1 z.2.1) (ω:=fun z => z.2.2.2)
    (L_meas B) (P_event B J) (beta_meas B J ε)
    (fun n => (measurable_const.mul ((mass_meas B 0 n.2).comp measurable_fst)).div_const 4)
    (V_meas B J ε Λ) (fun n => (measurable_pi_apply n).comp measurable_snd.snd.snd) a

#print axioms at_level
#print axioms L_meas
#print axioms X_meas
#print axioms ticket_event
#print axioms P_event
#print axioms T_event
#print axioms area_meas
#print axioms pay_meas
#print axioms charge_meas
#print axioms W_meas
#print axioms V_meas
#print axioms rates_meas
#print axioms beta_meas
#print axioms total_meas
end Paper1Tail.Planar.Lattice.Algorithm
end
