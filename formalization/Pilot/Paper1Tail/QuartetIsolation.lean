import Pilot.Paper1Tail.QuartetIndependence
import Pilot.Paper1Tail.QuartetIntervals

/-! Isolation of a prescribed family of roles on a finite window.
Only labels outside the family are tested for interfering colours. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity Paper1Tail.Reserve
noncomputable section
namespace Paper1Tail.Request
variable {I : Type} {K : ℕ} {p : ℝ}

def atSite (x : I) (E : Set ℝ) : Set (I → ℝ) := (fun ω => ω x) ⁻¹' E

theorem site_prob (x : I) {E : Set ℝ} (hE : MeasurableSet E) :
    (iid uniformMark I).real (atSite x E) = uniformMark.real E := by
  have h : MeasurePreserving (fun ω : I → ℝ => ω x) (iid uniformMark I) uniformMark :=
    ⟨measurable_pi_apply _,eval_law _ _⟩
  exact h.measureReal_preimage hE.nullMeasurableSet

def prescribed (S : Finset I) (r : I → Fin 5) (c : Fin K) (p : ℝ) :=
  ⋂ x ∈ S, atSite x (role c p (r x))

theorem prescribed_meas (S : Finset I) (r : I → Fin 5) (c : Fin K) (p : ℝ) :
    MeasurableSet (prescribed S r c p) :=
  MeasurableSet.biInter S.countable_toSet fun x _ => (measurable_pi_apply x) measurableSet_Ico

theorem prescribed_reads (S : Finset I) (r : I → Fin 5) (c : Fin K) (p : ℝ) :
    reads S (prescribed S r c p) := by
  intro ω ω' h
  simp only [prescribed,Set.mem_iInter,atSite,Set.mem_preimage]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]

theorem prescribed_prob (S : Finset I) (r : I → Fin 5) (c : Fin K) (hp : 0 ≤ p)
    (hb : 10*K*p ≤ 1) : (iid uniformMark I).real (prescribed S r c p) = p^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [prescribed]
  | @insert a S ha ih =>
    have hr : reads {a} (atSite a (role c p (r a))) := by
      intro ω ω' h
      simp only [atSite,Set.mem_preimage,h a (mem_singleton_self _)]
    rw [show prescribed (insert a S) r c p = atSite a (role c p (r a)) ∩ prescribed S r c p by
          unfold prescribed;rw [Finset.set_biInter_insert],
        independent uniformMark (E:=atSite a (role c p (r a))) (disjoint_singleton_left.mpr ha)
          ((measurable_pi_apply a) measurableSet_Ico) (prescribed_meas S r c p) hr (prescribed_reads S r c p),
        site_prob a (E:=role c p (r a)) measurableSet_Ico,role_prob c _ hp hb,ih,card_insert_of_not_mem ha,pow_succ']

def intruder (T : Finset I) (c : Fin K) (p : ℝ) := ⋃ x ∈ T, atSite x (colour c p)

theorem intruder_meas (T : Finset I) (c : Fin K) (p : ℝ) : MeasurableSet (intruder T c p) :=
  MeasurableSet.biUnion T.countable_toSet fun x _ => (measurable_pi_apply x) measurableSet_Ico

theorem clear_reads (T : Finset I) (c : Fin K) (p : ℝ) : reads T (intruder T c p)ᶜ := by
  intro ω ω' h
  simp only [Set.mem_compl_iff,intruder,Set.mem_iUnion,atSite,Set.mem_preimage]
  exact not_congr (exists_congr fun i => exists_congr fun hi => by rw [h i hi])

theorem clear_prob (T : Finset I) (c : Fin K) (hp : 0 ≤ p) (hb : 10*K*p ≤ 1)
    (hn : (T.card:ℝ)*(5*p) ≤ 1/2) : 1/2 ≤ (iid uniformMark I).real (intruder T c p)ᶜ := by
  have h := measureReal_biUnion_finset_le (μ:=iid uniformMark I) T (fun x => atSite x (colour c p))
  have he (x : I) : (iid uniformMark I).real (atSite x (colour c p)) = 5*p :=
    (site_prob x measurableSet_Ico).trans (colour_prob c hp hb)
  rw [measureReal_compl (intruder_meas T c p),measureReal_univ_eq_one]
  simp only [he,sum_const,nsmul_eq_mul] at h
  unfold intruder
  linarith

theorem isolated_prob {S T : Finset I} (hd : Disjoint S T) (r : I → Fin 5) (c : Fin K)
    (hp : 0 ≤ p) (hb : 10*K*p ≤ 1) (hn : (T.card:ℝ)*(5*p) ≤ 1/2) :
    p^S.card / 2 ≤ (iid uniformMark I).real (prescribed S r c p ∩ (intruder T c p)ᶜ) := by
  rw [independent uniformMark hd (prescribed_meas S r c p) (intruder_meas T c p).compl
    (prescribed_reads S r c p) (clear_reads T c p),prescribed_prob S r c hp hb,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (clear_prob T c hp hb hn) (by positivity)

#print axioms site_prob
#print axioms prescribed_meas
#print axioms prescribed_reads
#print axioms prescribed_prob
#print axioms intruder_meas
#print axioms clear_reads
#print axioms clear_prob
#print axioms isolated_prob
end Paper1Tail.Request
end
