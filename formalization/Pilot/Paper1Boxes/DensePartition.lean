import Pilot.Paper1Boxes.PlanePartition

/-! Join the marked cubes and the initial groups on a single iid alphabet.
The same rule that is measurable and finitary also gives the exterior groups. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation Paper1Full.AnchorDensity
open Paper1.Boxes.CoreLabels Paper1.Boxes.ShellGroups Paper1.Boxes.OldGroups
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Dense
set_option maxHeartbeats 1800000
variable {d n q a k M l : ℕ}

abbrev Input := ℝ × OldGroups.Label
abbrev Field (d : ℕ) := Grid d → Input

def law : Measure Input := uniformMark.prod siteLaw

instance law_prob : IsProbabilityMeasure law := by unfold law; infer_instance

abbrev source (d : ℕ) := iid law (Grid d)

theorem marks (d : ℕ) : MeasurePreserving (fun w => Prod.fst ∘ w)
    (source d) (iid uniformMark (Grid d)) := by
  apply iid_push (g:=Prod.fst) (ν:=uniformMark)
  exact ⟨measurable_fst,by rw [law,Measure.map_fst_prod,measure_univ,one_smul]⟩

theorem inputs (d : ℕ) : MeasurePreserving (fun w => Prod.snd ∘ w)
    (source d) (iid siteLaw (Grid d)) := by
  apply iid_push (g:=Prod.snd) (ν:=siteLaw)
  exact ⟨measurable_snd,by rw [law,Measure.map_snd_prod,measure_univ,one_smul]⟩

theorem stationary (x : Grid d) : MeasurePreserving (shift x) (source d) (source d) :=
  ⟨shift_meas _,injective_law law _ (fun _ _ h => add_left_cancel h)⟩

def base (q : ℕ) (w : Field d) := OldGroups.partition q (Prod.snd ∘ w)

theorem base_read [NeZero q] (hd : 2 ≤ d) (x : Grid d) :
    Readable (source d) (fun w => base q w x) :=
  pull (inputs d) (partition_read (q:=q) hd x)

def groups (q k a : ℕ) (hl : 0 < l) (w : Field d) :=
  update q k (OldGroups.diameter q) a hl (Prod.fst ∘ w) (base q w)

theorem groups_shift (q k a : ℕ) (hl : 0 < l) (z x : Grid d) (w : Field d) :
    groups q k a hl (shift z w) x = groups q k a hl w (z+x) := by
  have he : base q (shift z w) = fun u => base q w (z+u) :=
    funext fun u => (partition_shift q z (Prod.snd ∘ w) u).symm
  unfold groups
  rw [he]
  exact update_shift _ _ _ _ _ (Prod.fst ∘ w) _ _ _

theorem groups_read [NeZero q] (hd : 2 ≤ d) (k a : ℕ) (hl : 0 < l) (x : Grid d) :
    Readable (source d) (fun w => groups q k a hl w x) := by
  refine ⟨update_meas _ (base q) (marks d).measurable (fun y => (base_read hd y).1)
    q k (OldGroups.diameter q) a hl x,?_⟩
  filter_upwards [update_finitary Prod.fst (base q) (μ:=source d)
    (fun y => (base_read hd y).2) q k (OldGroups.diameter q) a hl] with w hw
  exact hw x

theorem actual_exterior [NeZero q] (hd : 2 ≤ d) (hn : 0 < n) (he : M*n = k*q)
    (hl : 0 < l) (hlen : l = (k+2)*q+2*OldGroups.diameter q)
    (h : OldGroups.diameter q+q+M*n ≤ l) (hb : 2*OldGroups.diameter q+2*q ≤ n) (a : ℕ) :
    ∀ᵐ w ∂source d, exteriorLabels q n
      (fun x => CoreLabels.inner a hl h (shift x (Prod.fst ∘ w)))
      (absGroup (groups q k a hl w)) := by
  filter_upwards [(inputs d).quasiMeasurePreserving.ae (partition_full (q:=q) hd)] with w hw
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hG := update_correct (a:=a) hd hq hl hlen (Prod.fst ∘ w) (base q w) hw
  intro x hx
  have hx' : ¬ inCore q k (accepted a (OldGroups.diameter q) hl (Prod.fst ∘ w)) x := by
    rw [core_label hn he hl h]
    exact not_not.mpr hx
  obtain ⟨h1,h2,h3⟩ := hG x hx'
  refine ⟨h1,h2,?_⟩
  intro y hy
  obtain ⟨hy1,hy2,hy3⟩ := h3 y hy
  rw [core_label hn he hl h] at hy1
  refine ⟨not_not.mp hy1,hy2,?_⟩
  rw [box_mem] at hy3 ⊢
  intro i
  have := hy3 i
  omega

theorem dense_partition (hd : 2 ≤ d) (hq : 0 < q) (hn : 0 < n)
    (hb : 2*OldGroups.diameter q+2*q ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : Field d → Tag d n) (G : Field d → Groups d),
      Readable (source d) B ∧ (∀ x, Readable (source d) (fun w => G w x)) ∧
      (∀ z x w, G (shift z w) x = G w (z+x)) ∧
      Reroot B (coreSites d n) shift (source d) ∧
      (source d).real {w | B w = none} < ε ∧
      ∀ᵐ w ∂source d, exteriorLabels q n (fun x => B (shift x w)) (absGroup (G w)) := by
  let D := OldGroups.diameter q
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨M,a,_,hqM,_,hl,hm⟩ := high_coverage uniformMark d (D+q) hq hn hε
  have hh : D+q+M*n ≤ M*n+2*(D+q) := by omega
  obtain ⟨k,hk⟩ := hqM
  rw [mul_comm q k] at hk
  have he : M*n + 2*(D+q) = (k+2)*q+2*D := by rw [add_mul]; omega
  have hr : Readable (iid uniformMark (Grid d)) (CoreLabels.inner a hl hh) := by
    constructor
    · intro b
      exact inner_discrete d a hl hh (show @MeasurableSet _ ⊤ {b} from trivial)
    · exact Filter.Eventually.of_forall fun w => ⟨box d (a+(M*n+2*(D+q))),
        fun w' h => inner_local hl hh w w' h⟩
  refine ⟨fun w => CoreLabels.inner a hl hh (Prod.fst ∘ w),groups q k a hl,
    pull (marks d) hr,groups_read hd k a hl,groups_shift q k a hl,?_,?_,
    actual_exterior hd hn hk hl he hh hb a⟩
  · intro w i j
    exact (marks d).quasiMeasurePreserving.ae
      (inner_reroot a hl hh (iid uniformMark (Grid d)) w i j)
  · have hm' := (marks d).measure_preimage (hr.1 none).nullMeasurableSet
    unfold Measure.real at hm ⊢
    exact (congrArg ENNReal.toReal hm').trans_lt hm

#print axioms Input
#print axioms Field
#print axioms law
#print axioms law_prob
#print axioms source
#print axioms marks
#print axioms inputs
#print axioms stationary
#print axioms base
#print axioms base_read
#print axioms groups
#print axioms groups_shift
#print axioms groups_read
#print axioms actual_exterior
#print axioms dense_partition
end Paper1.Boxes.Dense
end
