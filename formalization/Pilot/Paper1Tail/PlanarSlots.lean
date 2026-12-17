import Pilot.Paper1Tail.PlanarExit
import Pilot.Paper1Tail.PlanarConditional

/-! Read a slot from the actual shared pool of promotion marks. Two
children of the same parent and color consult precisely the same draw. -/
open MeasureTheory Finset ProbabilityTheory Paper1Phase.FluxReal Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {P I : Type}

abbrev Pool (P : Type) := Fin 4 × ℕ × P → ℝ
abbrev poolLaw (P : Type) := iid uniform (Fin 4 × ℕ × P)

def readLine (p : ℕ → P) (c : Fin 4) (u : Pool P) (k : ℕ) := u (c,k,p k)

theorem line_law (p : ℕ → P) (c : Fin 4) :
    MeasurePreserving (readLine p c) (poolLaw P) (iid uniform ℕ) := by
  let g (k : ℕ) := (c,k,p k)
  have hg : Function.Injective g := fun _ _ h => congrArg (fun x => x.2.1) h
  have hh := (independent_labels uniform _).precomp hg
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hh
  have hm : Measurable (readLine p c) := measurable_pi_lambda _ fun k => measurable_pi_apply (g k)
  refine ⟨hm,Measure.eq_infinitePi _ (fun s t ht => ?_)⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht)]
  have he : readLine p c ⁻¹' Set.pi (↑s) t = ⋂ k ∈ s, (fun u : Pool P => u (g k)) ⁻¹' t k := by
    ext u
    simp [Set.mem_pi,readLine,g]
  rw [he]
  refine (hh s (sets:=t) ht).trans (prod_congr rfl (fun k hk => ?_))
  change (iid uniform (Fin 4 × ℕ × P)) ((fun u : Pool P => u (g k)) ⁻¹' t k) = uniform (t k)
  rw [← Measure.map_apply (measurable_pi_apply (g k)) (ht k hk),eval_law]

variable (p : ℕ → P) (i : ℕ → I) (s : ℕ → Finset I) (w : ℕ → I → ℝ)

def slot (c : Fin 4) (u : Pool P) := firstExit i s w (readLine p c u)

def lastSlot (u : Pool P) := Finset.univ.sup (fun c => slot p i s w c u)

theorem lastSlot_spec (u : Pool P) : ∃ c, lastSlot p i s w u ≤ slot p i s w c u := by
  obtain ⟨c,-,h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c => slot p i s w c u)
  exact ⟨c,le_of_eq h⟩

variable [MeasurableSpace I] [MeasurableSingletonClass I] [DecidableEq I]
  (a : ℕ → ℝ) (ha : ∀ k, 0 < a k) (hi : ∀ k, i k ∈ s k)
  (hw : ∀ k, ∀ j ∈ s k, 0 ≤ w k j) (hx : ∀ k, w k (i k) = a k)
  (ht : ∀ k, ∑ j ∈ s k, w k j = a (k+1)) {b B : ℝ} (hb : 0 < b) (hB : 0 < B)
  (hu : a 0 ≤ 64*b*B^2) (hl : ∀ j, b*(B*100^j)^2 ≤ a j)
include ha hi hw hx ht hb hB hu hl

theorem slot_bound (c : Fin 4) (j : ℕ) :
    (poolLaw P).real {u | j ≤ slot p i s w c u} ≤ 64 * penalty j := by
  have hm : MeasurableSet {ω | j ≤ firstExit i s w ω} :=
    measurableSet_le measurable_const (firstExit_meas i s w)
  change (poolLaw P).real (readLine p c ⁻¹' {ω | j ≤ firstExit i s w ω}) ≤ _
  rw [measureReal_def,(line_law p c).measure_preimage hm.nullMeasurableSet]
  exact exit_bound i s w a ha hi hw hx ht hb hB hu hl j

theorem lastSlot_bound (j : ℕ) : (poolLaw P).real {u | j ≤ lastSlot p i s w u} ≤ 256 * penalty j :=
  four_slots (slot p i s w) (lastSlot p i s w) j (lastSlot_spec p i s w)
    (fun c => slot_bound p i s w a ha hi hw hx ht hb hB hu hl c j)

theorem slots_exit_ae : ∀ᵐ u ∂poolLaw P, ∀ c, ∃ n, fails i s w n (readLine p c u) := by
  rw [ae_all_iff]
  intro c
  have H := (line_law p c).quasiMeasurePreserving.ae
    (p:=fun ω => ∃ n, fails i s w n ω) (exits_ae i s w a ha hi hw hx ht hb hB hu hl)
  exact H

#print axioms line_law
#print axioms lastSlot_spec
#print axioms slot_bound
#print axioms lastSlot_bound
#print axioms slots_exit_ae
end Paper1Tail.Planar
end
