import Pilot.Paper1Tail.PlanarWindows

/-! The first positive successful budget determines the centers on all
required levels. Its value is itself certified by the same read disk. -/
open MeasureTheory Set Paper1Tail.Kernel
open scoped Classical
noncomputable section
namespace Paper1Tail.Planar
variable {I : Type} (q : I → Plane) (A B : ℝ) (k : ℕ)

def succeeds (r : ℕ → I → ℝ) (t : ℕ) := 1 ≤ t ∧ passes q A B k t r

def attempt (r : ℕ → I → ℝ) := if h : ∃ t, succeeds q A B k r t then Nat.find h else 1

def region (r : ℕ → I → ℝ) := readDisk A B k (attempt q A B k r)

theorem attempt_le {r : ℕ → I → ℝ} {t : ℕ} (h : succeeds q A B k r t) :
    attempt q A B k r ≤ t := by
  have hx : ∃ n, succeeds q A B k r n := ⟨t,h⟩
  rw [attempt,dif_pos hx]
  exact Nat.find_min' hx h

theorem attempt_spec {r : ℕ → I → ℝ} (h : ∃ t, succeeds q A B k r t) :
    succeeds q A B k r (attempt q A B k r) := by
  rw [attempt,dif_pos h]
  exact Nat.find_spec h

theorem attempt_meas [Countable I] : Measurable (attempt q A B k) := by
  have hf (t : ℕ) : MeasurableSet {r | succeeds q A B k r t} :=
    by rw [show {r | succeeds q A B k r t} = {r | 1 ≤ t} ∩ {r | passes q A B k t r} from rfl]
       exact MeasurableSet.inter (by by_cases h : 1 ≤ t <;> simp [h]) (passes_meas q A B k t)
  have hm : MeasurableSet {r | ∃ t, succeeds q A B k r t} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion hf
  apply measurable_to_countable'
  intro n
  have he : {r | attempt q A B k r = n} =
      ({r | succeeds q A B k r n} ∩ ⋂ j : ℕ, ⋂ _ : j < n, {r | succeeds q A B k r j}ᶜ) ∪
      ({r | ∃ j, succeeds q A B k r j}ᶜ ∩ {r | 1 = n}) := by
    ext r
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_compl_iff]
    by_cases h : ∃ j, succeeds q A B k r j
    · simp only [attempt,dif_pos h,h,not_true_eq_false,false_and,or_false]
      exact Nat.find_eq_iff h
    · have hh : ¬succeeds q A B k r n := fun hn => h ⟨n,hn⟩
      simp [attempt,h,hh]
  change MeasurableSet {r | attempt q A B k r = n}
  rw [he]
  exact ((hf n).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (hf j).compl)).union (hm.compl.inter (by by_cases h : 1 = n <;> simp [h]))

theorem region_meas [Countable I] : Measurable (region q A B k) :=
  (measurable_of_countable (readDisk A B k)).comp (attempt_meas q A B k)

theorem readDisk_mono (hb : 0 ≤ B) : Monotone (readDisk A B k) := by
  intro a b h
  unfold readDisk
  exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity)

theorem region_inner (hb : 0 ≤ B) (r : ℕ → I → ℝ) : A*(B*100^k) ≤ region q A B k r := by
  exact (show A*(B*100^k) = readDisk A B k 0 by simp [readDisk]).trans_le
    (readDisk_mono A B k hb (Nat.zero_le _))

theorem region_local (hb : 0 ≤ B) {r u : ℕ → I → ℝ} (h : ∃ t, succeeds q A B k r t)
    (he : ∀ i ≤ k, ∀ x, dist (q x) 0 ≤ region q A B k r → r i x = u i x) :
    region q A B k r = region q A B k u ∧ (∀ i ≤ k+1, ∀ x, dist (q x) 0 ≤ A*(B*100^k) →
      (mesh q B r i x ↔ mesh q B u i x)) := by
  have hs := attempt_spec q A B k h
  obtain ⟨hp,hm⟩ := passes_local q A k _ hb hs.2 he
  have hu : succeeds q A B k u (attempt q A B k r) := ⟨hs.1,hp⟩
  have hl := attempt_le q A B k hu
  have hv := attempt_spec q A B k (r:=u) ⟨_,hu⟩
  have hw : succeeds q A B k r (attempt q A B k u) := ⟨hv.1,
    (passes_local q A k _ hb hv.2 (fun i hi x hx =>
      (he i hi x (hx.trans (readDisk_mono A B k hb hl))).symm)).1⟩
  exact ⟨congrArg (readDisk A B k) (le_antisymm (attempt_le q A B k hw) hl),hm⟩

#print axioms attempt_le
#print axioms attempt_spec
#print axioms attempt_meas
#print axioms region_meas
#print axioms readDisk_mono
#print axioms region_inner
#print axioms region_local
end Paper1Tail.Planar
end
