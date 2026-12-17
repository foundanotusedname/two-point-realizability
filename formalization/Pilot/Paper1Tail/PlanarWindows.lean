import Pilot.Paper1Tail.PlanarCenters

/-! Deterministic work disks. The surplus of one disk over the next
covers every path to be tested in that next disk. -/
open MeasureTheory Set Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar
variable {I : Type} (q : I → Plane) (A B : ℝ) (k t : ℕ)

def depthAt (i : ℕ) := t*(k-i+1)

def readDisk := (A+2*t)*(B*100^k)

def workDisk : ℕ → ℝ
  | 0 => readDisk A B k t
  | i+1 => readDisk A B k t - 2*(depthAt k t i : ℝ)*(B*100^i)

def badRow (i : ℕ) := {r : ℕ → I → ℝ | ∃ x, dist (q x) 0 ≤ workDisk A B k t (i+1) ∧
  descends (conflict q B i) (mesh q B r i) (r i) (depthAt k t i) x}

def passes (r : ℕ → I → ℝ) := ∀ i ≤ k, r ∉ badRow q A B k t i

theorem badRow_meas [Countable I] (i : ℕ) : MeasurableSet (badRow q A B k t i) := by
  simp only [badRow,Set.setOf_exists,Set.setOf_and]
  refine MeasurableSet.iUnion fun x => MeasurableSet.inter ?_ (descends_meas q B _ i _ x)
  by_cases h : dist (q x) 0 ≤ workDisk A B k t (i+1) <;> simp [h]

theorem passes_meas [Countable I] : MeasurableSet {r | passes q A B k t r} := by
  simp only [passes,Set.setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (badRow_meas q A B k t i).compl

variable {B} (hb : 0 ≤ B)
include hb

theorem workDisk_le (i : ℕ) : workDisk A B k t i ≤ readDisk A B k t := by
  cases i with
  | zero => exact le_rfl
  | succ i => rw [workDisk]; exact sub_le_self _ (by positivity)

theorem workDisk_step (i : ℕ) (hi : i ≤ k) :
    workDisk A B k t (i+1) + (depthAt k t i : ℝ)*(B*100^i) ≤ workDisk A B k t i := by
  rw [workDisk]
  cases i with
  | zero => rw [workDisk]; linarith [show 0 ≤ (depthAt k t 0 : ℝ)*(B*100^0) by positivity]
  | succ i =>
    have hl : 2 * depthAt k t i ≤ depthAt k t (i+1) * 100 := by
      unfold depthAt
      rw [← mul_assoc,Nat.mul_comm 2 t,Nat.mul_assoc,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    have he : 2 * (depthAt k t i : ℝ) ≤ (depthAt k t (i+1) : ℝ) * 100 := by exact_mod_cast hl
    rw [workDisk,pow_succ]
    linarith [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ B*100^i)]

theorem workDisk_inner (i : ℕ) (hi : i ≤ k+1) : A*(B*100^k) ≤ workDisk A B k t i := by
  induction hi using Nat.decreasingInduction with
  | self => simp only [workDisk,depthAt,readDisk,Nat.sub_self,zero_add,mul_one]
            linarith
  | of_succ i hi ih =>
    have hm := workDisk_step A k t hb i (by omega)
    linarith [show 0 ≤ (depthAt k t i : ℝ)*(B*100^i) by positivity]

theorem passes_local {r u : ℕ → I → ℝ} (hr : passes q A B k t r)
    (he : ∀ i ≤ k, ∀ x, dist (q x) 0 ≤ readDisk A B k t → r i x = u i x) :
    passes q A B k t u ∧ (∀ i ≤ k+1, ∀ x, dist (q x) 0 ≤ A*(B*100^k) →
      (mesh q B r i x ↔ mesh q B u i x)) := by
  letI := PseudoMetricSpace.induced q inferInstance
  have h (i : ℕ) (hi : i ≤ k+1) : (∀ j < i, u ∉ badRow q A B k t j) ∧
      (∀ x, dist (q x) 0 ≤ workDisk A B k t i → (mesh q B r i x ↔ mesh q B u i x)) := by
    induction i with
    | zero => exact ⟨fun _ hj => by omega,fun _ _ => Iff.rfl⟩
    | succ i ih =>
      have hi' : i ≤ k := by omega
      obtain ⟨hc,hm⟩ := ih (by omega)
      have hx (x : I) (hd : dist (q x) 0 ≤ workDisk A B k t (i+1)) :
          (mesh q B r (i+1) x ↔ mesh q B u (i+1) x) ∧
          ¬descends (conflict q B i) (mesh q B u i) (u i) (depthAt k t i) x := by
        have hw (y : I) (hy : dist x y ≤ (depthAt k t i:ℝ)*(B*100^i)) :
            (mesh q B r i y ↔ mesh q B u i y) ∧ r i y = u i y := by
          change dist (q x) (q y) ≤ _ at hy
          have hb' : dist (q y) 0 ≤ workDisk A B k t i := by
            linarith [workDisk_step A k t hb i hi',dist_triangle (q y) (q x) 0,dist_comm (q x) (q y)]
          exact ⟨hm y hb',he i hi' y (hb'.trans (workDisk_le A k t hb i))⟩
        have hn : ¬descends (conflict q B i) (mesh q B r i) (r i) (depthAt k t i) x :=
          fun hh => hr i hi' ⟨x,hd,hh⟩
        have hp : 0 ≤ B*100^i := by positivity
        have hE : ∀ a b, conflict q B i a b → dist a b ≤ B*100^i := fun _ _ h => h
        exact ⟨chosen_local _ _ _ _ _ hp hE _ x hn hw,
          mt (trial_local _ _ _ _ _ hp hE _ x hw).2.mpr hn⟩
      refine ⟨fun j hj => ?_,fun x hd => (hx x hd).1⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
      · exact hc j h
      · rintro ⟨x,hd,hx'⟩
        exact (hx x hd).2 hx'
  exact ⟨fun j hj => (h _ le_rfl).1 j (by omega),fun i hi x hd => (h i hi).2 x
    (hd.trans (workDisk_inner A k t hb i hi))⟩

#print axioms badRow_meas
#print axioms passes_meas
#print axioms workDisk_le
#print axioms workDisk_step
#print axioms workDisk_inner
#print axioms passes_local
end Paper1Tail.Planar
end
