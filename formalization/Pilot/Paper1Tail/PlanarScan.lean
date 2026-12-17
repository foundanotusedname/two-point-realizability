import Pilot.Paper1Tail.PlanarSlotRadius

/-! Scan every level up to and including the latest of the four exits.
The integer coding radius is the maximum of the certified disk floors. -/
open MeasureTheory Finset Paper1Phase.FluxReal Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {G P : Type} (W : ℕ → G → ℝ)

def scan (g : G) (n : ℕ) := (range (n+1)).sup (fun i => ⌊W i g⌋₊)

theorem scan_ge (g : G) {n i : ℕ} (hi : i ≤ n) : ⌊W i g⌋₊ ≤ scan W g n :=
  Finset.le_sup (f:=fun j => ⌊W j g⌋₊) (mem_range.mpr (Nat.lt_succ_of_le hi))

theorem scan_witness (h : ∀ i g, 0 ≤ W i g) (g : G) (n : ℕ) :
    ∃ i ≤ n, (scan W g n : ℝ) ≤ W i g := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup (range (n+1)) (nonempty_range_iff.mpr (by omega))
    (fun j => ⌊W j g⌋₊)
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),by rw [scan,he]; exact Nat.floor_le (h _ _)⟩

theorem scan_local (g g' : G) (n : ℕ) (h : ∀ i ≤ n, W i g = W i g') : scan W g n = scan W g' n := by
  exact Finset.sup_congr rfl fun i hi => congrArg Nat.floor (h i (Nat.le_of_lt_succ (mem_range.mp hi)))

variable [MeasurableSpace G] (hm : ∀ i, Measurable (W i))
include hm

theorem scan_meas : Measurable (fun z : G × ℕ => scan W z.1 z.2) := by
  refine measurable_from_prod_countable (fun n => ?_)
  change Measurable (fun g => scan W g n)
  induction n with
  | zero => simpa [scan] using (hm 0).nat_floor
  | succ n ih =>
    simpa only [scan,range_add_one,sup_insert] using ((hm (n+1)).nat_floor.max ih)

variable {I J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
  [MeasurableSpace I] [MeasurableSingletonClass I] (p : J → P) (i : J → I)
  (s : J → Finset I) (w : J → I → ℝ) (d : G → ℕ → J) (hd : ∀ k, Measurable (fun g => d g k))
include hd

def readRadius (z : G × Pool P) := scan W z.1 (lastCode p i s w d z)

theorem readRadius_meas : Measurable (readRadius W p i s w d) :=
  (scan_meas W hm).comp (measurable_fst.prodMk (lastCode_meas p i s w d hd))

theorem readRadius_tail [DecidableEq I] {μ : Measure G} [IsProbabilityMeasure μ]
    {b B C : ℝ} (hb : 0 < b) (hB : 1 ≤ B) (hC : 1 ≤ C) (hn : ∀ j g, 0 ≤ W j g)
    (hgeo : ∀ᵐ g ∂μ, ∃ a : ℕ → ℝ, (∀ k, i (d g k) ∈ s (d g k)) ∧
      (∀ k, ∀ j ∈ s (d g k), 0 ≤ w (d g k) j) ∧ (∀ k, w (d g k) (i (d g k)) = a k) ∧
      (∀ k, ∑ j ∈ s (d g k), w (d g k) j = a (k+1)) ∧ a 0 ≤ 64*b*B^2 ∧
      (∀ k, b*(B*100^k)^2 ≤ a k))
    (hc : ∀ j t, 0 < t → μ.real {g | t < W j g} ≤ C * (B*100^j/t)^4)
    {t : ℝ} (ht : 0 ≤ t) :
    (μ.prod (poolLaw P)).real {z | t < (readRadius W p i s w d z:ℝ)} ≤
      3*(256*C)*(101*B)^2/(1+t)^2 :=
  pool_radius p i s w d hd hb hB hC W (fun z => (readRadius W p i s w d z:ℝ)) hm
    (Filter.Eventually.of_forall fun z => scan_witness W hn z.1 _) hgeo hc ht

#print axioms scan_ge
#print axioms scan_witness
#print axioms scan_local
#print axioms scan_meas
#print axioms readRadius_meas
#print axioms readRadius_tail
end Paper1Tail.Planar
end
