import Pilot.Paper1Tail.QuartetEdges

/-! Each unordered edge splits its intensity equally between the two
orientations. The total unoriented mass at the origin equals its probability
of lying outside the reserved tiles. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.AnchorDensity Paper1Full.RiskSummability Paper1Tail.Reserve
noncomputable section
namespace Paper1Tail.Pairing
variable {d : ℕ} (D : Finset (Grid d))

def baseRate (z : Grid d) := (law d).real (edge D 0 z) / 2

theorem baseRate_nonneg (z : Grid d) : 0 ≤ baseRate D z := div_nonneg measureReal_nonneg (by norm_num)

theorem baseRate_zero : baseRate D 0 = 0 := by simp [baseRate,edge]

theorem baseRate_even (z : Grid d) : baseRate D (-z) = baseRate D z := by
  have he : edge D 0 z = edge D z 0 := Set.ext fun _ => ⟨edge_symm D,edge_symm D⟩
  have hh := edge_shift D 0 (-z) z
  rw [add_zero,add_neg_cancel] at hh
  rw [baseRate,baseRate,he,hh,(sample_shift z).measureReal_preimage (edge_meas _ _ _).nullMeasurableSet]

theorem baseRate_mass (hd : 0 < d) :
    HasSum (baseRate D) ((law d).real {ω | free D ω 0} / 2) := by
  have hdis : Pairwise (fun x y => Disjoint (edge D 0 x) (edge D 0 y)) :=
    fun _ _ hn => Set.disjoint_left.mpr fun _ hx hy => hn (edge_unique D hx hy)
  have huv : (⋃ z, edge D 0 z) =ᵐ[law d] {ω | free D ω 0} := by
    filter_upwards [perfect_off_tiles D hd] with ω hω
    apply propext
    change ω ∈ (⋃ z, edge D 0 z) ↔ free D ω 0
    rw [Set.mem_iUnion,hω]
    exact ⟨by rintro ⟨y,hy⟩; exact ⟨y,hy,fun _ hz => edge_unique D hz hy⟩,ExistsUnique.exists⟩
  have hsum : (∑' z, law d (edge D 0 z)) = law d {ω | free D ω 0} := by
    rw [← measure_iUnion hdis (edge_meas D 0),measure_congr huv]
  have hs : Summable (fun z => (law d).real (edge D 0 z)) :=
    ENNReal.summable_toReal (by rw [hsum]; exact measure_ne_top _ _)
  have he : (∑' z, (law d).real (edge D 0 z)) = (law d).real {ω | free D ω 0} := by
    simp only [measureReal_def]
    rw [← ENNReal.tsum_toReal_eq (fun z => measure_ne_top (law d) (edge D 0 z)),hsum]
  rw [← he]
  exact hs.hasSum.div_const 2

#print axioms baseRate_nonneg
#print axioms baseRate_zero
#print axioms baseRate_even
#print axioms baseRate_mass
end Paper1Tail.Pairing
end
