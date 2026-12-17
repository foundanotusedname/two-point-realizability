import Pilot.Paper2Full.RadialPhase
import Pilot.Paper2Full.RadialTemplate

/-! Exactly m M^d labelled trial sites in the half-open physical window.
The phase and the clearance do not depend on M. -/
open Matrix Set Metric Filter MeasureTheory Paper3.PoissonMarked Paper2.Period
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1800000
variable {d m : ℕ} [Nonempty (Fin d)] [Nonempty (Fin m)]

theorem trial_sites {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ} (hv : generic V) :
    ∃ (u : Fin d → ℝ) (δ : ℝ), 0 < δ ∧ ∀ M : ℕ,
      ∃ g : Fin (m*M^d) ↪ (Fin m × (Fin d → ℤ)),
      ∀ i, ball (euclideanPoint V u (g i)) δ ⊆ latticeBox (basis V) M := by
  let A := basis V
  have ha : IsUnit A.det := prefix_invertible V hv
  let w (a : Fin m) := A⁻¹ *ᵥ offset V a
  obtain ⟨u,k,δ,hδ,hclear⟩ := motif_clearance A w
  refine ⟨u,δ,hδ,fun M => ⟨cellLabels k M,?_⟩⟩
  intro i
  let e : Fin (m*M^d) ≃ (Fin m × (Fin d → Fin M)) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_fun] :
      Fintype.card (Fin m × (Fin d → Fin M)) = m*M^d)).symm
  let a := (e i).1
  let t := (e i).2
  let z : Fin d → ℤ := fun j => ((t j).val:ℤ) + k a j
  let c := euclideanPoint V u (a,z)
  have hc : coordinates A c = ((fun j => (z j:ℝ)) + u) + w a := by
    change A⁻¹ *ᵥ (A *ᵥ ((fun j => (z j:ℝ)) + u) + offset V a) = _
    rw [mulVec_add,mulVec_mulVec,Matrix.nonsing_inv_mul _ ha,one_mulVec]
  change ball c δ ⊆ latticeBox A M
  intro x hx
  have hy : x - c ∈ ball (0 : Space d) δ := by
    rw [mem_ball,dist_zero_right,← dist_eq_norm]
    exact hx
  have he : coordinates A x = coordinates A (x-c) + coordinates A c := by
    rw [← coordinates_add,sub_add_cancel]
  change coordinates A x ∈ univ.pi (fun _ => Ico (0:ℝ) (M:ℝ))
  intro j _
  have hh := hclear _ hy a j
  have hub : ((t j).val:ℝ) + 1 ≤ (M:ℝ) := by
    exact_mod_cast (show (t j).val + 1 ≤ M from (t j).isLt)
  have hlb : (0:ℝ) ≤ ((t j).val:ℝ) := by positivity
  rw [he,hc]
  simp only [Pi.add_apply,z,Int.cast_add,Int.cast_natCast,mem_Ico]
  constructor <;> linarith only [hh.1,hh.2,hub,hlb]

omit [Nonempty (Fin d)] [Nonempty (Fin m)] in
theorem box_normalization {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ} (hv : generic V)
    {M : ℕ} (hM : 0 < M) :
    volume (latticeBox (basis V) M) ≠ ∞ ∧ 0 < volume (latticeBox (basis V) M) ∧
    ((m*M^d:ℕ):ℝ) / (volume (latticeBox (basis V) M)).toReal = (m:ℝ) / |(basis V).det| := by
  have ha : IsUnit (basis V).det := prefix_invertible V hv
  have hp : 0 < |(basis V).det| := abs_pos.mpr ha.ne_zero
  rw [latticeBox_volume _ ha]
  refine ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_pos.mpr (by positivity),?_⟩
  rw [ENNReal.toReal_ofReal (by positivity),Nat.cast_mul,Nat.cast_pow]
  exact mul_div_mul_right _ _ (by positivity : (M:ℝ)^d ≠ 0)

#print axioms trial_sites
#print axioms box_normalization
end Paper2.Selection
end
