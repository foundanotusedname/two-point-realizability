import Pilot.Paper1Tail.PlanarChampion
import Pilot.Paper1Tail.PlanarExitMass

/-! A single shared lottery, indexed by the parent, is sampled using
offsets from that parent. The survivors and exits agree pointwise with
the events used in the four-color product identity. -/
open MeasureTheory Set Paper1Phase.FluxReal Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {P : Type} [AddCommGroup P] (U : ℕ → P → P) (S : ℕ → P → Finset P)
  (w : ℕ → P → P → ℝ) (c : Fin 4) (u : Pool P)

def winner (n : ℕ) (y : P) := y + table 0 (S n y) (w n y) (u (c,n,y))

def boss (x : P) (n : ℕ) := branch U (n+1) x

def childOffset (x : P) (n : ℕ) := branch U n x - boss U x n

def lineTable (x : P) (n : ℕ) := S n (boss U x n)

def lineWeights (x : P) (n : ℕ) := w n (boss U x n)

def endLevel (x : P) := slot (boss U x) (childOffset U x) (lineTable U S x) (lineWeights U w x) c u

omit [AddCommGroup P] in
theorem pool_interval [Countable P] : ∀ᵐ u ∂poolLaw P, ∀ i, u i ∈ Ico (0:ℝ) 1 := by
  refine ae_all_iff.mpr fun i => ?_
  have hp : MeasurePreserving (fun z : Pool P => z i) (poolLaw P) uniform :=
    ⟨measurable_pi_apply i,eval_law uniform i⟩
  exact hp.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ico)

variable (hu : ∀ i, u i ∈ Ico (0:ℝ) 1)
include hu

theorem winner_mem {n : ℕ} {y : P} (hz : 0 < ∑ i ∈ S n y, w n y i) :
    winner S w c u n y - y ∈ S n y := by
  rw [winner,add_sub_cancel_left]
  exact (table_mem 0 _ _ hz (hu (c,n,y))).1

variable (x : P) (hz : ∀ n, 0 < ∑ i ∈ lineTable U S x n, lineWeights U w x n i)
include hz

theorem winner_iff (n : ℕ) : winner S w c u n (branch U (n+1) x) = branch U n x ↔
    readLine (boss U x) c u n ∈ promoted (childOffset U x n) (lineTable U S x n) (lineWeights U w x n) := by
  rw [readLine,promoted_iff _ 0 _ _ (hz n) (hu (c,n,boss U x n))]
  change boss U x n + table 0 (lineTable U S x n) (lineWeights U w x n) (u (c,n,boss U x n)) =
    branch U n x ↔ _
  rw [add_comm,← eq_sub_iff_add_eq]
  rfl

theorem active_iff (n : ℕ) : active U (winner S w c u) x n ↔
    readLine (boss U x) c u ∈ survives (childOffset U x) (lineTable U S x) (lineWeights U w x) n := by
  exact ⟨fun h j hj => (winner_iff U S w c u hu x hz j).mp (h j (Finset.mem_range.mp hj)),
    fun h j hj => (winner_iff U S w c u hu x hz j).mpr (h j (Finset.mem_range.mpr hj))⟩

theorem retiring_iff (n : ℕ) : retiring U (winner S w c u) x n ↔
    u ∈ leaves (boss U x) (childOffset U x) (lineTable U S x) (lineWeights U w x) c n :=
  and_congr (active_iff U S w c u hu x hz n) (not_congr (active_iff U S w c u hu x hz (n+1)))

theorem retiring_level {n : ℕ} (h : retiring U (winner S w c u) x n) : endLevel U S w c u x = n :=
  ((leaves_iff _ _ _ _ c n u).mp ((retiring_iff U S w c u hu x hz n).mp h)).1

#print axioms pool_interval
#print axioms winner_mem
#print axioms winner_iff
#print axioms active_iff
#print axioms retiring_iff
#print axioms retiring_level
end Paper1Tail.Planar
end
