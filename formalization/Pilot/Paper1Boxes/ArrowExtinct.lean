import Pilot.Paper1Boxes.ArrowLaw

/-! A stationary count of infinite histories excludes a merger. Finite
changes of the arrows along one diagonal then exclude two infinite histories
at any fixed positive separation. A countable family of translates has to
have zero probability at each site. -/
open Finset MeasureTheory ProbabilityTheory Paper1Full.Resampling
open scoped Classical ENNReal
noncomputable section
namespace Paper1.Boxes.Arrow
set_option maxHeartbeats 1600000
variable {d : ℕ} {u v x y : Grid d}

def toggle (x y : Grid d) (a : Bool × Bool) (z : Grid d) :=
  if z = x then !a.1 else if z = y then a.2 else false

theorem force_pair (L : Grid d →+ ℤ) (hu : L u = 1) (hv : L v = 1)
    (hne : y ≠ x) (hl : L y = L x)
    (h : ∀ᵐ w ∂law d, ¬ (w ∈ incoming u v x true ∧ w ∈ incoming u v y false)) :
    ∀ᵐ w ∂law d, ¬ (alive u v w x ∧ alive u v w y) := by
  have hall : ∀ᵐ w ∂law d, ∀ a : Bool × Bool,
      ¬ (flip (toggle x y a) w ∈ incoming u v x true ∧
         flip (toggle x y a) w ∈ incoming u v y false) :=
    ae_all_iff.mpr (fun a => (flip_preserving (toggle x y a)).quasiMeasurePreserving.ae h)
  filter_upwards [hall] with w hw
  rintro ⟨hx,hy⟩
  let a := (w x,w y)
  have ht (z) (hz : L z < L x) : w z = flip (toggle x y a) w z := by
    have hn : z ≠ x := fun he => (ne_of_lt hz) (congrArg L he)
    have hm : z ≠ y := fun he => (ne_of_lt hz) ((congrArg L he).trans hl)
    simp [flip,toggle,hn,hm]
  apply hw a
  refine ⟨⟨(alive_past L hu hv x ht).mp hx,?_⟩,
    ⟨(alive_past L hu hv y (fun z hz => ht z (by rwa [hl] at hz))).mp hy,?_⟩⟩
  · cases he : w x <;> simp [flip,toggle,a,he]
  · cases he : w y <;> simp [flip,toggle,a,hne,he]

theorem separated_histories (L : Grid d →+ ℤ) (hu : L u = 1) (hv : L v = 1)
    (hne : u ≠ v) (n : ℕ) (x : Grid d) :
    ∀ᵐ w ∂law d, ¬ (alive u v w x ∧ alive u v w (x + (n+1) • (u-v))) := by
  induction n generalizing x with
  | zero =>
    rw [zero_add,one_smul]
    apply force_pair L hu hv
    · exact fun he => hne (sub_eq_zero.mp (add_eq_left.mp he))
    · rw [map_add,map_sub,hu,hv,sub_self,add_zero]
    · have he := no_collision u v (x+u)
      rw [add_sub_cancel_right,add_sub_assoc] at he
      rw [ae_iff]
      simpa only [not_not,Set.setOf_and,Set.setOf_mem_eq] using he
  | succ n ih =>
    apply force_pair L hu hv
    · intro he
      have hz := add_eq_left.mp he
      apply hne
      funext j
      have hcoord := congrFun hz j
      simp only [Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,nsmul_eq_mul] at hcoord
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcoord).resolve_left (by positivity))
    · rw [map_add,map_nsmul,map_sub,hu,hv,sub_self,smul_zero,add_zero]
    · filter_upwards [ih (x+u)] with w hw
      rintro ⟨ha,hb⟩
      apply hw
      refine ⟨forward_u ha.1 ha.2,?_⟩
      have he : x + (n+1+1) • (u-v) + v = x+u+(n+1) • (u-v) := by
        rw [succ_nsmul]; abel
      rw [← he]
      exact forward_v hb.1 hb.2

theorem extinction (L : Grid d →+ ℤ) (hu : L u = 1) (hv : L v = 1)
    (hne : u ≠ v) : ∀ᵐ w ∂law d, ∀ x, ¬ alive u v w x := by
  rw [ae_all_iff]
  intro x
  let z (n : ℕ) := x + n • (u-v)
  let S (n : ℕ) := {w | alive u v w (z n)}
  have hm (n) : MeasurableSet (S n) := alive_meas u v _
  have he (n) : law d (S n) = law d {w | alive u v w x} := by
    have hh : translate (z n-x) ⁻¹' {w | alive u v w x} = S n := by
      ext w
      simp [S,alive_shift]
    rw [← hh]
    exact (translate_preserving _).measure_preimage (alive_meas u v x).nullMeasurableSet
  have hd (n m : ℕ) (hlt : n < m) : AEDisjoint (law d) (S n) (S m) := by
    obtain ⟨k,hk⟩ : ∃ k, m = n + (k+1) := ⟨m-n-1,by omega⟩
    have hz : z m = z n + (k+1) • (u-v) := by rw [hk]; simp only [z,add_smul,add_assoc]
    have h := separated_histories L hu hv hne k (z n)
    rw [← hz,ae_iff] at h
    unfold AEDisjoint
    simpa only [not_not,Set.setOf_and,Set.setOf_mem_eq,S] using h
  have hh : Pairwise (Function.onFun (AEDisjoint (law d)) S) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hd i j hlt
    · exact (hd j i hgt).symm
  have ht := measure_iUnion₀ hh (fun n => (hm n).nullMeasurableSet)
  simp_rw [he] at ht
  rw [ae_iff]
  simp only [not_not]
  apply Classical.byContradiction
  intro hnezero
  exact measure_ne_top (law d) (⋃ n, S n) (ht.trans (ENNReal.tsum_const_eq_top_of_ne_zero (α:=ℕ) hnezero))

#print axioms toggle
#print axioms force_pair
#print axioms separated_histories
#print axioms extinction
end Paper1.Boxes.Arrow
end
