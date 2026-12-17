import Pilot.Paper1Boxes.GlobalShell

/-! The complement of the actual q-group partition is exactly the set carrying
an n-box label. This identifies its probability with the uncovered mass. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.AnchorDensity Paper1Full.RiskSummability Paper1.Boxes.CoreLabels
open scoped Classical
noncomputable section
namespace Paper1.Boxes.ShellGroups
set_option maxHeartbeats 1400000
variable {d q k D a l n M : ℕ}

theorem coord_core (hn : 0 < n) (he : M*n = k*q) (h : D+q+M*n ≤ l) (x : Grid d) :
    x ∈ core d q k ↔ ∃ (i : Site d M) (j : Site d n),
      x + (fun _ => (D:ℤ)) = coord (embed h i j) := by
  rw [core,← he,cube_mem]
  constructor
  · intro hx
    let t (r : Fin d) := (x r-q).toNat
    have ht (r : Fin d) : t r < M*n := by
      have hxr := hx r
      unfold t
      omega
    let i : Site d M := fun r => ⟨t r/n,(Nat.div_lt_iff_lt_mul hn).mpr (ht r)⟩
    let j : Site d n := fun r => ⟨t r%n,Nat.mod_lt _ hn⟩
    refine ⟨i,j,?_⟩
    funext r
    have hxr := hx r
    have heq : t r/n*n + t r%n = t r := by
      rw [mul_comm,add_comm]
      exact Nat.mod_add_div _ _
    have ht' : (t r : ℤ) = x r-q := Int.toNat_of_nonneg (by omega)
    change x r+D = ((D+q+(t r/n)*n+t r%n:ℕ):ℤ)
    omega
  · rintro ⟨i,j,hij⟩ r
    have hxr := congrFun hij r
    change x r+D = ((D+q+(i r).val*n+(j r).val:ℕ):ℤ) at hxr
    have hu := Nat.mul_le_mul_right n (Nat.succ_le_of_lt (i r).isLt)
    rw [Nat.succ_mul] at hu
    have hv := (j r).isLt
    omega

theorem core_label (hn : 0 < n) (he : M*n = k*q) (hl : 0 < l) (h : D+q+M*n ≤ l)
    (ω : Marks d) (x : Grid d) :
    inCore q k (accepted a D hl ω) x ↔ CoreLabels.inner a hl h (shift x ω) ≠ none := by
  constructor
  · rintro ⟨b,⟨y,p,hy,rfl⟩,hx⟩
    obtain ⟨i,j,heq⟩ := (coord_core hn he h _).mp hx
    have hm := field_move hl hy (embed h i j)
    rw [← heq,show y-coord p+(x-(y-coord p+(fun _ => (D:ℤ)))+(fun _ => (D:ℤ))) = x by abel] at hm
    have ht : CoreLabels.inner a hl h (shift x ω) = some ((),j) :=
      (trim_eq h _ j).mpr ⟨i,hm⟩
    rw [ht]
    simp
  · intro hx
    obtain ⟨⟨w,j⟩,hj⟩ := Option.ne_none_iff_exists'.mp hx
    cases w
    obtain ⟨i,hi⟩ := (trim_eq h _ j).mp hj
    refine ⟨_,⟨x,embed h i j,hi,rfl⟩,(coord_core hn he h _).mpr ⟨i,j,?_⟩⟩
    abel

def exteriorLabels (q n : ℕ) (B : Grid d → Tag d n) (G : Grid d → Finset (Grid d)) :=
  ∀ x, B x = none → x ∈ G x ∧ (G x).card = q ∧
    ∀ y ∈ G x, B y = none ∧ G y = G x ∧ y-x ∈ box d (n-1)

theorem labelled (hd : 2 ≤ d) (hq : 0 < q) (hn : 0 < n) (he : M*n = k*q)
    (hl : 0 < l) (hlen : l = (k+2)*q+2*D) (h : D+q+M*n ≤ l) (hb : 2*D+2*q ≤ n)
    (ω : Marks d) (hsize : q ≤ D*D) :
    ∃ G, exteriorLabels q n (fun x => CoreLabels.inner a hl h (shift x ω)) G := by
  have hp : 0 < D := Nat.pos_of_ne_zero (fun hz => by rw [hz,zero_mul] at hsize; omega)
  obtain ⟨G,hG⟩ := exterior_exists (a:=a) hd hq hp hsize hl hlen ω
  refine ⟨G,?_⟩
  intro x hx
  have hx' : ¬ inCore q k (accepted a D hl ω) x := by rw [core_label hn he hl h]; exact not_not.mpr hx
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

/-- For each mark field the same high-coverage n-box rule extends to an exact
partition of its complement into q-classes. No measurability of the choice of
exterior classes in the mark field is asserted here. -/
theorem arbitrarily_dense (hd : 2 ≤ d) (hq : 0 < q) (hn : 0 < n) (hsize : q ≤ D*D)
    (hb : 2*D+2*q ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M a : ℕ) (B : Marks d → Tag d n), 0 < M ∧ q ∣ M*n ∧ M*n+2*(D+q) < a ∧
      (∀ w i, MeasurableSet {ω | B ω = some (w,i)}) ∧
      Reroot B (coreSites d n) shift (iid uniformMark (Grid d)) ∧
      (iid uniformMark (Grid d)).real {ω | B ω = none} < ε ∧
      (∃ f : (box d (a+(M*n+2*(D+q))) → ℝ) → Tag d n, @Measurable _ _ inferInstance ⊤ f ∧
        ∀ (ω : Marks d) (x : Grid d), B (shift x ω) = f (fun j => ω (x+j.val))) ∧
      ∀ ω, ∃ G, exteriorLabels q n (fun x => B (shift x ω)) G := by
  obtain ⟨M,a,hM,hqM,ha,hl,hm⟩ := high_coverage uniformMark d (D+q) hq hn hε
  have hh : D+q + M*n ≤ M*n+2*(D+q) := by omega
  refine ⟨M,a,CoreLabels.inner a hl hh,hM,hqM,ha,inner_meas a hl hh,
    inner_reroot a hl hh _,hm,inner_decoder d a hl hh,?_⟩
  intro ω
  obtain ⟨k,hk⟩ := hqM
  rw [mul_comm q k] at hk
  have he : M*n + 2*(D+q) = (k+2)*q+2*D := by rw [add_mul]; omega
  exact labelled hd hq hn hk hl he hh hb ω hsize

#print axioms coord_core
#print axioms core_label
#print axioms exteriorLabels
#print axioms labelled
#print axioms arbitrarily_dense
end Paper1.Boxes.ShellGroups
end
