import Pilot.Paper1Boxes.ExactKernel
import Pilot.Paper1Boxes.RootedPartition

/-! Exact covariance on the lattice, including positions never contained
in one core or exterior group. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1.Boxes.Reference Paper1.Boxes.RandomFilling Paper1.Boxes.CoreLabels
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Mixed
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {d n p q k : ℕ}

theorem extend_sum (φ : ℝ) (y : Axis d n → ℝ) (hs : 2 * ∑ j, y j = -(φ*(1-φ))) :
    HasSum (extend φ y) 0 := by
  have h (j : Axis d n) : HasSum (fun z => y j * orient z (representative d n j)) (2*y j) := by
    let x := representative d n j
    have hp : HasSum (fun z => if z = x then (1:ℝ) else 0) 1 := by
      simpa [eq_comm] using hasSum_ite_eq x (1:ℝ)
    have hm : HasSum (fun z => if -z = x then (1:ℝ) else 0) 1 := by
      simpa only [neg_eq_iff_eq_neg] using hasSum_ite_eq (-x) (1:ℝ)
    convert (hp.add hm).mul_left (y j) using 1
    ring
  have hc : HasSum (coeff (representative d n) y) (∑ j, 2*y j) := by
    exact hasSum_sum (fun j _ => h j)
  have hz : HasSum (fun z : Grid d => if z = 0 then φ*(1-φ) else 0) (φ*(1-φ)) := by
    simpa [eq_comm] using hasSum_ite_eq (0 : Grid d) (φ*(1-φ))
  rw [← mul_sum,hs] at hc
  simpa only [extend,add_neg_cancel] using hz.add hc

theorem extend_support (φ : ℝ) (y : Axis d n → ℝ) : (Function.support (extend φ y)).Finite := by
  apply (insert 0 (offsets d n)).finite_toSet.subset
  intro h hh
  by_contra he
  simp only [mem_coe,mem_insert,not_or] at he
  exact hh (extend_off φ y h he.1 he.2)

theorem moment_outside {W S : Type} [Fintype S] [DecidableEq S]
    (f : W → S → Site d n) (P : Finset S → ℝ) (φ : ℝ) (h : Grid d)
    (ho : h ∉ offsets d n) (w : W) (i : S) :
    moment (fun v j t => (f v j t : ℤ)) P φ h w i = 0 := by
  apply sum_eq_zero
  intro j _
  exact if_neg (fun e => ho ((mem_offsets h).mpr ⟨f w i,f w j,e⟩))

abbrev Alphabet (d n q : ℕ) := Mark Dense.Input (Site d n) (Fin q)

theorem sample [MeasurableSpace (Finset (Site d n))] [MeasurableSingletonClass (Finset (Site d n))]
    [MeasurableSpace (Finset (Fin q))] [MeasurableSingletonClass (Finset (Fin q))]
    (hd : 2 ≤ d) (hq : 2 ≤ q) (hb : 2*OldGroups.diameter q+2*q ≤ n)
    (hk : 2 ≤ k) (hs : k+2 ≤ n^d) (hp : p ≤ q)
    (he : (k:ℝ)/(n:ℝ)^d = (p:ℝ)/q) (y : Axis d n → ℝ) :
    let φ := (k:ℝ)/(n:ℝ)^d
    y ∈ intrinsicInterior ℝ (boxMap d n φ (representative d n) '' {a | Legal k φ a}) →
    ∃ (ρ : Measure (Alphabet d n q)) (_ : IsProbabilityMeasure ρ)
      (Y : (Grid d → Alphabet d n q) → Bool),
      Readable (iid ρ (Grid d)) Y ∧ (∫ z, realBit Y z ∂iid ρ (Grid d)) = φ ∧
      kernel ρ Y φ = extend φ y := by
  intro φ hy
  obtain ⟨B,E,P,hB,hE,hr,ht,hc,hP,hcov⟩ := Dense.corrected_partition hd hq hb hk hs hp he y hy
  have hQ : Legal p φ (uniform p : Finset (Fin q) → ℝ) := by
    unfold φ
    rw [he]
    simpa only [Fintype.card_fin] using uniform_legal (S:=Fin q) (k:=p)
      (by simpa using hp) (by simp; omega)
  let r : Site d n := fun _ => ⟨0,by omega⟩
  let s : Fin q := ⟨0,by omega⟩
  let ρ := Dense.law.prod ((law hP).prod (law hQ))
  let Y := output (coreSites d n) (shapeSites id) r s B E
  obtain ⟨hy',hm,hpair⟩ := statistics r s hP hQ hB hE hr ht hc
  refine ⟨ρ,inferInstance,Y,hy',hm,full_kernel y (measurable_to_countable' hy'.1) hm ?_ ?_⟩
  · intro j
    rw [hpair]
    simp only [Fintype.sum_unique]
    have he' : (p:ℝ)/q = φ := he.symm
    have h := congrFun hcov j
    simp only [Pi.add_apply,coreAt,exteriorAt,he'] at h
    exact h
  · intro h ho
    rw [hpair]
    have hu (w : Unit) (i : Site d n) : moment (coreSites d n) P φ h w i = 0 :=
      moment_outside (fun _ : Unit => id) P φ h ho w i
    have hv (w : Shape d n q) (i : Fin q) :
        moment (shapeSites (id : Shape d n q → Shape d n q)) (uniform p) φ h w i = 0 :=
      moment_outside (fun f : Shape d n q => fun j => f j) (uniform p) φ h ho w i
    refine Eq.trans (congrArg₂ (fun x y : ℝ => x + y) ?_ ?_) (add_zero (0:ℝ))
    · refine sum_eq_zero fun w _ => sum_eq_zero fun i _ => ?_
      exact (congrArg (fun t => partMass (Dense.source d) B w i * t) (hu w i)).trans (mul_zero _)
    · refine sum_eq_zero fun w _ => sum_eq_zero fun i _ => ?_
      exact (congrArg (fun t => partMass (Dense.source d) E w i * t) (hv w i)).trans (mul_zero _)

#print axioms extend_sum
#print axioms extend_support
#print axioms moment_outside
#print axioms sample
end Paper1.Boxes.Mixed
end
