import Pilot.Paper1Tail.QuartetSpinBalance
import Pilot.Paper1Tail.QuartetSpinFactor

/-! A balanced partition with local certificates yields a translation-equivariant
binary iid factor. Its original reading radius keeps exactly the same tails. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1.Boxes
open Paper1.Boxes.Greedy Paper1.Boxes.Mixed
noncomputable section
namespace Paper1Tail.QuartetSpin
set_option maxHeartbeats 1700000
variable {d : ℕ} {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
  {ν : Measure A} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {read : (Grid d → A) → Ω} {key : Ω → Grid d → Grid d} {sign : Ω → Grid d → ℝ}
  {move : Grid d → Ω → Ω} {r : Ω → ℕ}

theorem balanced_factor (hp : MeasurePreserving read (iid ν (Grid d)) μ)
    (hk : Measurable key) (hm : Measurable sign)
    (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1)
    (hr : ∀ b w, read (shift b w) = move b (read w))
    (hk' : ∀ ω b x, key ω (b+x) = b + key (move b ω) x)
    (hs' : ∀ ω b x, sign ω (b+x) = sign (move b ω) x)
    (hl : ∀ᵐ a ∂iid ν (Grid d), key (read a) 0 ∈ box d (r (read a)) ∧
      ∀ a', (∀ i ∈ box d (r (read a)), a i = a' i) →
        r (read a) = r (read a') ∧ key (read a) 0 = key (read a') 0 ∧ sign (read a) 0 = sign (read a') 0)
    (hrm : Measurable r)
    (hg : ∀ᵐ ω ∂μ, ∃ S : Finset (Grid d), (∀ y, y ∈ S ↔ key ω 0 = key ω y) ∧
      S.card ≤ 4 ∧ ∑ y ∈ S, sign ω y = 0) :
    let Y := site read key sign
    let C := kernel (ν.prod fair) Y (1/2)
    let R := radius read r
    Measurable Y ∧ Measurable R ∧
    (∀ b, MeasurePreserving (shift b) ((iid (ν.prod fair) (Grid d)).map (process Y))
      ((iid (ν.prod fair) (Grid d)).map (process Y))) ∧
    (∀ᵐ w ∂iid (ν.prod fair) (Grid d), ∀ w', (∀ i ∈ box d (R w), w i = w' i) →
      R w = R w' ∧ Y w = Y w') ∧
    (∀ s : ℝ, (iid (ν.prod fair) (Grid d)).real {w | s < (R w : ℝ)} = μ.real {ω | s < (r ω : ℝ)}) ∧
    (∫ w, realBit Y w ∂iid (ν.prod fair) (Grid d)) = 1/2 ∧
    (∀ y, C y = (∫ ω, signedPair key sign 0 y ω ∂μ) / 4) ∧
    Summable C ∧ (∑' y, C y) = 0 ∧
    ((Function.support C).Finite → FinitaryCovariance (1/2) C) := by
  intro Y C R
  have hy := site_meas hp hk hm
  have hc : C = fun y => (∫ ω, signedPair key sign 0 y ω ∂μ) / 4 :=
    site_kernel hp hk hm hs hr hk' hs'
  have ht : HasSum C 0 := hc.symm ▸ balanced_covariance μ hk hm hs hg
  refine ⟨hy,(radius_preserving hp hrm).measurable,stationary_process _ hy,
    site_certificate hl,radius_tail_real hp hrm,site_mean hp hk hm hs,congrFun hc,
    ht.summable,ht.tsum_eq,?_⟩
  intro hfin
  exact finitary_of_readable hfin ht (readable hp hk hm hl) (site_mean hp hk hm hs) rfl

#print axioms balanced_factor
end Paper1Tail.QuartetSpin
end
