import Pilot.Paper1Tail.QuartetSpinRealization

/-! Joint witness for the measurable finitary factor, its critical tail and
its covariance. The stopping radius and the bit use the very same labels. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1.Boxes Paper1.Boxes.Mixed
open Paper1Tail.QuartetSpin
noncomputable section
namespace Paper1Tail
set_option maxHeartbeats 2600000
variable {d : ℕ}

def CriticalFactor (φ : ℝ) (C : Grid d → ℝ) : Prop :=
  (Function.support C).Finite ∧ HasSum C 0 ∧
  ∃ (A : Type) (_ : MeasurableSpace A) (μ : Measure A) (_ : IsProbabilityMeasure μ)
    (Y : (Grid d → A) → Bool) (R : (Grid d → A) → ℕ) (c : ℝ),
    Measurable Y ∧ Measurable R ∧ (∀ w b, process Y (shift b w) = shift b (process Y w)) ∧
    (∀ b, MeasurePreserving (shift b) ((iid μ (Grid d)).map (process Y))
      ((iid μ (Grid d)).map (process Y))) ∧
    (∀ᵐ w ∂iid μ (Grid d), ∀ w', (∀ i ∈ box d (R w), w i = w' i) → R w = R w' ∧ Y w = Y w') ∧
    0 < c ∧ (∀ s : ℝ, 0 ≤ s → (iid μ (Grid d)).real {w | s < (R w : ℝ)} ≤ c/(1+s)^d) ∧
    (∫ w, realBit Y w ∂iid μ (Grid d)) = φ ∧ kernel μ Y φ = C

namespace Merge
variable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
  {ν : Measure A} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {read : (Grid d → A) → Ω} {key : Ω → Grid d → Grid d} {sign : Ω → Grid d → ℝ}
  {move : Grid d → Ω → Ω} {r : Ω → ℕ} {C : Grid d → ℝ} {c : ℝ}

theorem realize_from_partition (hp : MeasurePreserving read (iid ν (Grid d)) μ)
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
      S.card ≤ 4 ∧ ∑ y ∈ S, sign ω y = 0)
    (hc : 0 < c) (ht : ∀ s : ℝ, 0 ≤ s → μ.real {ω | s < (r ω : ℝ)} ≤ c/(1+s)^d)
    (hf : (Function.support C).Finite) (h0 : C 0 = 1/4)
    (he : ∀ y, y ≠ 0 → (∫ ω, signedPair key sign 0 y ω ∂μ) / 4 = C y) :
    CriticalFactor (1/2) C := by
  obtain ⟨hy,hR,hst,hread,htail,hmean,hcov,hsum,hzero,_⟩ :=
    balanced_factor hp hk hm hs hr hk' hs' hl hrm hg
  have eq : kernel (ν.prod Greedy.fair) (site read key sign) (1/2) = C := by
    funext y
    by_cases hn : y = 0
    · rw [hn,kernel_zero hmean,h0]
      norm_num
    · exact (hcov y).trans (he y hn)
  rw [eq] at hsum hzero
  exact ⟨hf,hzero ▸ hsum.hasSum,A × Bool,inferInstance,ν.prod Greedy.fair,inferInstance,
    site read key sign,QuartetSpin.radius read r,c,hy,hR,process_shift _,hst,hread,hc,
    fun s h => (htail s).trans_le (ht s h),hmean,eq⟩

#print axioms realize_from_partition
end Merge
end Paper1Tail
end
