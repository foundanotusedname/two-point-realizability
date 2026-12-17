import Pilot.Paper1Boxes.BoxFactor
import Pilot.Paper1Boxes.Stopping

/-! Paper 1, Proposition on exact correction on rational boxes. The
finitary witness includes a disjoint measurable family of local stopping
certificates for all integer radii. The same rule is applied at every site. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1.Boxes.Mixed
open scoped Classical
noncomputable section
namespace Paper1.Boxes
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {d n k p q : ℕ}

def process {A : Type} (Y : (Grid d → A) → Bool) (z : Grid d → A) (i : Grid d) : Bool :=
  Y (shift i z)

theorem process_shift {A : Type} (Y : (Grid d → A) → Bool) (z : Grid d → A) (h : Grid d) :
    process Y (shift h z) = shift h (process Y z) := by
  funext i
  exact congrArg Y (show shift i (shift h z) = shift (h+i) z by funext j; simp [shift,add_assoc])

theorem stationary_process {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {Y : (Grid d → A) → Bool} (hY : Measurable Y) (h : Grid d) :
    MeasurePreserving (shift h) ((iid μ (Grid d)).map (process Y))
      ((iid μ (Grid d)).map (process Y)) := by
  have hm : Measurable (process Y) := measurable_pi_lambda _ (fun i => hY.comp (shift_meas i))
  have hp : MeasurePreserving (shift h) (iid μ (Grid d)) (iid μ (Grid d)) :=
    ⟨shift_meas _,injective_law μ _ (fun _ _ e => add_left_cancel e)⟩
  refine ⟨shift_meas _,?_⟩
  have he : shift h ∘ process Y = process Y ∘ shift h := funext (fun z => (process_shift Y z h).symm)
  rw [Measure.map_map (shift_meas h) hm,he,← Measure.map_map hm hp.measurable,hp.map_eq]

def FinitaryCovariance (φ : ℝ) (C : Grid d → ℝ) : Prop :=
  (Function.support C).Finite ∧ Summable C ∧ (∑' h, C h) = 0 ∧
  ∃ (A : Type) (_ : MeasurableSpace A) (μ : Measure A) (_ : IsProbabilityMeasure μ)
    (Y : (Grid d → A) → Bool) (H : ℕ → Bool → Set (Grid d → A)),
    Measurable Y ∧ (∀ z h, process Y (shift h z) = shift h (process Y z)) ∧
    (∀ h, MeasurePreserving (shift h) ((iid μ (Grid d)).map (process Y))
      ((iid μ (Grid d)).map (process Y))) ∧ (∀ r b, MeasurableSet (H r b)) ∧
    (∀ᵐ z ∂iid μ (Grid d), ∃ r b, z ∈ H r b) ∧
    (∀ z r b t c, z ∈ H r b → z ∈ H t c → r = t ∧ b = c) ∧
    (∀ z r b, z ∈ H r b → ∀ z', (∀ i ∈ box d r, z i = z' i) → z' ∈ H r b ∧ Y z' = b) ∧
    (∀ i, (∫ z, realBit Y (shift i z) ∂iid μ (Grid d)) = φ) ∧
    (∀ i j, (∫ z, realBit Y (shift i z) * realBit Y (shift j z) ∂iid μ (Grid d)) - φ^2 = C (j-i))

theorem finitary_of_readable {A : Type} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {Y : (Grid d → A) → Bool} {φ : ℝ} {C : Grid d → ℝ}
    (hs : (Function.support C).Finite) (ht : HasSum C 0)
    (hr : Readable (iid μ (Grid d)) Y)
    (hm : (∫ z, realBit Y z ∂iid μ (Grid d)) = φ) (hc : kernel μ Y φ = C) :
    FinitaryCovariance φ C := by
  let Z := Stopping.version μ Y
  have hy : Measurable Y := measurable_to_countable' hr.1
  have hz : Measurable Z := Stopping.version_meas μ Y hy
  have he : Z =ᵐ[iid μ (Grid d)] Y := Stopping.version_eq μ Y hr
  refine ⟨hs,ht.summable,ht.tsum_eq,A,inferInstance,μ,inferInstance,Z,
    fun r b => {z | Stopping.hit μ Y r b z},hz,process_shift Z,stationary_process μ hz,Stopping.hit_meas μ Y hy,
    Stopping.finite μ Y hr,?_,?_,?_,?_⟩
  · exact fun _ _ _ _ _ h h' => Stopping.unique μ Y h h'
  · intro z r b hb z' h
    have hv := Stopping.hit_local μ Y r b h hb
    exact ⟨hv,Stopping.read_hit μ Y hv⟩
  · intro i
    rw [shift_law μ i _ (bit_meas hz)]
    refine Eq.trans (integral_congr_ae ?_) hm
    filter_upwards [he] with z e
    simp only [realBit,e]
  · intro i j
    rw [corr_shift μ _ _ (bit_meas hz) (bit_meas hz),← hc,kernel]
    apply congrArg (fun t => t - φ^2)
    have hp : MeasurePreserving (shift (j-i)) (iid μ (Grid d)) (iid μ (Grid d)) :=
      ⟨shift_meas _,injective_law μ _ (fun _ _ e => add_left_cancel e)⟩
    apply integral_congr_ae
    filter_upwards [he,hp.quasiMeasurePreserving.ae he] with z h h'
    change Z (shift (j-i) z) = Y (shift (j-i) z) at h'
    simp only [realBit,h,h']

theorem interior_realization (hd : 2 ≤ d) (hq : 2 ≤ q) (hb : 2*OldGroups.diameter q+2*q ≤ n)
    (hk : 2 ≤ k) (hs : k+2 ≤ n^d) (hp : p ≤ q)
    (he : (k:ℝ)/(n:ℝ)^d = (p:ℝ)/q) (y : Axis d n → ℝ) :
    let φ := (k:ℝ)/(n:ℝ)^d
    y ∈ intrinsicInterior ℝ (boxMap d n φ (representative d n) '' {a | Legal k φ a}) →
    FinitaryCovariance φ (extend φ y) := by
  intro φ hy
  letI : MeasurableSpace (Finset (Site d n)) := ⊤
  letI : MeasurableSingletonClass (Finset (Site d n)) := ⟨fun _ => trivial⟩
  letI : MeasurableSpace (Finset (Fin q)) := ⊤
  letI : MeasurableSingletonClass (Finset (Fin q)) := ⟨fun _ => trivial⟩
  obtain ⟨ρ,hρ,Y,hr,hm,hc⟩ := sample hd hq hb hk hs hp he y hy
  have hh := (displacement_hull (by omega : 1 ≤ d) (by omega : 4 ≤ n) hk hs y).mp
    (subset_affineSpan ℝ _ (intrinsicInterior_subset hy))
  exact finitary_of_readable (extend_support φ y) (extend_sum φ y hh) hr hm hc

theorem prop_boxes (hd : 2 ≤ d) (hq : 2 ≤ q) (hb : 2*OldGroups.diameter q+2*q ≤ n)
    (hk : 2 ≤ k) (hs : k+2 ≤ n^d) (hp : p ≤ q)
    (he : (k:ℝ)/(n:ℝ)^d = (p:ℝ)/q) (y : Axis d n → ℝ) :
    let φ := (k:ℝ)/(n:ℝ)^d
    let B := boxMap d n φ (representative d n) '' {a | Legal k φ a}
    (y ∈ affineSpan ℝ B ↔ 2 * ∑ j, y j = -(φ*(1-φ))) ∧
    (y ∈ intrinsicInterior ℝ B ↔ ∃ a : Finset (Site d n) → ℝ, Legal k φ a ∧
      (∀ X : Finset (Site d n), X.card = k → 0 < a X) ∧ boxMap d n φ (representative d n) a = y) ∧
    (y ∈ intrinsicInterior ℝ B → FinitaryCovariance φ (extend φ y)) := by
  exact ⟨displacement_hull (by omega) (by omega) hk hs y,
    box_interior hk hs (representative d n) y,interior_realization hd hq hb hk hs hp he y⟩

theorem witness_nonempty (hd : 2 ≤ d) (hq : 2 ≤ q) (hb : 2*OldGroups.diameter q+2*q ≤ n)
    (hk : 2 ≤ k) (hs : k+2 ≤ n^d) (hp : p ≤ q)
    (he : (k:ℝ)/(n:ℝ)^d = (p:ℝ)/q) :
    let φ := (k:ℝ)/(n:ℝ)^d
    FinitaryCovariance φ (extend φ (boxMap d n φ (representative d n) (uniform k))) :=
  interior_realization hd hq hb hk hs hp he _ (uniform_interior hk hs)

theorem half_density_example : ∃ C : Grid 2 → ℝ, FinitaryCovariance (1/2) C := by
  have hr : OldGroups.side 2 ≤ 2 := by
    unfold OldGroups.side
    apply Nat.ceil_le.mpr
    norm_num [Real.sqrt_le_iff]
  have hb : 2*OldGroups.diameter 2+2*2 ≤ 104 := by
    unfold OldGroups.diameter
    omega
  have he : ((5408 : ℕ) : ℝ) / ((104 : ℕ) : ℝ)^2 = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by norm_num
  have h := witness_nonempty (by norm_num : 2 ≤ 2) (by norm_num : 2 ≤ 2) hb
    (by norm_num : 2 ≤ 5408) (by norm_num) (by norm_num) he
  dsimp only at h
  rw [he] at h
  exact ⟨_,by simpa only [Nat.cast_one,Nat.cast_ofNat] using h⟩

#print axioms process
#print axioms process_shift
#print axioms stationary_process
#print axioms FinitaryCovariance
#print axioms half_density_example
#print axioms finitary_of_readable
#print axioms interior_realization
#print axioms prop_boxes
#print axioms witness_nonempty
end Paper1.Boxes
end
