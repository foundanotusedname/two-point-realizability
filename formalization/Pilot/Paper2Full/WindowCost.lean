import Pilot.Paper2Full.WindowBatch
import Pilot.Paper2Full.LocationMoment
import Pilot.Paper2Full.OrderedEntropy

/-! The conditional relative entropy of an actual subgraph sample on a finite window. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess InformationTheory
open scoped ENNReal NNReal
noncomputable section
namespace Paper2.Rare
open Cox
set_option maxHeartbeats 900000
variable {d : ℕ} {A : Set (Space d)} {l : Space d → ℝ} {ρ : ℝ}

theorem window_representation (hd : 0 < d) (ha : MeasurableSet A)
    (hl : Measurable l) (hp : ∀ x, 0 < l x) (hi : Integrable l (volume.restrict A))
    {s : ℝ≥0} (hs : 0 < s) (he : (∫ x in A, l x) = (s:ℝ)) :
    marginal (law d) (draw l) A =
    (Paper3.PoissonSample.law (location (volume.restrict A) l s) s).map batchCount := by
  haveI : NoAtoms (volume.restrict A) := by
    letI : NeZero d := ⟨hd.ne'⟩
    infer_instance
  haveI := location_diffuse (m:=volume.restrict A) l s
  haveI := location_prob hs hi (fun x => (hp x).le) he
  apply window_batch hd hl ha
  intro B hb
  have h := location_mass (volume.restrict A) l hs hb
  rwa [Measure.restrict_restrict hb] at h

theorem window_cost (hd : 0 < d) (hr : 0 < ρ) (ha : MeasurableSet A)
    (hv : 0 < volume A) (hf : volume A < ∞) (hl : Measurable l) (hp : ∀ x, 0 < l x)
    (hi : Integrable l (volume.restrict A)) (hc : Integrable (fun x => psi ρ (l x)) (volume.restrict A)) :
    klDiv (marginal (law d) (draw l) A) (marginal (law d) (draw (fun _ => ρ)) A) ≤
      ENNReal.ofReal (∫ x in A, psi ρ (l x)) := by
  let m := (volume : Measure (Space d)).restrict A
  haveI : IsFiniteMeasure m := ⟨by simpa [m] using hf⟩
  have pos (f : Space d → ℝ) (h : ∀ x, 0 < f x) (hi' : Integrable f m) : 0 < ∫ x, f x ∂m := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (h x).le) hi',
      show Function.support f = univ from Set.eq_univ_of_forall (fun x => (h x).ne')]
    simpa [m] using hv
  have hρ : Integrable (fun _ => ρ) m := integrable_const _
  let s : ℝ≥0 := ⟨_,(pos l hp hi).le⟩
  let t : ℝ≥0 := ⟨_,(pos _ (fun _ => hr) hρ).le⟩
  have hs : 0 < s := pos l hp hi
  have ht : 0 < t := pos _ (fun _ => hr) hρ
  have he : (∫ x, l x ∂m) = (s:ℝ) := rfl
  have he' : (∫ _ : Space d, ρ ∂m) = (t:ℝ) := rfl
  haveI := location_prob hs hi (fun x => (hp x).le) he
  haveI := location_prob ht hρ (fun _ => hr.le) he'
  obtain ⟨hg,heq⟩ := location_cost hs hl hp hi hc he he'
  rw [window_representation hd ha hl hp hi hs he,
    window_representation hd ha measurable_const (fun _ => hr) hρ ht he',← heq]
  exact unordered_cost hs ht (locLog_meas ρ s t hl) hg (location_tilt m hs ht hr hl hp) batchCount_meas

#print axioms window_representation
#print axioms window_cost
end Paper2.Rare
end
