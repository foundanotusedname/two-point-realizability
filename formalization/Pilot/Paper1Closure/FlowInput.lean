import Pilot.Paper1Closure.FluxTranslation
import Pilot.Paper1Boxes.IndependentLayers
import Mathlib.MeasureTheory.Function.Floor

/-! Join the arrow and continuous uniform face tapes as one iid process.
The masked integer count of each given finite piece is a measurable,
almost surely locally determined function of this process. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.OldGroups
open Paper1Full.Conservation (shift)
open Paper1Phase.FluxReal Paper1.Closure.Flow
noncomputable section
namespace Paper1.Closure.FlowInput
variable {d : ℕ}

abbrev Mark := Bool × ℝ
local instance : IsProbabilityMeasure Paper1Phase.FluxReal.uniform := uniform_prob

def site : Measure Mark := Greedy.fair.prod Paper1Phase.FluxReal.uniform

instance site_prob : IsProbabilityMeasure site := by unfold site;infer_instance

theorem projection (d : ℕ) : MeasurePreserving (fun w => Prod.fst ∘ w)
    (iid site (Grid d)) (Arrow.law d) := by
  apply iid_push (g:=Prod.fst) (ν:=Greedy.fair)
  exact ⟨measurable_fst,by rw [site,Measure.map_fst_prod,measure_univ,one_smul]⟩

def actual (φ : ℝ) (A : Finset (Grid d)) : (Grid d → Mark) → ℝ :=
  (fun p : (Grid d → Bool) × (Grid d → ℝ) =>
    fluxCount (axis d 0) (axis d 1) φ A (masked (axis d 0) (axis d 1) φ p.1 p.2)) ∘
    (fun w : Grid d → Mark => (Prod.fst ∘ w, Prod.snd ∘ w))

theorem actual_meas (φ : ℝ) (A : Finset (Grid d)) : Measurable (actual φ A) := by
  have hf : Measurable (fun w : Grid d → Mark => Prod.fst ∘ w) :=
    measurable_pi_lambda _ fun x => measurable_fst.comp (measurable_pi_apply x)
  have hg : Measurable (fun w : Grid d → Mark => Prod.snd ∘ w) :=
    measurable_pi_lambda _ fun x => measurable_snd.comp (measurable_pi_apply x)
  exact (count_joint_meas (axis d 0) (axis d 1) φ A).comp (hf.prodMk hg)

theorem actual_read (hd : 2 ≤ d) (φ : ℝ) (A : Finset (Grid d)) :
    Readable (iid site (Grid d)) (actual φ A) := by
  refine ⟨fun _ => measurableSet_eq_fun (actual_meas φ A) measurable_const,?_⟩
  filter_upwards [(projection d).quasiMeasurePreserving.ae (local_counts hd φ)] with w hw
  obtain ⟨s,hs⟩ := hw A
  refine ⟨s,fun w' h => ?_⟩
  exact hs (Prod.fst ∘ w') (Prod.snd ∘ w) (Prod.snd ∘ w')
    (fun x hx => congrArg Prod.fst (h x hx)) (fun x hx => congrArg Prod.snd (h x hx))

theorem actual_shift (φ : ℝ) (A : Finset (Grid d)) (u : Grid d) (w : Grid d → Mark) :
    actual φ A (shift u w) = actual φ (A.image (fun x => u+x)) w :=
  count_shift _ _ φ (Prod.fst ∘ w) (Prod.snd ∘ w) u A

def ticket (φ : ℝ) (A : Finset (Grid d)) (w : Grid d → Mark) : Fin (A.card+1) :=
  ⟨min ⌊actual φ A w⌋₊ A.card, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem ticket_exact (hd : 2 ≤ d) (φ : ℝ) :
    ∀ᵐ w ∂iid site (Grid d), ∀ A : Finset (Grid d),
      (boundarySize (axis d 0) (axis d 1) A:ℝ) ≤ min φ (1-φ)*A.card →
        ((ticket φ A w).val:ℝ) = actual φ A w := by
  filter_upwards [(projection d).quasiMeasurePreserving.ae (count_integral_ae hd φ)] with w hw
  intro A hb
  obtain ⟨k,hk,he⟩ := hw (Prod.snd ∘ w) A
  have ht : actual φ A w = k := hk
  obtain ⟨h0,h1,_⟩ := capacity hb he
  have heq : (k.toNat:ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
  change ((min ⌊actual φ A w⌋₊ A.card:ℕ):ℝ) = actual φ A w
  rw [ht,← heq,Nat.floor_natCast,min_eq_left (by omega : k.toNat ≤ A.card)]

theorem ticket_read (hd : 2 ≤ d) (φ : ℝ) (A : Finset (Grid d)) :
    Readable (iid site (Grid d)) (ticket φ A) := by
  constructor
  · have hm : Measurable (ticket φ A) := by
      let f (k : ℕ) : Fin (A.card+1) := ⟨min k A.card,Nat.lt_succ_of_le (min_le_right _ _)⟩
      exact (measurable_of_countable f).comp (actual_meas φ A).nat_floor
    exact fun b => hm (measurableSet_singleton b)
  · filter_upwards [(actual_read hd φ A).2] with w hw
    obtain ⟨s,hs⟩ := hw
    refine ⟨s,fun w' h => Fin.ext ?_⟩
    simp only [ticket,hs w' h]

#print axioms Mark
#print axioms site
#print axioms site_prob
#print axioms projection
#print axioms actual
#print axioms actual_meas
#print axioms actual_read
#print axioms actual_shift
#print axioms ticket
#print axioms ticket_exact
#print axioms ticket_read
end Paper1.Closure.FlowInput
end
