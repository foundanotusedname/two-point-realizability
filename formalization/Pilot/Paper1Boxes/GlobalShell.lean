import Pilot.Paper1Boxes.StripGroups

/-! Paper 1, Proposition on boxes. Replacing the old classes on all accepted
cubes simultaneously. The labels determine disjoint sets even on ties. -/
open Finset Paper1Full.Resampling Paper1Full.Conservation Paper1.Boxes.CoreLabels
open scoped Classical
noncomputable section
namespace Paper1.Boxes.ShellGroups
set_option maxHeartbeats 1400000
variable {d q k D a l : ℕ} {g : Grid d → Finset (Grid d)}

def relative (b : Grid d) (g : Grid d → Finset (Grid d)) (x : Grid d) :=
  (g (b+x)).image (fun y => y-b)

theorem relative_mem (b x y : Grid d) : y-b ∈ relative b g (x-b) ↔ y ∈ g x := by
  simp [relative]

theorem relative_full (hg : FullGroups q D g) (b : Grid d) : FullGroups q D (relative b g) := by
  intro x
  refine ⟨mem_image.mpr ⟨b+x,(hg _).1,by abel⟩,?_,?_⟩
  · rw [relative,card_image_of_injective _ (fun _ _ he => sub_left_inj.mp he)]
    exact (hg _).2.1
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨he,hd⟩ := (hg (b+x)).2.2 z hz
    constructor
    · simp [relative,he]
    · rw [show z-b-x = z-(b+x) by abel]
      exact hd

def accepted (a D : ℕ) (hl : 0 < l) (ω : Marks d) (b : Grid d) :=
  ∃ (x : Grid d) (i : Site d l), field a hl ω x = some ((),i) ∧
    b = x-coord i + fun _ => (D:ℤ)

theorem accepted_unique (hl : 0 < l) (hlen : l = (k+2)*q+2*D) {ω : Marks d}
    {x b c : Grid d} (hb : accepted a D hl ω b) (hc : accepted a D hl ω c)
    (hx : enlarged q k D (x-b)) (hy : enlarged q k D (x-c)) : b = c := by
  have hcoord (z : Grid d) (h : enlarged q k D (x-(z+fun _ => (D:ℤ)))) :
      ∃ i : Site d l, z + coord i = x := by
    have hm : x-z ∈ cube d 0 l := by
      rw [cube_mem]
      intro j
      have h1 := h j
      simp only [Pi.sub_apply,Pi.add_apply] at h1 ⊢
      have h2 : (l:ℤ) = ((k:ℤ)+2)*q+2*D := by exact_mod_cast hlen
      omega
    obtain ⟨i,_,hi⟩ := mem_image.mp hm
    refine ⟨i,?_⟩
    have he : coord i = x-z := by simpa [coord,coreSites] using hi
    rw [he]
    abel
  obtain ⟨u,i,hu,rfl⟩ := hb
  obtain ⟨v,j,hv,rfl⟩ := hc
  obtain ⟨r,hr⟩ := hcoord _ hx
  obtain ⟨s,hs⟩ := hcoord _ hy
  rw [intersect_eq hl hu hv r s (hr.trans hs.symm)]

def hit (q k : ℕ) (g : Grid d → Finset (Grid d)) (b x : Grid d) :=
  x-b ∈ touched q k (relative b g)

theorem hit_closed (hg : FullGroups q D g) {x y b : Grid d} (hy : y ∈ g x)
    (hx : hit q k g b x) : hit q k g b y :=
  touched_closed (relative_full hg b) _ hx ((relative_mem b x y).mpr hy)

def inCore (q k : ℕ) (acc : Grid d → Prop) (x : Grid d) :=
  ∃ b, acc b ∧ x-b ∈ core d q k

def separate (q k D : ℕ) (acc : Grid d → Prop) :=
  ∀ ⦃x b c : Grid d⦄, acc b → acc c → enlarged q k D (x-b) → enlarged q k D (x-c) → b = c

theorem unique_hit {acc : Grid d → Prop} (hs : separate q k D acc) (hg : FullGroups q D g)
    {x b c : Grid d} (hb : acc b) (hc : acc c) (hx : hit q k g b x) (hy : hit q k g c x) : b = c :=
  hs hb hc (touched_enlarged (relative_full hg b) hx) (touched_enlarged (relative_full hg c) hy)

theorem core_hit (hg : FullGroups q D g) {x b : Grid d} (hx : x-b ∈ core d q k) :
    hit q k g b x := middle_touched (relative_full hg b) (core_middle hx)

def outside (q k D : ℕ) (acc : Grid d → Prop) (G : Grid d → Finset (Grid d)) :=
  ∀ x, ¬ inCore q k acc x → x ∈ G x ∧ (G x).card = q ∧
    ∀ y ∈ G x, ¬ inCore q k acc y ∧ G y = G x ∧ y-x ∈ box d (2*q-1+2*D)

/-- The entire exterior is covered exactly once. The second conclusion keeps
untouched groups intact, including groups outside every accepted cube. -/
theorem all_outside (hd : 2 ≤ d) (hq : 0 < q) {acc : Grid d → Prop}
    (hs : separate q k D acc) (hg : FullGroups q D g) :
    ∃ G, outside q k D acc G ∧ ∀ x, (¬ ∃ b, acc b ∧ hit q k g b x) → G x = g x := by
  choose F hf using fun b : Grid d =>
    (show ∃ F : Grid d → Finset (Grid d), ∀ x ∈ shell q k (relative b g),
        x ∈ F x ∧ F x ⊆ shell q k (relative b g) ∧ (F x).card = q ∧
        ∀ y ∈ F x, F y = F x ∧ y-x ∈ box d (2*q-1+2*D) from
      regroup hd hq k (relative_full hg b))
  let H (x : Grid d) := ∃ b, acc b ∧ hit q k g b x
  let G (x : Grid d) := if h : H x then (F h.choose (x-h.choose)).image (h.choose + ·) else g x
  have hnone (x : Grid d) (hx : ¬ H x) : G x = g x := dif_neg hx
  have hsome (x b : Grid d) (hb : acc b) (hx : hit q k g b x) :
      G x = (F b (x-b)).image (b + ·) := by
    have h : H x := ⟨b,hb,hx⟩
    have he := unique_hit hs hg h.choose_spec.1 hb h.choose_spec.2 hx
    dsimp only [G]
    rw [dif_pos h,he]
  refine ⟨G,?_,hnone⟩
  intro x hx
  by_cases ht : H x
  · obtain ⟨b,hb,ht⟩ := ht
    have hx' : x-b ∈ shell q k (relative b g) :=
      mem_sdiff.mpr ⟨ht,fun h => hx ⟨b,hb,h⟩⟩
    obtain ⟨hh,hsub,hcard,hclass⟩ := hf b (x-b) hx'
    rw [hsome x b hb ht]
    refine ⟨mem_image.mpr ⟨x-b,hh,by abel⟩,?_,?_⟩
    · rw [card_image_of_injective _ (fun _ _ he => add_left_cancel he)]
      exact hcard
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      obtain ⟨hz1,hz2⟩ := mem_sdiff.mp (hsub hz)
      have he : b+z-b = z := by abel
      have hhit : hit q k g b (b+z) := by unfold hit; rw [he]; exact hz1
      obtain ⟨heq,hdiam⟩ := hclass z hz
      refine ⟨?_,?_,?_⟩
      · rintro ⟨c,hc,hc'⟩
        have hbc := unique_hit hs hg hb hc hhit (core_hit hg hc')
        subst c
        rw [he] at hc'
        exact hz2 hc'
      · rw [hsome _ _ hb hhit,he,heq]
      · rw [show b+z-x = z-(x-b) by abel]
        exact hdiam
  · rw [hnone _ ht]
    refine ⟨(hg x).1,(hg x).2.1,?_⟩
    intro y hy
    obtain ⟨he,hdiam⟩ := (hg x).2.2 y hy
    have hxy : x ∈ g y := by rw [he]; exact (hg x).1
    have hny : ¬ H y := by
      rintro ⟨b,hb,hh⟩
      exact ht ⟨b,hb,hit_closed hg hxy hh⟩
    refine ⟨?_,(hnone y hny).trans he,?_⟩
    · rintro ⟨b,hb,hh⟩
      exact hny ⟨b,hb,core_hit hg hh⟩
    · rw [box_mem] at hdiam ⊢
      intro i
      have := hdiam i
      omega

theorem accepted_groups (hd : 2 ≤ d) (hq : 0 < q) (hl : 0 < l)
    (hlen : l = (k+2)*q+2*D) (ω : Marks d) (hg : FullGroups q D g) :
    ∃ G, outside q k D (accepted a D hl ω) G ∧
      ∀ x, (¬ ∃ b, accepted a D hl ω b ∧ hit q k g b x) → G x = g x := by
  apply all_outside hd hq _ hg
  intro x b c hb hc hx hy
  exact accepted_unique hl hlen hb hc hx hy

/-- Actual exterior partitions for each mark field and q ≤ D². This is an
existence result for deterministic partitions, with no invariance assertion. -/
theorem exterior_exists (hd : 2 ≤ d) (hq : 0 < q) (hD : 0 < D) (hsize : q ≤ D*D)
    (hl : 0 < l) (hlen : l = (k+2)*q+2*D) (ω : Marks d) :
    ∃ G, outside q k D (accepted a D hl ω) G := by
  obtain ⟨g,hg⟩ := full_example hd hq hD hsize
  obtain ⟨G,hG,_⟩ := accepted_groups (a:=a) hd hq hl hlen ω hg
  exact ⟨G,hG⟩

#print axioms relative
#print axioms relative_mem
#print axioms relative_full
#print axioms accepted
#print axioms accepted_unique
#print axioms hit
#print axioms hit_closed
#print axioms inCore
#print axioms separate
#print axioms unique_hit
#print axioms core_hit
#print axioms outside
#print axioms all_outside
#print axioms accepted_groups
#print axioms exterior_exists
end Paper1.Boxes.ShellGroups
end
