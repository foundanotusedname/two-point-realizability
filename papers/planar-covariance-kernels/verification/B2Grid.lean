import Std

/-! Direct bounded generation on the nearest-neighbour grid.
    No path or reachability hypotheses are supplied by the caller. -/
namespace B2Grid
set_option maxHeartbeats 3000000
abbrev Pt := Int × Int
abbrev Test := Pt → Int
inductive Dir where | e | w | n | s
open Dir

def frame : Dir → Int → Int → Pt
 | e,x,y => (x,y)
 | w,x,y => (-x,-y)
 | n,x,y => (-y,x)
 | s,x,y => (y,-x)

def step (a : Dir) := frame a 1 0
def dif (x y : Pt) : Pt := (x.1-y.1,x.2-y.2)
def o : Pt := (0,0)
def len (x : Pt) := x.1.natAbs + x.2.natAbs

def near (x y : Pt) : Prop := ∃ a, dif y x = step a

def avoid (d : Dir) (x y : Pt) : Prop :=
  near x y ∧ x ≠ o ∧ y ≠ o ∧ x ≠ step d ∧ y ≠ step d ∧
  (match d with
    | e | w => x.2 ≠ 0 ∨ y.2 ≠ 0
    | n | s => x.1 ≠ 0 ∨ y.1 ≠ 0)

def outer (x y : Pt) := near x y ∧ x ≠ o ∧ y ≠ o

inductive Walk (P : Pt → Pt → Prop) : Pt → Pt → Nat → Prop where
  | stay (x) : Walk P x x 0
  | go {x y z k} (edge : P x y) (rest : Walk P y z k) : Walk P x z (k+1)

theorem join {P x y z i j} (u : Walk P x y i) (v : Walk P y z j) : Walk P x z (i+j) := by
  induction u with
  | stay => simpa using v
  | go h _ ih => rw [Nat.succ_add]; exact Walk.go h (ih v)

theorem straight (P : Pt → Pt → Prop) (f : Int → Pt)
    (h : ∀ x y : Int, y=x+1 ∨ y=x-1 → P (f x) (f y)) (x y : Int) :
    Walk P (f x) (f y) (y-x).natAbs := by
  suffices g : ∀ (k : Nat) (z : Int), (y-z).natAbs = k → Walk P (f z) (f y) k by
    exact g _ x rfl
  intro k
  induction k with
  | zero =>
    intro z eq
    have q : z=y := by omega
    subst z
    exact Walk.stay _
  | succ k ih =>
    intro z eq
    by_cases l : z < y
    · exact Walk.go (h z (z+1) (Or.inl rfl)) (ih _ (by omega))
    · exact Walk.go (h z (z-1) (Or.inr rfl)) (ih _ (by omega))

theorem xstep (d : Dir) (i j t : Int) (h : j=i+1 ∨ j=i-1) :
    near (frame d i t) (frame d j t) := by
  cases d <;> rcases h with h|h <;> subst j
  · exact ⟨e,by simp [dif,frame,step]; omega⟩
  · exact ⟨w,by simp [dif,frame,step]; omega⟩
  · exact ⟨w,by simp [dif,frame,step]; omega⟩
  · exact ⟨e,by simp [dif,frame,step]; omega⟩
  · exact ⟨n,by simp [dif,frame,step]; omega⟩
  · exact ⟨s,by simp [dif,frame,step]; omega⟩
  · exact ⟨s,by simp [dif,frame,step]; omega⟩
  · exact ⟨n,by simp [dif,frame,step]; omega⟩

theorem ystep (d : Dir) (i j t : Int) (h : j=i+1 ∨ j=i-1) :
    near (frame d t i) (frame d t j) := by
  cases d <;> rcases h with h|h <;> subst j
  · exact ⟨n,by simp [dif,frame,step]; omega⟩
  · exact ⟨s,by simp [dif,frame,step]; omega⟩
  · exact ⟨s,by simp [dif,frame,step]; omega⟩
  · exact ⟨n,by simp [dif,frame,step]; omega⟩
  · exact ⟨w,by simp [dif,frame,step]; omega⟩
  · exact ⟨e,by simp [dif,frame,step]; omega⟩
  · exact ⟨e,by simp [dif,frame,step]; omega⟩
  · exact ⟨w,by simp [dif,frame,step]; omega⟩

theorem horizontal (d : Dir) (t : Int) (ht : t ≠ 0) (i j : Int) :
    Walk (avoid d) (frame d i t) (frame d j t) (j-i).natAbs := by
  apply straight _ (fun k => frame d k t) _ i j
  intro x y h
  refine ⟨xstep d x y t h, ?_⟩
  cases d <;> simp [frame,o,step] <;> omega

theorem vertical (d : Dir) (t : Int) (ht : t ≠ 0) (ht' : t ≠ 1) (i j : Int) :
    Walk (avoid d) (frame d t i) (frame d t j) (j-i).natAbs := by
  apply straight _ (fun k => frame d t k) _ i j
  intro x y h
  refine ⟨ystep d x y t h, ?_⟩
  cases d <;> simp [frame,o,step] <;> omega

theorem local_detour (d : Dir) (s t : Int) (a : s ≠ 0 ∨ t ≠ 0) (b : s ≠ 1 ∨ t ≠ 0) :
    ∃ k, Walk (avoid d) (frame d s t) (frame d (1-s) (-t)) k ∧
       k ≤ 2*(s.natAbs+t.natAbs)+3 := by
  by_cases h : t=0
  · subst t
    refine ⟨_,join (join (vertical d s (by omega) (by omega) 0 1)
      (horizontal d 1 (by decide) s (1-s))) (vertical d (1-s) (by omega) (by omega) 1 (-0)), by omega⟩
  · refine ⟨_,join (join (horizontal d t h s (-1))
      (vertical d (-1) (by decide) (by decide) t (-t))) (horizontal d (-t) (by omega) (-1) (1-s)), by omega⟩

theorem internal (d : Dir) (z : Pt) (a : z ≠ o) (b : z ≠ step d) :
    ∃ k, Walk (avoid d) z (dif (step d) z) k ∧ k ≤ 2*len z+3 := by
  obtain ⟨s,t,rfl⟩ : ∃ s t, z=frame d s t := by
    rcases z with ⟨u,v⟩
    cases d
    · exact ⟨u,v,rfl⟩
    · exact ⟨-u,-v,by simp [frame]⟩
    · exact ⟨v,-u,by simp [frame]⟩
    · exact ⟨-v,u,by simp [frame]⟩
  have h₁ : s≠0 ∨ t≠0 := by cases d <;> simp [o,frame] at a <;> omega
  have h₂ : s≠1 ∨ t≠0 := by cases d <;> simp [step,frame] at b <;> omega
  have h₃ : len (frame d s t) = s.natAbs+t.natAbs := by cases d <;> simp [frame,len] <;> omega
  have h₄ : dif (step d) (frame d s t) = frame d (1-s) (-t) := by
    cases d <;> simp [dif,frame,step] <;> omega
  rw [h₃,h₄]
  exact local_detour d s t h₁ h₂

theorem outward (h : Pt) (hn : h≠o) :
    ∃ k, Walk outer (1,0) h k ∧ k ≤ len h + 3 := by
  have vert (t : Int) (ht : t≠0) (i j : Int) : Walk outer (t,i) (t,j) (j-i).natAbs := by
    apply straight _ (fun y => (t,y)) _ i j
    intro x y h
    exact ⟨ystep e x y t h,by simp [o,ht],by simp [o,ht]⟩
  have hor (t : Int) (ht : t≠0) (i j : Int) : Walk outer (i,t) (j,t) (j-i).natAbs := by
    apply straight _ (fun x => (x,t)) _ i j
    intro x y h
    exact ⟨xstep e x y t h,by simp [o,ht],by simp [o,ht]⟩
  rcases h with ⟨x,y⟩
  unfold len
  by_cases hy : y=0
  · subst y
    have hx : x≠0 := by simp [o] at hn; exact hn
    exact ⟨_,join (join (vert 1 (by decide) 0 1) (hor 1 (by decide) 1 x)) (vert x hx 1 0),by simp; omega⟩
  · exact ⟨_,join (vert 1 (by decide) 0 y) (hor y hy 1 x), by simp; omega⟩



-- A list of permitted rectangles evaluated on all lags.
def atom (x h : Pt) : Int := if x=h then 1 else 0
def K (x h : Pt) := atom x h + atom (dif o x) h
def F (d : Dir) (x h : Pt) := K x h - K (dif x (step d)) h
abbrev Tile := Dir × Pt × Pt
def legal (r : Tile) := avoid r.1 r.2.1 r.2.2
def gain (r : Tile) (h : Pt) := F r.1 r.2.1 h - F r.1 r.2.2 h

def allGain (h : Pt) : List Tile → Int
  | [] => 0
  | r::rs => gain r h + allGain h rs

theorem bundle (h : Pt) (l r : List Tile) : allGain h (l++r)=allGain h l + allGain h r := by
  induction l with
  | nil => simp [allGain]
  | cons t l ih => rw [List.cons_append,allGain,ih,allGain]; omega

theorem integrate {d x y k} (p : Walk (avoid d) x y k) :
    ∃ r : List Tile, r.length=k ∧ (∀ e ∈ r, legal e) ∧ ∀ h, allGain h r = F d x h - F d y h := by
  induction p with
  | stay x => exact ⟨[], rfl, by simp, by simp [allGain]⟩
  | @go x y z k edge p ih =>
    obtain ⟨r,hl,he,hf⟩ := ih
    refine ⟨(d,x,y)::r,by simp [hl],?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with h|h
      · subst i; exact edge
      · exact he _ h
    · intro h; rw [allGain,hf,gain]; dsimp; omega

theorem even (x h : Pt) : K (dif o x) h = K x h := by
  have q : dif o (dif o x) = x := by apply Prod.ext <;> simp [dif,o]
  unfold K
  rw [q]; omega

theorem one {x z} (p : outer x z) :
    ∃ r : List Tile, r.length ≤ 2*len z+3 ∧ (∀ e ∈ r, legal e) ∧
      ∀ h, allGain h r = 2*(K z h - K x h) := by
  obtain ⟨⟨a,ha⟩,hx,hz⟩ := p
  have ne : z≠step a := by
    rw [← ha]
    intro e₁
    apply hx
    have u := congrArg Prod.fst e₁
    have v := congrArg Prod.snd e₁
    apply Prod.ext <;> simp only [o,dif] at * <;> omega
  obtain ⟨k,w,b⟩ := internal a z hz ne
  obtain ⟨r,hl,he,hf⟩ := integrate w
  refine ⟨r,by omega,he,?_⟩
  have eq : dif z (step a) = x := by
    rw [← ha]; apply Prod.ext <;> simp only [dif] <;> omega
  have rev : dif (step a) z = dif o x := by
    rw [← ha]; apply Prod.ext <;> simp only [dif,o] <;> omega
  have rev' : dif (dif (step a) z) (step a) = dif o z := by
    apply Prod.ext <;> simp only [dif,o] <;> omega
  intro h
  rw [hf,F,F,eq,rev',rev,even,even]
  omega

theorem grows {x y : Pt} (p : outer x y) : len y ≤ len x + 1 := by
  obtain ⟨a,h⟩ := p.1
  unfold len
  cases a <;> simp [dif,step,frame] at h <;> omega

theorem compile_walk {x y k} (p : Walk outer x y k) :
    ∃ r : List Tile, r.length ≤ k*(2*(len x+k)+3) ∧ (∀ e ∈ r, legal e) ∧
      ∀ h, allGain h r = 2*(K y h - K x h) := by
  induction p with
  | stay x => exact ⟨[], by simp,by simp,by simp [allGain]⟩
  | @go x y z k edge path ih =>
    obtain ⟨l,la,lb,lc⟩ := one edge
    obtain ⟨r,ra,rb,rc⟩ := ih
    refine ⟨l++r,?_,?_,?_⟩
    · have grow := grows edge
      have aux := Nat.mul_le_mul_left k (show 2*(len y+k)+3 ≤ 2*(len x+(k+1))+3 by omega)
      rw [List.length_append,Nat.succ_mul]; omega
    · intro i hi
      exact (List.mem_append.mp hi).elim (lb i) (rb i)
    · intro h; rw [bundle,lc,rc]; omega

/-- Any nonzero lag, without a path supplied by the user. Each element of r is
    two disjoint, non-collinear unit edges. Output is twice the signed difference. -/
theorem grid_generation (z : Pt) (h : z≠o) :
    ∃ r : List Tile, r.length ≤ 52*(len z)^2 ∧ (∀ e ∈ r, legal e) ∧
      ∀ lag, allGain lag r = 2*(K z lag-K (1,0) lag) := by
  obtain ⟨k,p,b⟩ := outward z h
  obtain ⟨r,l,ok,exact_lags⟩ := compile_walk p
  refine ⟨r,?_,ok,exact_lags⟩
  have pos : 1 ≤ len z := by
    rcases z with ⟨x,y⟩
    simp [o] at h
    simp only [len]; omega
  have one_len : len (1,0) = 1 := by decide
  have bound := Nat.mul_le_mul (show k ≤ 4*len z by omega)
    (show 2*(len (1,0)+k)+3 ≤ 13*len z by omega)
  have eq : 4*len z*(13*len z)=52*(len z)^2 := by
    rw [Nat.pow_two, show 52=4*13 by decide]
    ac_rfl
  exact Nat.le_trans l (eq ▸ bound)

end B2Grid
#print axioms B2Grid.join
#print axioms B2Grid.straight
#print axioms B2Grid.xstep
#print axioms B2Grid.ystep
#print axioms B2Grid.horizontal
#print axioms B2Grid.vertical
#print axioms B2Grid.local_detour
#print axioms B2Grid.internal
#print axioms B2Grid.outward
#print axioms B2Grid.bundle
#print axioms B2Grid.integrate
#print axioms B2Grid.even
#print axioms B2Grid.one
#print axioms B2Grid.grows
#print axioms B2Grid.compile_walk
#print axioms B2Grid.grid_generation
