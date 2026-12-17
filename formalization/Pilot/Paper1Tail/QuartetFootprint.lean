import Pilot.Paper1Tail.QuartetIdentify

/-! A countable index for both kinds of ordered request. The optional
middle displacement distinguishes a quartet request from a pair. -/
open Finset Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Request
variable {d : ℕ}

abbrev Ticket (d : ℕ) := Grid d × Grid d × Option (Grid d)

def footprint (t : Ticket d) : Finset (Grid d) := match t.2.2 with
  | none => duo t.1 t.2.1
  | some y => trio t.1 t.2.1 y

def assign (t : Ticket d) : Grid d → Fin 5 := match t.2.2 with
  | none => pairRole t.1
  | some _ => tripleRole t.1 t.2.1

def apart (t : Ticket d) := 6 < ‖t.2.1‖ ∧ ∀ y, t.2.2 = some y → 6 < ‖y‖ ∧ 6 < ‖t.2.1-y‖

theorem first_mem (t : Ticket d) : t.1 ∈ footprint t := by
  rcases t with ⟨x,h,_|y⟩ <;> simp [footprint,duo,trio]

theorem unique_request {t u : Ticket d} (ha : apart t) (hb : apart u)
    (hs : footprint t = footprint u) (hr : ∀ a ∈ footprint t, assign t a = assign u a) : t = u := by
  rcases t with ⟨x,h,_|y⟩ <;> rcases u with ⟨z,k,_|v⟩
  · obtain ⟨rfl,rfl⟩ := duo_identify (x:=x) (x':=z) (h:=h) (h':=k) ha.1 hs hr
    rfl
  · exact (different_kinds (x:=x) (x':=z) (h:=h) (h':=k) (y':=v) ha.1 hb.1
      (hb.2 v rfl).1 (hb.2 v rfl).2 hs).elim
  · exact (different_kinds (x:=z) (x':=x) (h:=k) (h':=h) (y':=y) hb.1 ha.1
      (ha.2 y rfl).1 (ha.2 y rfl).2 hs.symm).elim
  · obtain ⟨rfl,rfl,rfl⟩ := trio_identify (x:=x) (x':=z) (h:=h) (h':=k) (y:=y) (y':=v)
      ha.1 (ha.2 y rfl).1 (ha.2 y rfl).2 hs hr
    rfl

def slide (b : Grid d) (t : Ticket d) : Ticket d := (b+t.1,t.2)

theorem footprint_shift (b : Grid d) (t : Ticket d) (a : Grid d) :
    b+a ∈ footprint (slide b t) ↔ a ∈ footprint t := by
  rcases t with ⟨x,h,_|y⟩ <;> simp [footprint,slide,duo,trio,add_assoc]

theorem assign_shift (b : Grid d) (t : Ticket d) (a : Grid d) :
    assign (slide b t) (b+a) = assign t a := by
  rcases t with ⟨x,h,_|y⟩ <;> simp [assign,slide,pairRole,tripleRole,add_assoc]

#print axioms first_mem
#print axioms unique_request
#print axioms footprint_shift
#print axioms assign_shift
end Paper1Tail.Request
end
