import Mathlib

/- A triangle proof for the 34 points, indexed from 0 in TM.c4pts order.
A vertex seeing both shell blocks is confined to {3,4}. Two such adjacent vertices
consume both hues, so the third vertex of their triangle cannot use either.
See `gadgets` for the three orientation cases. No SAT or search over masks. -/
namespace HN.C4Cert

def E : List (Fin 34 × Fin 34) := [(0, 3), (0, 5), (0, 15), (0, 17), (1, 4), (1, 5), (1, 6), (1, 11), (2, 6), (2, 7), (2, 12), (2, 16), (2, 19), (3, 8), (3, 9), (3, 12), (3, 21), (4, 9), (4, 19), (4, 22), (5, 17), (5, 26), (6, 10), (6, 13), (6, 16), (6, 24), (6, 27), (7, 8), (7, 13), (7, 18), (7, 19), (7, 25), (8, 20), (8, 26), (8, 28), (9, 19), (9, 21), (9, 27), (10, 21), (10, 23), (10, 28), (11, 17), (12, 19), (12, 29), (13, 25), (13, 27), (14, 15), (14, 18), (14, 30), (16, 17), (16, 21), (16, 24), (16, 25), (16, 29), (16, 30), (17, 21), (17, 26), (18, 22), (18, 25), (19, 20), (19, 27), (20, 28), (20, 33), (21, 28), (21, 32), (22, 23), (23, 33), (24, 30), (24, 31), (25, 26), (26, 31), (27, 32), (28, 32), (28, 33), (29, 31), (30, 32), (31, 33)]
def S : List (Fin 34) := [1, 3, 6, 8, 11, 12, 14, 15, 18, 22, 23, 26, 27, 29, 31, 32]

private abbrev Idx := Fin 34
private abbrev Adj (i j : Idx) := (i,j) ∈ E ∨ (j,i) ∈ E
private abbrev Marks := List (Idx × Bool) -- false = same type as vertex 1, true = opposite

-- Each shell edge flips the mark. The repeated vertices let us visit each component
-- in a single walk starting at its representative (1, 3 or 14 respectively).
private def walk (i : Idx) (b : Bool) : List Idx → Marks
  | [] => [(i,b)]
  | j::js => (i,b) :: walk j (!b) js
private def okWalk (i : Idx) : List Idx → Bool
  | [] => true
  | j::js => decide (Adj i j ∧ j ∈ S) && okWalk j js
private abbrev tags (b c : Bool) : Marks :=
  walk 1 false [11,1,6,27,32] ++ walk 3 b [8,26,31,29,12] ++ walk 14 c [15,14,18,22,23]

private abbrev Sees (t : Marks) (i : Idx) (b : Bool) := ∃ p ∈ t, p.2 = b ∧ Adj p.1 i
private abbrev Mixed (t : Marks) (i : Idx) := Sees t i false ∧ Sees t i true
-- A triangle on u,l,r whose base l,r has to consume hues 3 and 4.
private abbrev Corner (t : Marks) (u l r : Idx) :=
  Adj u l ∧ Adj u r ∧ Adj l r ∧ Mixed t l ∧ Mixed t r
-- The adjacent apices can only use the block g: they both see its opposite.
private abbrev Bridge (t : Marks) (g : Bool) (u l r v m n : Idx) :=
  Adj u v ∧ Corner t u l r ∧ Sees t u (!g) ∧ Corner t v m n ∧ Sees t v (!g)

-- The only graph-specific case split: the types of vertices 3 and 14 relative to 1.
-- Either all three vertices of one triangle are mixed, or there is a bridge for EACH block.
set_option synthInstance.maxSize 4096 in
private theorem gadgets (b c : Bool) :
    let t := tags b c
    (Corner t 16 17 21 ∧ Mixed t 16) ∨
    (Bridge t false 16 24 30 25 7 13 ∧ Bridge t true 19 2 7 20 28 33) ∨
    (Bridge t false 17 0 5 21 10 28 ∧ Bridge t true 7 13 25 19 4 9) := by
  cases b with
  | false => left; cases c <;> decide
  | true => cases c with
    | false => exact Or.inr (Or.inl (by decide))
    | true  => exact Or.inr (Or.inr (by decide))

private abbrev Spare (k : Fin 5) := k = 3 ∨ k = 4

private theorem twoHueTriangle {x y z : Fin 5} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Spare y → Spare z → ¬Spare x := by
  rintro (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> contradiction

-- Same interface as GenC4Single14.py; P is allowed to be multivalued.
theorem noTable (P : Fin 34 → Fin 5 → Prop) (hV : ∀x, ∃c, P x c)
    (hS : ∀s∈S, P s 2 ∨ P s 0 ∧ P s 1)
    (hE : ∀s∈E, ∀k, P s.1 k → P s.2 k → False) : False := by
  classical
  have sep {u v : Idx} {k : Fin 5} (h : Adj u v) (hu : P u k) (hv : P v k) : False :=
    h.elim (fun e => hE _ e k hu hv) (fun e => hE _ e k hv hu)
  -- e is the relative label of the singleton {2}; do NOT assume that {2} and {0,1} are symmetric.
  let Mark (e : Bool) (v : Idx) (b : Bool) := if b = e then P v 2 else P v 0 ∧ P v 1
  obtain ⟨e,ha⟩ : ∃ e, Mark e 1 false := (hS 1 (by decide)).elim
    (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have root (i : Idx) (h : i ∈ S) : ∃ b, Mark e i b :=
    (hS i h).elim (fun h => ⟨e, by simpa [Mark] using h⟩) (fun h => ⟨!e, by simpa [Mark] using h⟩)
  have flip {u v : Idx} {b : Bool} (hu : Mark e u b) (h : Adj u v) (hv : v ∈ S) : Mark e v (!b) := by
    cases e <;> cases b <;> first
      | exact (hS v hv).resolve_right (fun hx => sep h hu.1 hx.1)
      | exact (hS v hv).resolve_left (sep h hu)
  have along {i : Idx} {b : Bool} (hi : Mark e i b) (l : List Idx) (hl : okWalk i l) :
      ∀ p ∈ walk i b l, Mark e p.1 p.2 := by
    induction l generalizing i b with
    | nil => simpa [walk] using hi
    | cons j js ih =>
      obtain ⟨⟨edge,hj⟩,hr⟩ : (Adj i j ∧ j ∈ S) ∧ okWalk j js := by simpa [okWalk] using hl
      exact List.forall_mem_cons.mpr ⟨hi, ih (flip hi edge hj) hr⟩
  obtain ⟨b,hb⟩ := root 3 (by decide)
  obtain ⟨c,hc⟩ := root 14 (by decide)
  have hm : ∀ p ∈ tags b c, Mark e p.1 p.2 :=
    List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨along ha _ (by decide),
      along hb _ (by decide)⟩, along hc _ (by decide)⟩
  -- Choose one actual hue per vertex; shell exclusions still use the entire shell mark.
  choose f hf using hV
  have ban {s i : Idx} {k : Fin 5} (h : Adj s i) (hs : P s k) : f i ≠ k :=
    fun e => sep h hs (e ▸ hf i)
  have ne {i j : Idx} (h : Adj i j) : f i ≠ f j := fun e => ban h (hf i) e.symm
  have noX {i : Idx} (h : Sees (tags b c) i (!e)) : f i ≠ 0 ∧ f i ≠ 1 := by
    obtain ⟨⟨s,_⟩,hs,rfl,edge⟩ := h
    have hx : P s 0 ∧ P s 1 := by simpa [Mark] using hm _ hs
    exact ⟨ban edge hx.1, ban edge hx.2⟩
  have noE {i : Idx} (h : Sees (tags b c) i e) : f i ≠ 2 := by
    obtain ⟨⟨s,t⟩,hs,ht,edge⟩ := h
    change t = e at ht
    exact ban edge (by simpa [Mark, ht] using hm _ hs)
  have two {i : Idx} (h : Mixed (tags b c) i) : Spare (f i) := by
    have sees (g : Bool) : Sees (tags b c) i g := by cases g; exact h.1; exact h.2
    exact (by decide : ∀ k : Fin 5, (k ≠ 0 ∧ k ≠ 1) → k ≠ 2 → Spare k)
      _ (noX (sees (!e))) (noE (sees e))
  have tip {u l r : Idx} (h : Corner (tags b c) u l r) : ¬ Spare (f u) := by
    obtain ⟨ul,ur,lr,hl,hr⟩ := h
    exact twoHueTriangle (ne ul) (ne ur) (ne lr) (two hl) (two hr)
  have one {u l r : Idx} (h : Corner (tags b c) u l r) (x : Sees (tags b c) u (!e)) : f u = 2 :=
    (by decide : ∀ k : Fin 5, (k ≠ 0 ∧ k ≠ 1) → ¬Spare k → k = 2) _ (noX x) (tip h)
  have absurdBridge {u l r v m n : Idx} (h : Bridge (tags b c) e u l r v m n) : False := by
    obtain ⟨edge,hu,xu,hv,xv⟩ := h
    exact ne edge ((one hu xu).trans (one hv xv).symm)
  rcases gadgets b c with h | h | h
  · exact tip h.1 (two h.2)
  all_goals
    cases e with
    | false => exact absurdBridge h.1
    | true  => exact absurdBridge h.2

end HN.C4Cert
