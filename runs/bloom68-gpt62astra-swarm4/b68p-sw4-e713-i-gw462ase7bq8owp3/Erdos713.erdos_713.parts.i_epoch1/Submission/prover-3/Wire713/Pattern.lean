import Submission.Wire713.Common

/-! The one-shore expanded incidence pattern. Rows are point tabs, each column
has a bundle of ports; guard bundles enforce equality of each row's tabs.
Every nonreference port is wired to its reference by r extra middle vertices.
Only those middles need rooted books. -/

namespace Wire713

open SimpleGraph

def s (r : ℕ) := r ^ 2
def extra (r : ℕ) := s r / 4
def L (r : ℕ) := extra r + 1
def hi (r : ℕ) := s r / 2 + 1
def t (r : ℕ) := s r + r - 1

abbrev Tab (r : ℕ) := Fin 7 × Fin (extra r + 1)
abbrev Guard (r : ℕ) := Fin 7 × Fin (extra r) × Fin 2
abbrev Group (r : ℕ) := Fin 10 ⊕ Guard r
def more (r : ℕ) : Group r → ℕ := Sum.elim (fun _ ↦ extra r) (fun _ ↦ s r / 2)
abbrev Port (r : ℕ) := (g : Group r) × Fin (more r g + 1)
abbrev Wire (r : ℕ) := (g : Group r) × Fin (more r g)
abbrev Mid (r : ℕ) := Wire r × Fin r
abbrev SkVert (r : ℕ) := (Tab r ⊕ Port r) ⊕ Mid r
abbrev BookSlot (r : ℕ) := Unit ⊕ (Fin (t r) ⊕ Fin (t r))
abbrev XVert (r : ℕ) := SkVert r ⊕ (Mid r × BookSlot r)

noncomputable def budget (r : ℕ) := Fintype.card (XVert r) + 100

def ref {r : ℕ} (g : Group r) : Port r := ⟨g, 0⟩
def nextPort {r : ℕ} (w : Wire r) : Port r := ⟨w.1, w.2.succ⟩
def flagPort (r : ℕ) (i : Fin 7) (j : Fin 10) : Port r :=
  ⟨.inl j, ⟨min (atLine i j) (extra r), Nat.lt_succ_of_le (min_le_right ..)⟩⟩

namespace SkVert
abbrev tab {r} (a : Tab r) : SkVert r := .inl (.inl a)
abbrev port {r} (a : Port r) : SkVert r := .inl (.inr a)
abbrev mid {r} (a : Mid r) : SkVert r := .inr a
end SkVert

namespace XVert
abbrev old {r} (v : SkVert r) : XVert r := .inl v
abbrev center {r} (m : Mid r) : XVert r := .inr (m, .inl ())
abbrev a {r} (m : Mid r) (i : Fin (t r)) : XVert r := .inr (m,.inr (.inl i))
abbrev b {r} (m : Mid r) (i : Fin (t r)) : XVert r := .inr (m,.inr (.inr i))
end XVert

inductive SkArc (r : ℕ) : SkVert r → SkVert r → Prop where
| flag (i j) (h : Wire713.flag i j) : SkArc r (.tab (i,0)) (.port (flagPort r i j))
| guard0 (g : Guard r) : SkArc r (.tab (g.1,0)) (.port (ref (.inr g)))
| guardS (g : Guard r) : SkArc r (.tab (g.1,g.2.1.succ)) (.port (ref (.inr g)))
| wire0 (m : Mid r) : SkArc r (.mid m) (.port (ref m.1.1))
| wireS (m : Mid r) : SkArc r (.mid m) (.port (nextPort m.1))

def skColor (r : ℕ) : SkVert r → Fin 2 := Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 0)

theorem SkArc.ne_color {r u v} (h : SkArc r u v) : skColor r u ≠ skColor r v := by
  cases h <;> exact (by decide : (0:Fin 2) ≠ 1)

def graphOfArcs {V : Type*} (R : V → V → Prop) (C : V → Fin 2) (h : ∀ u v, R u v → C u ≠ C v) :
    SimpleGraph V where
  Adj u v := R u v ∨ R v u
  symm := ⟨fun _ _ hh => hh.symm⟩
  loopless := ⟨fun u hh => hh.elim (fun e => h u u e rfl) (fun e => h u u e rfl)⟩

def Sk (r : ℕ) : SimpleGraph (SkVert r) := graphOfArcs (SkArc r) (skColor r) fun _ _ h ↦ h.ne_color

inductive XArc (r : ℕ) : XVert r → XVert r → Prop where
| old {u v} (h : SkArc r u v) : XArc r (.old u) (.old v)
| root (m) : XArc r (.old (.mid m)) (.center m)
| start (m i) : XArc r (.old (.mid m)) (.a m i)
| page (m i) : XArc r (.a m i) (.b m i)
| finish (m i) : XArc r (.b m i) (.center m)

def xColor (r : ℕ) : XVert r → Fin 2 := Sum.elim (skColor r)
  (fun b ↦ Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) b.2)

theorem XArc.ne_color {r u v} (h : XArc r u v) : xColor r u ≠ xColor r v := by
  cases h with
  | old h => exact h.ne_color
  | _ => first | exact (by decide : (0:Fin 2) ≠ 1) | exact (by decide : (1:Fin 2) ≠ 0)

def X (r : ℕ) : SimpleGraph (XVert r) := graphOfArcs (XArc r) (xColor r) fun _ _ h ↦ h.ne_color

theorem X_isBipartite (r : ℕ) : (X r).IsBipartite := by
  refine ⟨⟨xColor r, ?_⟩⟩
  rintro u v (h | h)
  · exact h.ne_color
  · exact h.ne_color.symm

def skCopy {V : Type*} {G : SimpleGraph V} {r} (f : SkVert r ↪ V)
    (h : ∀ {u v}, SkArc r u v → G.Adj (f u) (f v)) : (Sk r).Copy G :=
  ⟨⟨f, fun hh ↦ hh.elim h (fun h' ↦ (h h').symm)⟩, f.injective⟩

def xCopy {V : Type*} {G : SimpleGraph V} {r} (f : XVert r ↪ V)
    (h : ∀ {u v}, XArc r u v → G.Adj (f u) (f v)) : (X r).Copy G :=
  ⟨⟨f, fun hh ↦ hh.elim h (fun h' ↦ (h h').symm)⟩, f.injective⟩

end Wire713
