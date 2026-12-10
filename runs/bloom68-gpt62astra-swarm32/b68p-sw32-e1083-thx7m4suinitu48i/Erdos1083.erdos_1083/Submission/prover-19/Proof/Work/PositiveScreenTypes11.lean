import Submission.Proof.PolarScreenMask24

/-! # Original-label rank/window/exit geometry; no forest or cutter dependency. -/
noncomputable section
namespace Erdos1083.PositiveScreenFold11
open Finset PolarForest32 PolarClaims5 Safe26
open scoped BigOperators Classical

variable {a b : ℕ} {F : Family a b} {i : F.ι} {ε τ : ℝ}

abbrev SourceMask (F : Family a b) := ℕ → (i : F.ι) → Finset (F.Pair i) → Prop

/-- Bounds on the lengths of the native and exceptional lists precede the
current parent and its chart. There is no IH or scale constant in a receipt. -/
structure Exit (L : SourceMask F) (ε : ℝ) (i : F.ι) (fmt slots : ℕ) (A : ℝ) (mass : ℝ) where
  count : ℕ
  bound : count ≤ slots
  chunk : Fin count → Finset (F.Pair i)
  sub : ∀ k, chunk k ⊆ F.flags i
  route : ∀ k, L fmt i (chunk k)
  cover : mass ≤ A * price a b (F.R i) ε + ∑ k, ((chunk k).card : ℝ)

namespace Exit
variable {L : SourceMask F} {d n m : ℕ} {A B x y : ℝ}

/-- Use the already proved direct price for these edges, not an induction bound. -/
def bill (pay : x ≤ A * price a b (F.R i) ε) : Exit L ε i d 0 A x :=
  ⟨0,le_rfl,Fin.elim0,fun k => k.elim0,fun k => k.elim0,by simpa using pay⟩

/-- Route one eligible original mask. Empty masks need not be registered (use `bill` at zero). -/
def one {T : Finset (F.Pair i)} (elig : T ⊆ F.flags i) (h : L d i T) : Exit L ε i d 1 0 T.card :=
  ⟨1,le_rfl,fun _ => T,fun _ => elig,fun _ => h,by simp⟩

/-- Do not require positivity of the masses or either coefficient. -/
def add (p : Exit L ε i d n A x) (q : Exit L ε i d m B y) : Exit L ε i d (n+m) (A+B) (x+y) where
  count := p.count+q.count
  bound := Nat.add_le_add p.bound q.bound
  chunk := Fin.append p.chunk q.chunk
  sub := Fin.addCases (fun k => by simpa using p.sub k) (fun k => by simpa using q.sub k)
  route := Fin.addCases (fun k => by simpa using p.route k) (fun k => by simpa using q.route k)
  cover := by
    rw [Fin.sum_univ_add,add_mul]
    simp only [Fin.append_left,Fin.append_right]
    linarith only [p.cover,q.cover]

def mono (r : Exit L ε i d n A x) {n' : ℕ} {A' x' : ℝ} (hn : n ≤ n') (hA : A ≤ A') (hx : x' ≤ x) :
    Exit L ε i d n' A' x' :=
  {r with bound := r.bound.trans hn,
          cover := hx.trans (r.cover.trans (add_le_add_left
            (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _))}

/-- Reroute an entire list into a common arm/format without changing its masses. -/
def reroute (r : Exit L ε i d n A x) {M : SourceMask F} {d' : ℕ}
    (go : ∀ E, E ⊆ F.flags i → L d i E → M d' i E) : Exit M ε i d' n A x :=
  {r with route := fun k => go _ (r.sub k) (r.route k)}

/-- Use pointwise coverage of a list of original edges, possibly overlapping
or repeated, and the actual direct edges. -/
def ofCover {d' : ℕ} {E direct : Finset (F.Pair i)} (chunk : Fin d' → Finset (F.Pair i))
    (hn : d' ≤ n) (he : ∀ k, chunk k ⊆ F.flags i) (hr : ∀ k, L d i (chunk k))
    (hd : (direct.card : ℝ) ≤ A * price a b (F.R i) ε)
    (cover : ∀ z ∈ E, z ∈ direct ∨ ∃ k, z ∈ chunk k) : Exit L ε i d n A E.card where
  count := d'
  bound := hn
  chunk := chunk
  sub := he
  route := hr
  cover := by
    have hs : E ⊆ direct ∪ univ.biUnion chunk := by
      intro z hz
      simpa only [mem_union,mem_biUnion,mem_univ,true_and] using cover z hz
    have h := (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
    have h' : (E.card : ℝ) ≤ direct.card + ∑ k, ((chunk k).card : ℝ) := by exact_mod_cast h
    exact h'.trans (add_le_add_left hd _)
end Exit

section Low
open Polar24.SplitScreen
/-- Actual old masks; no blanket dependence at a high/inactive endpoint. -/
def lowX {m : Polar24.SplitScreen.Mode} {s h j u v D : ℕ} (S : Polar24.SplitScreen.Mask (F.Left i) (F.Right i) m s h j u v)
    (p : F.Left i → Pt h) := ∀ e ∈ S.low, Relations (probe S.E Prod.fst Prod.snd p e.2) (S.tx e.2) D

def lowY {m : Polar24.SplitScreen.Mode} {s h j u v D : ℕ} (S : Polar24.SplitScreen.Mask (F.Left i) (F.Right i) m s h j u v)
    (q : F.Right i → Pt j) := ∀ e ∈ S.low, Relations (probe S.E Prod.snd Prod.fst q e.1) (S.ty e.1) D

end Low

/-- Choose ambient arities, dependence degrees and the fraction kept by the
atlas before the low-packet menu is chosen. -/
structure WindowKey where
  H : ℕ
  J : ℕ
  DX : ℕ
  DY : ℕ
  ρ : ℝ
  pos : 0 < ρ
  le_one : ρ ≤ 1

/-- Successor allowance: can be chosen *after* the low packet's degree
bound becomes known, yet still before parent/labels/walls. -/
structure Allowance where
  fmt : ℕ
  cols : ℕ
  rows : ℕ
  xwalls : ℕ
  ywalls : ℕ
  full : ℝ
  full_nonneg : 0 ≤ full
  col : ℝ
  row : ℝ
  xwall : ℝ
  ywall : ℝ
  extra : ℝ
  rmin : ℕ

namespace Allowance
abbrev slots (q : Allowance) := (q.cols+q.rows)+(q.xwalls+q.ywalls)
/-- `extra` permits a possibly larger direct coefficient on a zero-rank or early exit. -/
def cost (q : Allowance) := max 0 (max q.extra (q.full + (q.col + q.row) + (q.xwall + q.ywall)))
theorem nonneg (q : Allowance) : 0 ≤ q.cost := le_max_left ..
theorem pay (q : Allowance) : q.full + (q.col + q.row) + (q.xwall + q.ywall) ≤ q.cost :=
  (le_max_right ..).trans (le_max_right ..)
end Allowance

open Polar24.SplitScreen in
/-- A single, already re-screened proper positive-rank window. `S.E` is the
actual f886 mask after full queries have been removed, not necessarily the
entire chart-pair bin. The two projections may use different slot embeddings.
All high and wall receipts are for the masks specified in the field types.
-/
structure Cell (L : SourceMask F) (K : WindowKey) (q : Allowance) (N : ℕ)
    (ε : ℝ) (i : F.ι) (E : Finset (F.Pair i)) where
  h : ℕ
  j : ℕ
  bitX : ℕ
  bitY : ℕ
  m : Polar24.SplitScreen.Mode
  shape : Shape a b h j m
  hx : h ≤ K.H
  hy : j ≤ K.J
  xpos : 0 < h
  ypos : 0 < j
  S : Polar24.SplitScreen.Mask (F.Left i) (F.Right i) m (a+b) h j bitX bitY
  eligible : S.E ⊆ F.flags i
  kept : K.ρ * E.card ≤ q.full * price a b (F.R i) ε + S.E.card
  p : F.Left i → Pt h
  y : F.Right i → Pt j
  lowx : ∀ v ∈ F.Y i, Relations (probe S.low Prod.fst Prod.snd p v) (cap m (a+b) h j bitY) K.DX
  lowy : ∀ u ∈ F.X i, Relations (probe S.low Prod.snd Prod.fst y u) (cap m.rev (a+b) j h bitX) K.DY
  highx : Exit L ε i q.fmt q.cols q.col S.highCol.card
  highy : Exit L ε i q.fmt q.rows q.row S.highRow.card
  wallx : ∀ g : Poly h, g ≠ 0 → g.totalDegree ≤ N → Exit L ε i q.fmt q.xwalls q.xwall (wallMask S.low Prod.fst p g).card
  wally : ∀ g : Poly j, g ≠ 0 → g.totalDegree ≤ N → Exit L ε i q.fmt q.ywalls q.ywall (wallMask S.low Prod.snd y g).card

/-- Either a direct/external early exit, or an actual proper positive cell. -/
def Offers (L : SourceMask F) (K : WindowKey) (q : Allowance) (N : ℕ) (ε : ℝ) (i : F.ι) (E : Finset (F.Pair i)) : Prop :=
  Nonempty (Exit L ε i q.fmt q.slots q.cost E.card) ∨ Nonempty (Cell L K q N ε i E)

/-- All successors are at the format chosen after the menu, with ONE arm
allowed to completely reset its support representation. -/
def arm (M : ℕ → SourceMask F) (H : SourceMask F) (r : ℕ) : Option (Fin r) → SourceMask F
  | none => H
  | some t => M t.val
abbrev Prior (M : ℕ → SourceMask F) (H : SourceMask F) (r : ℕ) : SourceMask F := fun d i E => ∃ k, arm M H r k d i E

theorem prior_ext {M : ℕ → SourceMask F} {H : SourceMask F} {r d : ℕ} {E : Finset (F.Pair i)} (h : H d i E) :
    Prior M H r d i E := ⟨none,h⟩

theorem prior_rank {M : ℕ → SourceMask F} {H : SourceMask F} {r t d : ℕ} {E : Finset (F.Pair i)} (lt : t < r) (h : M t d i E) :
    Prior M H r d i E := ⟨some ⟨t,lt⟩,h⟩

/-- No tolerance or recursive constant is an input to a geometric selection.
At each fixed rank/format the atlas sizes/fraction and dependence bounds
precede any positive cell; native-wall limits can depend on the new `N`. -/
def Geometry (M : ℕ → SourceMask F) (H : SourceMask F) (ε : ℝ) : Prop :=
  ∀ r d, ∃ K : WindowKey, ∀ N, ∃ q : Allowance, ∀ i, max N q.rmin ≤ F.R i →
    ∀ E ⊆ F.flags i, M r d i E → Offers (Prior M H r) K q N ε i E

/-- Finite bins on the ORIGINAL flags. Use `ofCover` on the selected kind
bins; the bound precedes i. This does not demand the bins remain uniformly
good at smaller radii. -/
def Initial (M : ℕ → SourceMask F) (ε : ℝ) : Prop :=
  ∃ (r d count Rmin : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ i : F.ι, Rmin ≤ F.R i →
    Nonempty (Exit (fun d i E => ∃ t : Fin (r+1), M t.val d i E) ε i d count A (F.flags i).card)

end Erdos1083.PositiveScreenFold11
