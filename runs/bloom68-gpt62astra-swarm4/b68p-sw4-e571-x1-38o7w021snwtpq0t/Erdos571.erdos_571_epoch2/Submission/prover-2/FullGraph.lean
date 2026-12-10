import Submission.FullShape

/-!
# The edge-indexed full two-apex lift

Each old vertex supplies a spoke and each old edge supplies `k` consecutive
path segments. The parity coloring orients these edges without changing the
simple graph, and embeddings preserving the old orientations lift to the result.
-/

namespace Erdos571.Rooted

namespace OG
open Lift
variable {V E : Type}

/-- The path color is the parity of its position, including both old endpoints. -/
@[simp] theorem fside_spot (T : OG V E) (k : ℕ) (e : E) (i : Fin (k+1)) :
    T.fside k (spot T.l T.r k e i) = decide (i.val % 2 = 1) := by
  unfold spot
  split
  · rename_i h
    simp [ux, fside, T.hl, h]
  · rename_i h₀
    split
    · simp [ui, fside, Nat.sub_add_cancel (by omega : 1 ≤ i.val)]
    · rename_i h
      have hlast : i.val = k := by omega
      simp [ux, fside, T.hr, hlast]

private theorem raw_opposite (T : OG V E) (k : ℕ) (b : FE V E k) :
    T.fside k (T.rawR k b) = !(T.fside k (T.rawL k b)) := by
  rcases b with v | ⟨e, i⟩
  · simp [rawL, rawR, fside, ux, ua]
  · simp only [rawL, rawR, fside_spot, Fin.val_succ, Fin.val_castSucc]
    by_cases h : i.val % 2 = 1
    · simp [h, show (i.val+1) % 2 ≠ 1 by omega]
    · simp [h, show (i.val+1) % 2 = 1 by omega]

/-- Swapping for the orientation does not change the unordered edge. -/
theorem fL_fR_pair (T : OG V E) (k : ℕ) (b : FE V E k) :
    s(T.fL k b, T.fR k b) = s(T.rawL k b, T.rawR k b) := by
  unfold fL fR
  split
  · exact Sym2.eq_swap
  · rfl

-- The path coordinate distinguishes segments from spokes, orders each segment,
-- and recovers its index. Old endpoints have level zero or k according to side.
private def level (T : OG V E) (k : ℕ) : UV V E k → Option ℕ
  | .inl _ => none
  | .inr (.inl v) => some (if T.side v then k else 0)
  | .inr (.inr (_, i)) => some (i.val+1)

private theorem level_spot (T : OG V E) (k : ℕ) (e : E) (i : Fin (k+1)) :
    level T k (spot T.l T.r k e i) = some i.val := by
  unfold spot
  split
  · rename_i h
    simp [ux, level, T.hl, h]
  · rename_i h₀
    split
    · simp [ui, level, Nat.sub_add_cancel (by omega : 1 ≤ i.val)]
    · rename_i h
      have hlast : i.val = k := by omega
      simp [ux, level, T.hr, hlast]

private theorem ua_ne_spot (T : OG V E) (k : ℕ) (b : Bool) (e : E) (i : Fin (k+1)) :
    ua b ≠ spot T.l T.r k e i := by
  intro h
  have hh := congrArg (level T k) h
  rw [level_spot] at hh
  cases hh

private theorem spoke_ne_segment (T : OG V E) (k : ℕ) (v : V) (e : E) (i : Fin k) :
    s(ua (T.side v), ux v) ≠ s(spot T.l T.r k e i.castSucc, spot T.l T.r k e i.succ) := by
  simp [ua_ne_spot]

-- Project a segment's first vertex to the old left endpoint, and its second
-- to the old right endpoint; this works for k = 1 and k > 1 uniformly.
private def owner {k : ℕ} (p : E → V) : UV V E k → Option V
  | .inl _ => none
  | .inr (.inl v) => some v
  | .inr (.inr (e, _)) => some (p e)

private theorem owner_castSucc (T : OG V E) (k : ℕ) (e : E) (i : Fin k) :
    owner T.l (spot T.l T.r k e i.castSucc) = some (T.l e) := by
  by_cases h : i.val = 0 <;> simp [spot, h, i.isLt, owner, ux, ui]

private theorem owner_succ (T : OG V E) (k : ℕ) (hk : 0 < k) (e : E) (i : Fin k) :
    owner T.r (spot T.l T.r k e i.succ) = some (T.r e) := by
  by_cases hlast : i.val+1 = k
  · simp [spot, hlast, hk.ne', owner, ux]
  · have hint : i.val+1 < k := by omega
    simp [spot, hint, owner, ui]

private theorem segment_injective (T : OG V E) (k : ℕ) (hk : 0 < k) : Function.Injective
    (fun p : E × Fin k => s(spot T.l T.r k p.1 p.2.castSucc, spot T.l T.r k p.1 p.2.succ)) := by
  rintro ⟨e, i⟩ ⟨e', j⟩ h
  rcases Sym2.eq_iff.mp h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have hL : T.l e = T.l e' := by
      simpa only [owner_castSucc, Option.some.injEq] using congrArg (owner T.l) hl
    have hR : T.r e = T.r e' := by
      simpa only [owner_succ T k hk, Option.some.injEq] using congrArg (owner T.r) hr
    have he : e = e' := T.inj (by dsimp only; rw [hL, hR])
    have hi : i = j := Fin.ext (by
      simpa only [level_spot, Fin.val_castSucc, Option.some.injEq] using congrArg (level T k) hl)
    simp [he, hi]
  · have x := congrArg (level T k) hl
    have y := congrArg (level T k) hr
    simp [level_spot] at x y
    omega

private theorem raw_injective (T : OG V E) (k : ℕ) (hk : 0 < k) :
    Function.Injective (fun b : FE V E k => s(T.rawL k b, T.rawR k b)) := by
  rintro (v | ⟨e, i⟩) (w | ⟨f, j⟩) h
  · rcases Sym2.eq_iff.mp h with ⟨_, h₂⟩ | ⟨h₁, _⟩
    · simpa [rawR, ux] using h₂
    · cases h₁
  · exact (spoke_ne_segment T k v f j h).elim
  · exact (spoke_ne_segment T k w e i h.symm).elim
  · exact congrArg Sum.inr (segment_injective T k hk h)

/-- Orient the edges of the full two-apex path lift from the false to the true side. -/
def full (T : OG V E) (k : ℕ) (hk : 0 < k) : OG (UV V E k) (FE V E k) where
  l := T.fL k
  r := T.fR k
  side := T.fside k
  hl b := by
    cases h : T.fside k (T.rawL k b) <;> simp [fL, raw_opposite, h]
  hr b := by
    cases h : T.fside k (T.rawL k b) <;> simp [fR, raw_opposite, h]
  inj := by
    intro a b h
    apply raw_injective T k hk
    simpa only [fL_fR_pair] using h

/-- Forgetting the orientation gives precisely the full two-apex path lift. -/
theorem full_graph (T : OG V E) (k : ℕ) (hk : 0 < k) :
    (T.full k hk).G = apexLift T.l T.r T.side k := by
  apply congrArg SimpleGraph.fromEdgeSet
  change Set.range (fun b : FE V E k => s(T.fL k b, T.fR k b)) = _
  simp only [fL_fR_pair]
  ext p
  constructor
  · rintro ⟨v | ⟨e,i⟩, rfl⟩
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨(e, i), rfl⟩
  · rintro (⟨v, rfl⟩ | ⟨⟨e, i⟩, rfl⟩)
    · exact ⟨.inl v, rfl⟩
    · exact ⟨.inr (e, i), rfl⟩

end OG
namespace OMap
open Lift OG
variable {V E W F : Type} {T : OG V E} {H : OG W F}

/-- Lift a vertex embedding: keep the two apices and all position indices. -/
def fullVertex (f : OMap T H) (k : ℕ) : UV V E k ↪ UV W F k :=
  (Function.Embedding.refl Bool).sumMap (f.v.sumMap (f.e.prodMap (.refl _)))

/-- Lift an edge embedding: spokes follow old vertices and segments follow old edges. -/
def fullEdge (f : OMap T H) (k : ℕ) : FE V E k ↪ FE W F k :=
  f.v.sumMap (f.e.prodMap (.refl _))

@[simp] theorem fullVertex_ua (f : OMap T H) (k : ℕ) (b : Bool) :
    f.fullVertex k (ua b) = ua b := rfl

@[simp] theorem fullVertex_ux (f : OMap T H) (k : ℕ) (w : V) :
    f.fullVertex k (ux w) = ux (f.v w) := rfl

@[simp] theorem fullVertex_ui (f : OMap T H) (k : ℕ) (e : E) (i : Fin (k-1)) :
    f.fullVertex k (ui e i) = ui (f.e e) i := rfl

@[simp] theorem fullVertex_spot (f : OMap T H) (k : ℕ) (e : E) (i : Fin (k+1)) :
    f.fullVertex k (spot T.l T.r k e i) = spot H.l H.r k (f.e e) i := by
  unfold spot
  split
  · simp [f.left]
  · split
    · rfl
    · simp [f.right]

private theorem full_rawL (f : OMap T H) (k : ℕ) (b : FE V E k) :
    H.rawL k (f.fullEdge k b) = f.fullVertex k (T.rawL k b) := by
  rcases b with v | ⟨e, i⟩
  · change ua (H.side (f.v v)) = ua (T.side v)
    rw [f.color]
  · exact (f.fullVertex_spot k e i.castSucc).symm

private theorem full_rawR (f : OMap T H) (k : ℕ) (b : FE V E k) :
    H.rawR k (f.fullEdge k b) = f.fullVertex k (T.rawR k b) := by
  rcases b with v | ⟨e, i⟩
  · rfl
  · exact (f.fullVertex_spot k e i.succ).symm

@[simp] theorem fullVertex_color (f : OMap T H) (k : ℕ) (w : UV V E k) :
    H.fside k (f.fullVertex k w) = T.fside k w := by
  rcases w with b | v | ⟨e, i⟩
  · rfl
  · change (H.side (f.v v) && _) = (T.side v && _)
    rw [f.color]
  · rfl

/-- Apply an oriented embedding to the full two-apex path lifts. -/
def full (f : OMap T H) (k : ℕ) (hk : 0 < k) : OMap (T.full k hk) (H.full k hk) where
  v := f.fullVertex k
  e := f.fullEdge k
  left b := by
    change H.fL k (f.fullEdge k b) = f.fullVertex k (T.fL k b)
    simp only [fL, full_rawL, full_rawR, fullVertex_color]
    split <;> rfl
  right b := by
    change H.fR k (f.fullEdge k b) = f.fullVertex k (T.fR k b)
    simp only [fR, full_rawL, full_rawR, fullVertex_color]
    split <;> rfl
  color := f.fullVertex_color k

end OMap

end Erdos571.Rooted
