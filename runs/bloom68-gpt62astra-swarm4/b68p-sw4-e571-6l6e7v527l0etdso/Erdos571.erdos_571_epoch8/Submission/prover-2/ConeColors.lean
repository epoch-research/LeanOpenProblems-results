import Submission.ApexGraph

/-! Coloring and connectivity of the two-apex subdivision of a bipartite skeleton. -/

open SimpleGraph

namespace Erdos571.Apex.Skel

variable {V : Type} (S : Skel V) {m : ℕ}

/-- Orient each subdivided edge from the old `false` side, and color by the parity of
its depth. Thus the old `true` tips have color `true` exactly for odd path length.
Each apex has the opposite color from the tips to which it can attach. -/
def coneSide (m : ℕ) : S.ConeV m → Bool
  | .inl b => !((m + 1).bodd && b)
  | .inr (.inl x) => (m + 1).bodd && S.side x
  | .inr (.inr (_, i)) => (i.val + 1).bodd

@[simp] lemma coneSide_ax (b : Bool) : S.coneSide m (ax b) = !((m + 1).bodd && b) := rfl

@[simp] lemma coneSide_tip (x : V) : S.coneSide m (tip x) = ((m + 1).bodd && S.side x) := rfl

@[simp] lemma coneSide_mid (e : S.Edge) (i : Fin m) :
    S.coneSide m (mid e i) = (i.val + 1).bodd := rfl

/-- This formula includes both endpoints, even when there are no interior vertices. -/
@[simp] lemma coneSide_pos (e : S.Edge) (i : Fin (m + 2)) :
    S.coneSide m (S.pos m e i) = i.val.bodd := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [e.2.2]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [S.right_side]
    · simp

theorem coneSide_proper (m : ℕ) (attach : V → Prop) {u v : S.ConeV m}
    (h : (S.coneOn m attach).Adj u v) : S.coneSide m u ≠ S.coneSide m v := by
  refine S.coneOn_map (G' := completeGraph Bool) (S.coneSide m) ?_ ?_ h
  · exact fun _ _ => Bool.not_ne_self _
  · intro e i
    rw [SimpleGraph.top_adj, coneSide_pos, coneSide_pos, Fin.val_castSucc, Fin.val_succ,
      Nat.bodd_succ]
    exact (Bool.not_ne_self _).symm

/-- The optionally attached cone, equipped with its subdivision coloring. -/
def coneSkel (m : ℕ) (attach : V → Prop) : Skel (S.ConeV m) where
  G := S.coneOn m attach
  side := S.coneSide m
  proper := S.coneSide_proper m attach

@[simp] lemma coneSkel_G (m : ℕ) (attach : V → Prop) :
    (S.coneSkel m attach).G = S.coneOn m attach := rfl

@[simp] lemma coneSkel_side (m : ℕ) (attach : V → Prop) :
    (S.coneSkel m attach).side = S.coneSide m := rfl

/-- Every position on a subdivided edge can be reached along that edge, starting at
its `false` endpoint. No apex attachments are needed. -/
lemma tip_reachable_pos (attach : V → Prop) (e : S.Edge) (i : Fin (m + 2)) :
    (S.coneOn m attach).Reachable (tip e.1.1) (S.pos m e i) := by
  induction i using Fin.induction with
  | zero => simp
  | succ j ih => exact ih.trans (S.step_adj attach e j).reachable

lemma tip_reachable_of_adj (attach : V → Prop) {x y : V} (h : S.G.Adj x y) :
    (S.coneOn m attach).Reachable (tip x) (tip y) := by
  have along (e : S.Edge) : (S.coneOn m attach).Reachable (tip e.1.1) (tip e.1.2) := by
    simpa only [pos_last] using S.tip_reachable_pos attach e (Fin.last (m + 1))
  cases hx : S.side x with
  | false => exact along ⟨(x, y), h, hx⟩
  | true =>
    have hy : S.side y = false := by
      have hne := S.proper h
      cases h' : S.side y <;> simp_all
    exact (along ⟨(y, x), h.symm, hy⟩).symm

/-- Lift a walk between skeleton vertices by replacing each step by the corresponding
subdivided edge, traversed in either direction. -/
lemma tip_reachable_of_reachable (attach : V → Prop) {x y : V} (h : S.G.Reachable x y) :
    (S.coneOn m attach).Reachable (tip x) (tip y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .rfl
  | cons h _ ih => exact (S.tip_reachable_of_adj attach h).trans ih

/-- If the skeleton is connected, the only additional requirement for connectivity is
that each apex has a tip to attach to. -/
theorem coneOn_connected (m : ℕ) (attach : V → Prop) (hconn : S.G.Connected)
    (hattach : ∀ b : Bool, ∃ x, attach x ∧ S.side x = b) : (S.coneOn m attach).Connected := by
  obtain ⟨x₀⟩ := hconn.nonempty
  have ht (x : V) : (S.coneOn m attach).Reachable (tip x₀) (tip x) :=
    S.tip_reachable_of_reachable attach (hconn x₀ x)
  refine (connected_iff_exists_forall_reachable _).mpr ⟨tip x₀, ?_⟩
  rintro (b | x | ⟨e, i⟩)
  · obtain ⟨x, hx, rfl⟩ := hattach b
    exact (ht x).trans (S.apex_adj attach hx).reachable.symm
  · exact ht x
  · apply (ht e.1.1).trans
    simpa only [pos_mid] using S.tip_reachable_pos attach e i.castSucc.succ

/-- When `attach` marks the old nonroots of both colors, each new color occurs either
at the tip of an old nonroot or at a private subdivision vertex. For even path length
all tips are `false`, so we use the first interior vertex of an edge for `true`. -/
theorem exists_nonroot_coneSide (m : ℕ) (attach : V → Prop) (hconn : S.G.Connected)
    (hattach : ∀ b : Bool, ∃ x, attach x ∧ S.side x = b) (b : Bool) :
    (∃ x, attach x ∧ S.coneSide m (tip x) = b) ∨
      ∃ (e : S.Edge) (i : Fin m), S.coneSide m (mid e i) = b := by
  obtain ⟨x, hx, hxb⟩ := hattach b
  cases hk : (m + 1).bodd with
  | true => exact .inl ⟨x, hx, by rw [coneSide_tip, hk, Bool.true_and, hxb]⟩
  | false =>
    cases b with
    | false => exact .inl ⟨x, hx, by rw [coneSide_tip, hk, Bool.false_and]⟩
    | true =>
      obtain ⟨y, _, hy⟩ := hattach false
      have hyx : y ≠ x := by rintro rfl; simp_all
      obtain ⟨z, hz⟩ := (hconn y x).nonempty_neighborSet_left hyx
      have hm : m ≠ 0 := by rintro rfl; simp at hk
      exact .inr ⟨⟨(y, z), hz, hy⟩, ⟨0, Nat.pos_of_ne_zero hm⟩, Nat.bodd_one⟩

end Erdos571.Apex.Skel
