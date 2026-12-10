import Submission.ApexGraph

/-! Edge counts for a bipartite skeleton and its optionally attached subdivision. -/

open SimpleGraph Function

namespace Erdos571.Apex.Skel

variable {V : Type} (S : Skel V)

/-- Forgetting the orientation towards the `true` side gives exactly the edge set. -/
noncomputable def edgeEquiv : S.Edge ≃ S.G.edgeSet := by
  refine Equiv.ofBijective (fun e : S.Edge => (⟨s(e.1.1, e.1.2), e.2.1⟩ : S.G.edgeSet)) ⟨?_, ?_⟩
  · intro e f h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hx, hy⟩ | ⟨hx, _⟩
    · exact Subtype.ext (Prod.ext hx hy)
    · have hside := congrArg S.side hx
      rw [e.2.2, S.right_side f] at hside
      contradiction
  · rintro ⟨z, hz⟩
    induction z using Sym2.inductionOn with
    | _ x y =>
      change S.G.Adj x y at hz
      cases hx : S.side x with
      | false => exact ⟨⟨(x, y), hz, hx⟩, rfl⟩
      | true =>
        have hne := S.proper hz
        have hy : S.side y = false := by cases h : S.side y <;> simp_all
        exact ⟨⟨(y, x), hz.symm, hy⟩, Subtype.ext (Sym2.eq_swap ..)⟩

theorem card_edge : Nat.card S.Edge = Nat.card S.G.edgeSet :=
  Nat.card_congr S.edgeEquiv

variable {m : ℕ}

/-- All paths are directed from level `0` to level `m + 1`; the apices are off the paths. -/
private def pathLevel (m : ℕ) : S.ConeV m → ℕ
  | .inl _ => m + 2
  | .inr (.inl x) => if S.side x then m + 1 else 0
  | .inr (.inr (_, i)) => i.val + 1

private lemma pathLevel_pos (e : S.Edge) (i : Fin (m + 2)) :
    S.pathLevel m (S.pos m e i) = i.val := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [pathLevel, tip, e.2.2]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [pathLevel, tip, S.right_side]
    · simp [pathLevel, mid]

private lemma pos_ne_ax (e : S.Edge) (i : Fin (m + 2)) (b : Bool) :
    S.pos m e i ≠ ax b := by
  intro h
  have h' := congrArg (S.pathLevel m) h
  rw [pathLevel_pos] at h'
  exact i.isLt.ne h'

/-- A tip is adjacent to the apex of its own side exactly when it is attached. -/
lemma apex_adj_tip_iff (attach : V → Prop) {b : Bool} {x : V} :
    (S.coneOn m attach).Adj (ax b) (tip x) ↔ attach x ∧ b = S.side x := by
  constructor
  · rintro ((⟨y, hy, hb, hxy⟩ | ⟨e, i, h, _⟩) | (⟨y, _, h, _⟩ | ⟨e, i, _, h⟩))
    · have hxy' : x = y := Sum.inl.inj (Sum.inr.inj hxy)
      subst y
      exact ⟨hy, Sum.inl.inj hb⟩
    · exact (S.pos_ne_ax e _ b h.symm).elim
    · cases h
    · exact (S.pos_ne_ax e _ b h.symm).elim
  · rintro ⟨hx, rfl⟩
    exact S.apex_adj attach hx

lemma not_apex_adj_of_not_attach {attach : V → Prop} {b : Bool} {x : V} (hx : ¬attach x) :
    ¬(S.coneOn m attach).Adj (ax b) (tip x) := fun h => hx ((S.apex_adj_tip_iff attach).mp h).1

/-- Read an original endpoint: an interior remembers its entire skeleton edge, and a tip
remembers its own vertex. -/
private def endpoint (p : V × V → V) : S.ConeV m → Option V
  | .inl _ => none
  | .inr (.inl x) => some x
  | .inr (.inr (e, _)) => some (p e.1)

private lemma endpoint_left (e : S.Edge) (i : Fin (m + 1)) :
    S.endpoint Prod.fst (S.pos m e i.castSucc) = some e.1.1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [endpoint, tip]
  · simp [Fin.castSucc_succ, endpoint, mid]

private lemma endpoint_right (e : S.Edge) (i : Fin (m + 1)) :
    S.endpoint Prod.snd (S.pos m e i.succ) = some e.1.2 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [endpoint, tip]
  · simp [endpoint, mid]

private def stepPair (m : ℕ) (p : S.Edge × Fin (m + 1)) : Sym2 (S.ConeV m) :=
  s(S.pos m p.1 p.2.castSucc, S.pos m p.1 p.2.succ)

private lemma stepPair_injective (m : ℕ) : Injective (S.stepPair m) := by
  rintro ⟨e, i⟩ ⟨f, j⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hx := congrArg (S.endpoint Prod.fst) h₁
    have hy := congrArg (S.endpoint Prod.snd) h₂
    have hi := congrArg (S.pathLevel m) h₁
    simp only [endpoint_left, Option.some.injEq] at hx
    simp only [endpoint_right, Option.some.injEq] at hy
    simp only [pathLevel_pos, Fin.val_castSucc] at hi
    exact Prod.ext (Subtype.ext (Prod.ext hx hy)) (Fin.ext hi)
  · -- A forward step cannot also be a backward step, since its level increases by one.
    have hi := congrArg (S.pathLevel m) h₁
    have hj := congrArg (S.pathLevel m) h₂
    simp only [pathLevel_pos, Fin.val_castSucc, Fin.val_succ] at hi hj
    omega

private lemma apexPair_ne_step (x : V) (p : S.Edge × Fin (m + 1)) :
    s(ax (S.side x), tip x) ≠ S.stepPair m p := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;> exact S.pos_ne_ax p.1 _ _ h₁.symm

private def indexedEdge (m : ℕ) (attach : V → Prop) :
    {x // attach x} ⊕ (S.Edge × Fin (m + 1)) → (S.coneOn m attach).edgeSet
  | .inl x => ⟨s(ax (S.side x.1), tip x.1), S.apex_adj attach x.2⟩
  | .inr p => ⟨S.stepPair m p, S.step_adj attach p.1 p.2⟩

/-- Each cone edge is either the apex edge of one attached tip, or one step of one
subdivided edge. This also holds for an unsubdivided skeleton (`m = 0`). -/
noncomputable def coneOnEdgeEquiv (m : ℕ) (attach : V → Prop) :
    {x // attach x} ⊕ (S.Edge × Fin (m + 1)) ≃ (S.coneOn m attach).edgeSet := by
  refine Equiv.ofBijective (S.indexedEdge m attach) ⟨?_, ?_⟩
  · intro a b hab
    have h := congrArg Subtype.val hab
    rcases a with x | p <;> rcases b with y | q
    · rcases Sym2.eq_iff.mp h with ⟨_, hxy⟩ | ⟨h', _⟩
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (Sum.inr.inj hxy)))
      · cases h'
    · exact (S.apexPair_ne_step x.1 q h).elim
    · exact (S.apexPair_ne_step y.1 p h.symm).elim
    · exact congrArg Sum.inr (S.stepPair_injective m h)
  · rintro ⟨z, hz⟩
    induction z using Sym2.inductionOn with
    | _ u v =>
      change (S.coneOn m attach).Adj u v at hz
      have cover {a b : S.ConeV m} (h : S.forward m attach a b) :
          ∃ c, (S.indexedEdge m attach c).val = s(a, b) := by
        rcases h with ⟨x, hx, rfl, rfl⟩ | ⟨e, i, rfl, rfl⟩
        · exact ⟨.inl ⟨x, hx⟩, rfl⟩
        · exact ⟨.inr (e, i), rfl⟩
      rcases hz with h | h
      · obtain ⟨c, hc⟩ := cover h
        exact ⟨c, Subtype.ext hc⟩
      · obtain ⟨c, hc⟩ := cover h
        exact ⟨c, Subtype.ext (hc.trans (Sym2.eq_swap ..))⟩

/-- There is one new edge per attachment and `m + 1` path edges per skeleton edge. -/
theorem card_coneOn_edgeSet [Finite V] (m : ℕ) (attach : V → Prop) :
    Nat.card (S.coneOn m attach).edgeSet = Nat.card {x // attach x} + (m + 1) * Nat.card S.Edge := by
  rw [← Nat.card_congr (S.coneOnEdgeEquiv m attach), Nat.card_sum, Nat.card_prod, Nat.card_fin,
    Nat.mul_comm]

end Erdos571.Apex.Skel
