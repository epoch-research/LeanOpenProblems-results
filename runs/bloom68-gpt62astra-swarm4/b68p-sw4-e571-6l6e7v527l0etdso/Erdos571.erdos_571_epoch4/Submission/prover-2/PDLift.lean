import Submission.PathDens
import Submission.DensifyLink

/-! # Lifting clean paths in a shadow to copies of path-densified graphs -/

namespace Erdos571

open SimpleGraph Function

variable {V U W : Type*}

/-- Position in a length-`L` path of its `k`-th internal vertex (zero-based). -/
def pdLiftIndex {L : ℕ} (k : Fin (L - 1)) : Fin (L + 1) := ⟨k.val + 1, by omega⟩

@[simp] theorem pdLiftIndex_val {L : ℕ} (k : Fin (L - 1)) : (pdLiftIndex k).val = k.val + 1 := rfl

/-- A simultaneous system of clean paths and two tagged neighborhoods gives a copy.
Only the internal positions have to be globally injective; old endpoints are reused
exactly as prescribed by `F`. No proper-coloring, connectedness, or finiteness
assumption is needed for this construction. -/
theorem pd_isContained_of_lift {F : SimpleGraph V} {χ : V → Bool} {L : ℕ} {G : SimpleGraph W}
    (old : V → W) (anchor : Bool → W) (ho : Injective old) (ha : Injective anchor)
    (hoa : ∀ v b, old v ≠ anchor b) (ht : ∀ v, G.Adj (old v) (anchor (χ v)))
    (p : PDEdge F χ → Fin (L + 1) → W)
    (p0 : ∀ e, p e 0 = old e.val.1) (pL : ∀ e, p e (Fin.last L) = old e.val.2)
    (ps : ∀ e (j : Fin L), G.Adj (p e j.castSucc) (p e j.succ))
    (pi : Injective (fun t : PDEdge F χ × Fin (L - 1) ↦ p t.1 (pdLiftIndex t.2)))
    (po : ∀ e (k : Fin (L - 1)) v, p e (pdLiftIndex k) ≠ old v)
    (pa : ∀ e (k : Fin (L - 1)) b, p e (pdLiftIndex k) ≠ anchor b) : pathDens F χ L ⊑ G := by
  let internal (t : PDEdge F χ × Fin (L - 1)) := p t.1 (pdLiftIndex t.2)
  let f : PDVertex F χ L → W := Sum.elim old (Sum.elim anchor internal)
  have fi : Injective f := ho.sumElim (ha.sumElim pi (fun b t ↦ (pa t.1 t.2 b).symm)) (by
    rintro v (b | ⟨e, k⟩)
    exacts [hoa v b, (po e k v).symm])
  have slot (e : PDEdge F χ) (i : Fin (L + 1)) : f (pdSlot F χ L e i) = p e i := by
    have hz : (0 : Fin (L + 1)).val = 0 := rfl
    have hl : (Fin.last L).val = L := rfl
    unfold pdSlot
    split_ifs with h₀ h₁
    · have hi : i = 0 := Fin.ext (by omega)
      exact (p0 e).symm.trans (congrArg (p e) hi.symm)
    · have hi : i = Fin.last L := Fin.ext (by omega)
      exact (pL e).symm.trans (congrArg (p e) hi.symm)
    · change p e (pdLiftIndex ⟨i.val - 1, _⟩) = p e i
      apply congrArg (p e) (Fin.ext ?_)
      change i.val - 1 + 1 = i.val
      omega
  have step (e : PDEdge F χ) (j : Fin L) :
      G.Adj (f (pdSlot F χ L e j.castSucc)) (f (pdSlot F χ L e j.succ)) := by
    simpa only [slot] using ps e j
  refine ⟨⟨⟨f, ?_⟩, fi⟩⟩
  intro a b h
  rcases h.2 with h | h <;> rcases h with h | h <;>
    first
    | obtain ⟨e, j, rfl, rfl⟩ := h; first | exact step e j | exact (step e j).symm
    | obtain ⟨v, rfl, rfl⟩ := h; first | exact ht v | exact (ht v).symm

/-- Reversing a path also reverses the order of its internal vertices. -/
@[simp] theorem pdLiftIndex_rev {L : ℕ} (k : Fin (L - 1)) :
    (pdLiftIndex k).rev = pdLiftIndex k.rev := by
  apply Fin.ext
  simp only [Fin.val_rev, pdLiftIndex_val]
  omega

private lemma slot_at_pdLiftIndex {J : SimpleGraph U} {φ : U → Bool} {L : ℕ} (e : PDEdge J φ)
    (k : Fin (L - 1)) : pdSlot J φ L e (pdLiftIndex k) = .inr (.inr (e, k)) := by
  have hz : (0 : Fin (L + 1)).val = 0 := rfl
  have hl : (Fin.last L).val = L := rfl
  have hi := pdLiftIndex_val k
  unfold pdSlot
  split_ifs <;> first | omega | rfl

/-- Transport a color-aligned copy, allowing a permutation of the two colors.
If the colors are interchanged, both the ordering of each edge's endpoints and
all positions of its path are reversed. -/
theorem pd_isContained_of_alignedCopy {F : SimpleGraph V} {J : SimpleGraph U}
    {χ : V → Bool} {φ : U → Bool} {L : ℕ} (hL : 0 < L) (f : F.Copy J)
    (ρ : Equiv.Perm Bool) (align : ∀ v, φ (f v) = ρ (χ v)) :
    pathDens F χ L ⊑ pathDens J φ L := by
  -- `perm` acts on ordered endpoint pairs; `dir` acts on path positions.
  let perm : Equiv.Perm (U × U) := if ρ false then Equiv.prodComm U U else Equiv.refl _
  let pair := perm ∘ Prod.map f f
  let dir (m : ℕ) : Equiv.Perm (Fin m) := if ρ false then Fin.revPerm else Equiv.refl _
  have hρ : ρ true = !(ρ false) := by
    have hne : ρ true ≠ ρ false := ρ.injective.ne (by decide)
    cases h₀ : ρ false <;> cases h₁ : ρ true <;> simp_all
  let edge (e : PDEdge F χ) : PDEdge J φ := ⟨pair e.val, by
    cases h : ρ false <;> simp [pair, perm, h, align, e.property.2.1, e.property.2.2, hρ] <;>
      first | exact f.toHom.map_adj e.property.1 | exact (f.toHom.map_adj e.property.1).symm⟩
  have edge_inj : Injective edge := by
    intro e e' h
    apply Subtype.ext
    apply (f.injective.prodMap f.injective)
    exact perm.injective (congrArg Subtype.val h)
  let q (e : PDEdge F χ) (i : Fin (L + 1)) := pdSlot J φ L (edge e) (dir (L + 1) i)
  have inside (e : PDEdge F χ) (k : Fin (L - 1)) :
      q e (pdLiftIndex k) = .inr (.inr (edge e, dir (L - 1) k)) := by
    cases h : ρ false <;> simp [q, dir, h, slot_at_pdLiftIndex]
  refine pd_isContained_of_lift (pdOld J φ L ∘ f) (pdAnchor J φ L ∘ ρ)
    (Sum.inl_injective.comp f.injective)
    ((Sum.inr_injective.comp Sum.inl_injective).comp ρ.injective) ?_ ?_ q ?_ ?_ ?_ ?_ ?_ ?_
  · intro v b; simp [pdOld, pdAnchor]
  · intro v; simp only [comp_apply, ← align v]; apply pd_adj_anchor
  · intro e; cases h : ρ false <;> simp [q, dir, h, pdSlot, edge, pair, perm, hL.ne']
  · intro e; cases h : ρ false <;> simp [q, dir, h, pdSlot, edge, pair, perm, hL.ne']
  · intro e j
    have step (r : Fin L) : (pathDens J φ L).Adj (pdSlot J φ L (edge e) r.castSucc)
        (pdSlot J φ L (edge e) r.succ) := by apply pd_adj_slot
    cases h : ρ false
    · simpa [q, dir, h] using step j
    · simpa [q, dir, h, Fin.rev_castSucc, Fin.rev_succ] using (step j.rev).symm
  · rintro ⟨e, k⟩ ⟨e', k'⟩ h
    have heq : (edge e, dir (L - 1) k) = (edge e', dir (L - 1) k') :=
      Sum.inr.inj (Sum.inr.inj ((inside e k).symm.trans (h.trans (inside e' k'))))
    exact Prod.ext (edge_inj (congrArg Prod.fst heq)) ((dir _).injective (congrArg Prod.snd heq))
  · intro e k v; simp [inside, pdOld]
  · intro e k b; simp [inside, pdAnchor]

/-- Path densification preserves containment of connected, properly two-colored
patterns, even when the supplied copy is not color-preserving. -/
theorem pd_isContained_of_isContained {F : SimpleGraph V} {J : SimpleGraph U}
    {χ : V → Bool} {φ : U → Bool} {L : ℕ} (hL : 0 < L) (hF : F.Connected)
    (hχ : ∀ ⦃v w⦄, F.Adj v w → χ v ≠ χ w) (hφ : ∀ ⦃z z'⦄, J.Adj z z' → φ z ≠ φ z')
    (hc : F ⊑ J) : pathDens F χ L ⊑ pathDens J φ L := by
  obtain ⟨f⟩ := hc
  obtain ⟨ρ, hρ⟩ := exists_equiv_bool_coloring F hF χ (φ ∘ f) hχ
    (fun {_ _} h ↦ hφ (f.toHom.map_adj h))
  exact pd_isContained_of_alignedCopy hL f ρ hρ

/-- Lift an arbitrary copy of the pattern in a bipartite shadow. The host data
are indexed by the shadow itself, not by the copy: the caller chooses only one
orientation for each shadow edge and need not find a color-preserving copy. -/
theorem pd_isContained_of_shadow {F : SimpleGraph V} {J : SimpleGraph U} {G : SimpleGraph W}
    {χ : V → Bool} {φ : U → Bool} {L : ℕ} (hL : 0 < L) (hF : F.Connected)
    (hχ : ∀ ⦃v w⦄, F.Adj v w → χ v ≠ χ w) (hφ : ∀ ⦃z z'⦄, J.Adj z z' → φ z ≠ φ z')
    (hc : F ⊑ J) (old : U → W) (anchor : Bool → W)
    (ho : Injective old) (ha : Injective anchor) (hoa : ∀ z b, old z ≠ anchor b)
    (ht : ∀ z, G.Adj (old z) (anchor (φ z))) (p : PDEdge J φ → Fin (L + 1) → W)
    (p0 : ∀ e, p e 0 = old e.val.1) (pL : ∀ e, p e (Fin.last L) = old e.val.2)
    (ps : ∀ e (j : Fin L), G.Adj (p e j.castSucc) (p e j.succ))
    (pi : Injective (fun t : PDEdge J φ × Fin (L - 1) ↦ p t.1 (pdLiftIndex t.2)))
    (po : ∀ e (k : Fin (L - 1)) z, p e (pdLiftIndex k) ≠ old z)
    (pa : ∀ e (k : Fin (L - 1)) b, p e (pdLiftIndex k) ≠ anchor b) : pathDens F χ L ⊑ G :=
  (pd_isContained_of_isContained hL hF hχ hφ hc).trans
    (pd_isContained_of_lift old anchor ho ha hoa ht p p0 pL ps pi po pa)

end Erdos571
