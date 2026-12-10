import Submission.AnchoredRoutes
import Submission.Lower.ExtensionLemmas
import Submission.Lower.ColorBasic

/-! # Transferring a system of anchored routes to a copy of a rooted power -/
namespace Erdos571.Lower

open SimpleGraph

/-- Port type for the extended pattern: two anchors, the old branch vertices, and the
`k-1` interior positions of the path associated with each old edge in each copy. -/
abbrev EPorts (r a b k t : ℕ) :=
  Bool ⊕ ((Fin r ⊕ Fin t × Fin a) ⊕ ((Fin t × Fin b) × Fin (k - 1)))

noncomputable def extPack {r a b k t : ℕ} :
    EPorts r a b k t ≃ (Fin (r+2) ⊕ Fin t × Fin (a+(k-1)*b)) :=
  (show EPorts r a b k t ≃ (ERoot r ⊕ Fin t × EFree a b k) from {
    toFun := fun
      | .inl c => .inl (.inr c)
      | .inr (.inl (.inl u)) => .inl (.inl u)
      | .inr (.inl (.inr (j,i))) => .inr (j, .inl i)
      | .inr (.inr ((j,e),l)) => .inr (j, .inr (e, l))
    invFun := fun
      | .inl (.inr c) => .inl c
      | .inl (.inl u) => .inr (.inl (.inl u))
      | .inr (j,.inl i) => .inr (.inl (.inr (j,i)))
      | .inr (j,.inr (e,l)) => .inr (.inr ((j,e),l))
    left_inv := by rintro (c|((i|⟨j,i⟩)|⟨⟨j,e⟩,l⟩)) <;> rfl
    right_inv := by rintro ((u|c)|⟨j,(i|⟨e,l⟩)⟩) <;> rfl
  }).trans (Equiv.sumCongr (extRidx r) ((Equiv.refl (Fin t)).prodCongr (extAidx a b k)))

abbrev powSrc {r a b t : ℕ} (P : Pattern r a b) (e : Fin t × Fin b) := node e.1 (P.src e.2)
abbrev powDst {r a b t : ℕ} (P : Pattern r a b) (e : Fin t × Fin b) := node e.1 (P.dst e.2)

private def extNode {r a b k t : ℕ} (j : Fin t) (v : ERoot r ⊕ EFree a b k) : EPorts r a b k t :=
  match v with
  | .inl (.inl u) => .inr (.inl (.inl u))
  | .inl (.inr c) => .inl c
  | .inr (.inl u) => .inr (.inl (.inr (j,u)))
  | .inr (.inr (e,l)) => .inr (.inr ((j,e),l))

private theorem extPack_extNode {r a b k t : ℕ} (j : Fin t) (v : ERoot r ⊕ EFree a b k) :
    extPack (extNode j v) = node j (Sum.map (extRidx r) (extAidx a b k) v) := by
  rcases v with ((i|c)|(i|⟨e,l⟩)) <;> rfl

private theorem extNode_old {r a b k t : ℕ} (j : Fin t) (v : Fin r ⊕ Fin a) :
    extNode (b:=b) (k:=k) j (extOld v) = Sum.inr (.inl (node j v)) := by
  cases v <;> rfl

private abbrev place {r a b k t : ℕ} {X : Type*} {G : SimpleGraph X} {P : Pattern r a b}
    {col : Fin r ⊕ Fin a → Bool} (h : AnchoredRoutes G (powSrc (t:=t) P) (powDst P) (powerColor col) k) :
    EPorts r a b k t → X :=
  Sum.elim h.anchor (Sum.elim h.branch (fun ei => h.route ei.1 ⟨ei.2.val+1, by omega⟩))

private theorem place_point {r a b k t : ℕ} {X : Type*} {G : SimpleGraph X} {P : Pattern r a b}
    {col : Fin r ⊕ Fin a → Bool} (hk : 0 < k)
    (h : AnchoredRoutes G (powSrc (t:=t) P) (powDst P) (powerColor col) k)
    (j : Fin t) (e : Fin b) (i : Fin (k+1)) :
    place h (extNode j (extPoint P k e i)) = h.route (j,e) i := by
  by_cases hi : i.val = 0
  · have hi' : i = 0 := Fin.ext hi
    subst i
    rw [h.start]
    simp [extPoint, extNode_old, place]
  by_cases hl : i.val = k
  · have hl' : i = Fin.last k := Fin.ext hl
    subst i
    rw [h.finish]
    simp [extPoint, Fin.last, hk.ne', extNode_old, place]
  · simp [extPoint, hi, hl, place, extNode]
    congr 2
    omega

/-- The subdivision and new anchoring of a clean `t`-power is contained in any graph
with a compatible system of routes for the edge-indexed old `t`-power. -/
theorem Pattern.extension_power_contained {r a b k t : ℕ} {X : Type*} {G : SimpleGraph X}
    (P : Pattern r a b) (col : Fin r ⊕ Fin a → Bool) (hk : 0 < k)
    (h : AnchoredRoutes G (powSrc (t:=t) P) (powDst P) (powerColor col) k) :
    (P.extension col k hk).power t ⊑ G := by
  classical
  let f := (place h) ∘ (extPack (r:=r) (a:=a) (b:=b) (k:=k) (t:=t)).symm
  have hpack (j : Fin t) (v : ERoot r ⊕ EFree a b k) :
      f (node j (Sum.map (extRidx r) (extAidx a b k) v)) = place h (extNode j v) := by
    simp [← extPack_extNode, f]
  have hadj (j : Fin t) (e' : Fin (k*b+a)) :
      G.Adj (f (node j ((P.extension col k hk).src e'))) (f (node j ((P.extension col k hk).dst e'))) := by
    obtain ⟨e, rfl⟩ := (extEidx a b k).surjective e'
    rw [P.extension_src, P.extension_dst, hpack, hpack]
    cases e with
    | inl p =>
      rcases p with ⟨e,i⟩
      simp only [extSrc, extDst, place_point hk]
      exact h.walk _ _
    | inr i => exact h.attach (.inr (j, i))
  refine ⟨⟨⟨f, ?_⟩, h.inj.comp extPack.symm.injective⟩⟩
  rintro x y ⟨j,e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact hadj j e
  · exact (hadj j e).symm

end Erdos571.Lower
