import Submission.PolyFresh

/-! The oriented evaluation rows attached to undirected edges of an embedded pattern. -/
namespace TurEx.Poly
noncomputable section
open MvPolynomial

/-- Picking the host orientation does not assume coherence of the pattern. -/
private lemma edge_data {K : Type} [Field K] {b a : ℕ} {f : Polys K b a} {u v : IncV K b a}
    (h : (incGraph f).Adj u v) : ∃ x z w,
    ((u = .inl x ∧ v = .inr (z,w)) ∨ (v = .inl x ∧ u = .inr (z,w))) ∧
    ∀ i, w i = eval (Sum.elim x z) (f i) := by
  rcases u with x | ⟨z,w⟩ <;> rcases v with y | ⟨z',w'⟩
  · exact h.elim
  · exact ⟨x,z',w',.inl ⟨rfl,rfl⟩,h⟩
  · exact ⟨y,z,w,.inr ⟨rfl,rfl⟩,h⟩
  · exact h.elim

private lemma edges_injective (P : Pat) {W : Type} (g : P.V ↪ W) :
    Function.Injective (fun e ↦ s(g (P.left e),g (P.right e))) := by
  intro e f he
  rcases Sym2.eq_iff.mp he with ⟨hl,hr⟩ | ⟨hl,_⟩
  · exact P.uniqueEdge (Prod.ext (g.injective hl) (g.injective hr))
  · have hh := congrArg P.side (g.injective hl)
    simp [P.sl, P.sr] at hh

/-- Each edge gives a distinct input.  If inputs agree, the polynomial fixes the same output,
hence the same unordered host edge. All row entries are coordinates of pattern vertices. -/
theorem rows (P : Pat) {K : Type} [Field K] {b a : ℕ} (hab : a ≤ b) (f : Polys K b a)
    (g : P.V ↪ IncV K b a) (he : ∀ e, (incGraph f).Adj (g (P.left e)) (g (P.right e))) :
    ∃ (q : P.E ↪ (XY b a → K)) (out : P.E → Fin a → K),
      (∀ e i, out e i = eval (q e) (f i)) ∧
      (∀ e j, ∃ v k, coords hab (g v) k = q e j) ∧
      (∀ e i, ∃ v k, coords hab (g v) k = out e i) := by
  choose x z w hs hw using fun e ↦ edge_data (he e)
  let q (e : P.E) := Sum.elim (x e) (z e)
  have hed (e) : s(g (P.left e),g (P.right e)) = s(Sum.inl (x e),Sum.inr (z e,w e)) :=
    Sym2.eq_iff.mpr (by rcases hs e with h | ⟨hr,hl⟩; exacts [.inl h, .inr ⟨hl,hr⟩])
  have hq : Function.Injective q := by
    intro e f h
    have hx : x e = x f := funext fun j ↦ congrFun h (.inl j)
    have hz : z e = z f := funext fun j ↦ congrFun h (.inr j)
    have hwe : w e = w f := funext fun i ↦ by simp only [hw, hx, hz]
    apply edges_injective P g
    dsimp only
    rw [hed, hed, hx, hz, hwe]
  refine ⟨⟨q,hq⟩,w,hw,?_,?_⟩
  · intro e j
    rcases hs e with ⟨hl,hr⟩ | ⟨hr,hl⟩
    · cases j with
      | inl j => exact ⟨P.left e,j,by rw [hl]; rfl⟩
      | inr j => exact ⟨P.right e,_,by rw [hr]; apply coords_z⟩
    · cases j with
      | inl j => exact ⟨P.right e,j,by rw [hr]; rfl⟩
      | inr j => exact ⟨P.left e,_,by rw [hl]; apply coords_z⟩
  · intro e i
    rcases hs e with ⟨_,hr⟩ | ⟨_,hl⟩
    · exact ⟨P.right e,_,by rw [hr]; apply coords_w⟩
    · exact ⟨P.left e,_,by rw [hl]; apply coords_w⟩
end
end TurEx.Poly
