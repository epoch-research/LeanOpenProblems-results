import Submission.PowerModel

/-! A copy of a sufficiently large power in the function graph would display a tuple
forbidden by `NoGrid`. The copy need not respect any prescribed bipartition. -/

namespace Erdos571.Power

open Finset CleanPowerCertificates

private abbrev Host (a d : ℕ) (L : Type) := Vec a d L ⊕ Tail d L × Head a L

/-- Both sides use the same coordinate positions. On the right, the head occupies
`inl` positions and the tail occupies `inr` positions. -/
private def raw {a d : ℕ} {L : Type} : Host a d L → Vec a d L
  | .inl x => x
  | .inr (w, b) => Sum.elim b w

private lemma host_ext {a d : ℕ} {L : Type} {p q : Host a d L}
    (hs : p.isLeft = q.isLeft) (hv : raw p = raw q) : p = q := by
  rcases p with x | ⟨w, b⟩ <;> rcases q with y | ⟨w', b'⟩
  · exact congrArg Sum.inl hv
  · cases hs
  · cases hs
  · exact congrArg Sum.inr (Prod.ext (funext fun i => congrFun hv (.inr i))
      (funext fun i => congrFun hv (.inl i)))

/-- Forgetting the side loses at most a factor of two in the count of observations. -/
private lemma many_observations {a d D t : ℕ} {L : Type} [DecidableEq L]
    (p : Fin t → Host a d L) (hp : Function.Injective p) (ht : 2 * D^(a+d) < t) :
    ∃ j : Pos a d, D < (univ.image (fun s => raw (p s) j)).card := by
  classical
  let V := univ.image (fun s => raw (p s))
  let tag (s : Fin t) : Bool × V :=
    ((p s).isLeft, ⟨raw (p s), mem_image_of_mem _ (mem_univ s)⟩)
  have htag : Function.Injective tag := by
    intro i i' h
    exact hp (host_ext (congrArg Prod.fst h) (congrArg (fun b : Bool × V => b.2.val) h))
  have hc : t ≤ 2 * V.card := by
    simpa using Fintype.card_le_of_injective tag htag
  let v (x : V) (i : Fin (a+d)) := x.val (finSumFinEquiv.symm i)
  have hv : Function.Injective v := by
    intro x y h
    apply Subtype.ext
    funext j
    simpa only [v, Equiv.symm_apply_apply] using congrFun h (finSumFinEquiv j)
  obtain ⟨j, hj⟩ := many_values (D := D) v hv (by rw [Fintype.card_coe]; omega)
  refine ⟨finSumFinEquiv.symm j, hj.trans_le (card_le_card ?_)⟩
  intro y hy
  obtain ⟨x, _, rfl⟩ := mem_image.mp hy
  obtain ⟨s, _, hs⟩ := mem_image.mp x.property
  exact mem_image.mpr ⟨s, mem_univ _, congrFun hs _⟩

private lemma forget_strand {r a t : ℕ} (n : Fin t) (x : Fin r ⊕ Fin a) :
    Sum.map id Prod.snd (strand n x) = x := by cases x <;> rfl

/-- Forgetting strand indices recovers the template edge. A nonroot endpoint
then identifies the strand, even though the edge is unordered. -/
private lemma powerEdge_injective {r a d t : ℕ} (l h : Fin (a+d) → Fin r ⊕ Fin a)
    (hinj : Function.Injective (fun e => s(l e, h e)))
    (hind : ∀ e, (∃ u, l e = Sum.inr u) ∨ (∃ u, h e = Sum.inr u)) :
    Function.Injective (fun e : EIdx a d t => s(strand e.1 (l e.2), strand e.1 (h e.2))) := by
  rintro ⟨n, e⟩ ⟨n', e'⟩ heq
  change s(strand n (l e), strand n (h e)) = s(strand n' (l e'), strand n' (h e')) at heq
  have he : e = e' := by
    apply hinj
    simpa only [Sym2.map_mk, forget_strand] using
      congrArg (Sym2.map (Sum.map id Prod.snd : Vert r a t → Fin r ⊕ Fin a)) heq
  have index_eq {u : Fin a} {x : Fin r ⊕ Fin a}
      (hh : strand n (.inr u) = strand n' x) : n = n' := by
    cases x with
    | inl _ => cases hh
    | inr _ => exact congrArg Prod.fst (Sum.inr.inj hh)
  apply Prod.ext _ he
  rcases hind e with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rw [hu] at heq <;>
    rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    first | exact index_eq hx | exact index_eq hy

private lemma strand_adj {r a d t : ℕ} (l h : Fin (a+d) → Fin r ⊕ Fin a)
    (hne : ∀ e, l e ≠ h e) (n : Fin t) (e : Fin (a+d)) :
    (corePower l h t).Adj (strand n (l e)) (strand n (h e)) := by
  rw [corePower, SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨(n, e), rfl⟩, fun hh => hne e (by
    simpa only [forget_strand] using congrArg (Sum.map id Prod.snd) hh)⟩

/-- Orient each *actual* edge in the host. Its left vector and right tail determine
its unordered edge (including the right head), hence are distinct across edges. -/
private lemma orient_edges {V E L : Type} {a d : ℕ} (f : Rule a d L)
    (g : V → Host a d L) (x y : E → V)
    (hinj : Function.Injective (fun e => s(g (x e), g (y e))))
    (hadj : ∀ e, (functionGraph f).Adj (g (x e)) (g (y e))) :
    ∃ left right : E → V,
      Function.Injective (fun e => (raw (g (left e)), fun i => raw (g (right e)) (.inr i))) ∧
      ∀ e i, raw (g (right e)) (.inl i) =
        f (raw (g (left e))) (fun w => raw (g (right e)) (.inr w)) i := by
  have hpair (e : E) : ∃ w, funEdge f w = s(g (x e), g (y e)) :=
    ((SimpleGraph.fromEdgeSet_adj _).mp (hadj e)).1
  choose w hw using hpair
  have hw_inj : Function.Injective w := by
    intro e e' he
    apply hinj
    exact (hw e).symm.trans ((congrArg (funEdge f) he).trans (hw e'))
  have horient (e : E) : ∃ p q : V, g p = .inl (w e).1 ∧
      g q = .inr ((w e).2, f (w e).1 (w e).2) := by
    rcases Sym2.eq_iff.mp (hw e).symm with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨x e, y e, hx, hy⟩
    · exact ⟨y e, x e, hy, hx⟩
  choose left right hleft hright using horient
  refine ⟨left, right, ?_, ?_⟩
  · simpa only [hleft, hright, raw, Sum.elim_inr] using hw_inj
  · intro e i
    rw [hleft, hright]
    rfl

/-- A grid-excluding rule gives a function graph free of the large labelled power. -/
theorem noGrid_free {r a d k D t : ℕ} {L : Type} [Field L] [Fintype L]
    (l h : Fin (a+d) → Fin r ⊕ Fin a) (hne : ∀ e, l e ≠ h e)
    (hinj : Function.Injective (fun e => s(l e, h e)))
    (hind : ∀ e, (∃ u, l e = Sum.inr u) ∨ (∃ u, h e = Sum.inr u))
    (u : Fin a) (f : Rule a d L) (hg : NoGrid r k D f) (ht : 2 * D^(a+d) < t) :
    (corePower l h t).Free (CleanPowerCertificates.functionGraph f) := by
  classical
  rintro ⟨c⟩
  let p (s : Fin t) : Host a d L := c (.inr (s, u))
  have hp : Function.Injective p := fun _ _ hh => congrArg Prod.fst (Sum.inr.inj (c.injective hh))
  obtain ⟨j, hj⟩ := many_observations p hp ht
  obtain ⟨z, hzS, hz, hbad⟩ := hg _ hj
  have hreal (i : Fin k) : ∃ n : Fin t, raw (p n) j = z i := by
    simpa only [mem_image, mem_univ, true_and] using hzS i
  choose pick hpick using hreal
  have hpick_inj : Function.Injective pick := by
    intro i i' hh
    apply hz
    rw [← hpick i, ← hpick i', hh]
  -- Keep all roots but only the selected strands, with their original host images.
  let emb : Vert r a k → Vert r a t := Sum.map id (Prod.map pick id)
  have hemb : Function.Injective emb :=
    Function.injective_id.sumMap (hpick_inj.prodMap Function.injective_id)
  have emb_strand (n : Fin k) (v : Fin r ⊕ Fin a) : emb (strand n v) = strand (pick n) v := by
    cases v <;> rfl
  let g (v : Vert r a k) : Host a d L := c (emb v)
  let x (e : EIdx a d k) := strand e.1 (l e.2)
  let y (e : EIdx a d k) := strand e.1 (h e.2)
  have hedges : Function.Injective (fun e => s(g (x e), g (y e))) :=
    (Sym2.map.injective (c.injective.comp hemb)).comp (powerEdge_injective l h hinj hind)
  have hadj (e : EIdx a d k) : (functionGraph f).Adj (g (x e)) (g (y e)) := by
    apply c.toHom.map_adj
    simpa only [x, y, emb_strand] using strand_adj l h hne (pick e.1) e.2
  obtain ⟨left, right, hinput, hrule⟩ := orient_edges f g x y hedges hadj
  exact hbad (fun v => raw (g v)) left right (fun i => .inr (i, u)) j hinput hrule hpick

end Erdos571.Power
