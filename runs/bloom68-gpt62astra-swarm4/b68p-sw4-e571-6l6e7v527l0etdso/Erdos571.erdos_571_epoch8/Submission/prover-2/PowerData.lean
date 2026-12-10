import Submission.PowerBound

/-! Scalar coordinates attached to an uncountable rooted power. -/

open SimpleGraph Function Set

namespace Erdos571.Lower
noncomputable section

variable {A C R U J K : Type}

private lemma orient_edge {H : SimpleGraph (R ⊕ U)} {f : (Pts A C → K) → A → K}
    (g : (power H J).Copy (graphOf f)) (s : J × H.edgeSet) :
    ∃ x y, s(x,y) = s.2.1 ∧ oriented f (g (tag s.1 x)) (g (tag s.1 y)) := by
  obtain ⟨⟨x,y⟩, hxy⟩ := Sym2.mk_surjective s.2.1
  have e : s(x,y) = s.2.1 := hxy
  have h : H.Adj x y := H.mem_edgeSet.mp (e ▸ s.2.2)
  rcases g.toHom.map_adj (tag_adj h s.1) with h1|h2
  · exact ⟨_,_, e,h1⟩
  · exact ⟨_,_, (Sym2.eq_swap).trans e, h2⟩

private def untag : PowerV R U J → R ⊕ U := Sum.map id Prod.snd
@[simp] private lemma untag_tag (j : J) (v : R ⊕ U) : untag (tag j v) = v := by cases v <;> rfl

private lemma idx_eq {H : SimpleGraph (R ⊕ U)}
    (hh : ∀ r r', ¬H.Adj (.inl r) (.inl r')) {v w : R ⊕ U} (e : H.Adj v w)
    {j k : J} (hv : tag j v = tag k v) (hw : tag j w = tag k w) : j = k := by
  rcases v with v|v <;> rcases w with w|w
  · exact (hh v w e).elim
  · exact congrArg Prod.fst (Sum.inr.inj hw)
  all_goals exact congrArg Prod.fst (Sum.inr.inj hv)

lemma extract_power_data [Nonempty U] [Uncountable J] {H : SimpleGraph (R ⊕ U)}
    (hh : ∀ r r', ¬H.Adj (.inl r) (.inl r')) {f : (Pts A C → K) → A → K}
    (g : (power H J).Copy (graphOf f)) :
    ∃ (J' : Type) (_ : Uncountable J') (root : R × Cds A C → K) (unroot : J' → U × Cds A C → K)
        (pt : J' × H.edgeSet → Pts A C → K), Injective unroot ∧ Injective pt ∧
      (∀ j e d, pt (j,e) d ∈ range root ∪ range (unroot j)) ∧
      (∀ j e i, f (pt (j,e)) i ∈ range root ∪ range (unroot j)) := by
  classical
  let u : U := Classical.arbitrary U
  let color (j : J) := (g (.inr (j,u))).1
  obtain ⟨b, hb⟩ := Cardinal.exists_uncountable_fiber color
    (Cardinal.mk_lt_aleph0 (α:=Bool) |>.trans (Cardinal.aleph0_lt_mk_iff.mpr ‹Uncountable J›))
  let J' := color ⁻¹' {b}
  let root (r : R × Cds A C) := (g (.inl r.1)).2 r.2
  let val (j : J') (r : U × Cds A C) := (g (.inr (j.1,r.1))).2 r.2
  have hval : Injective val := by
    intro j k h
    have hside : color j = color k := j.2.trans k.2.symm
    have heq : g (.inr (j.1,u)) = g (.inr (k.1,u)) :=
      Prod.ext hside (funext fun d => congrFun h (u,d))
    exact Subtype.ext (congrArg Prod.fst (Sum.inr.inj (g.injective heq)))
  let hmem (j : J') (v : R ⊕ U) (d) : (g (tag j.1 v)).2 d ∈ range root ∪ range (val j) := by
    cases v with
    | inl r => exact .inl ⟨(r,d),rfl⟩
    | inr r => exact .inr ⟨(r,d),rfl⟩
  choose l r hlr hor using orient_edge g
  let ind (s : J' × H.edgeSet) : J × H.edgeSet := (s.1.1,s.2)
  let x (s : J' × H.edgeSet) := g (tag s.1.1 (l (ind s)))
  let y (s : J' × H.edgeSet) := g (tag s.1.1 (r (ind s)))
  let pt (s : J' × H.edgeSet) := site (x s) (y s)
  refine ⟨J', hb, root, val, pt, hval, ?_, ?_, ?_⟩
  · intro s t hst
    have hx : x s = x t := (reconstruct (hor (ind s))).1.symm.trans
      ((congrArg leftPt hst).trans (reconstruct (hor (ind t))).1)
    have hy : y s = y t := (reconstruct (hor (ind s))).2.symm.trans
      ((congrArg (rightPt f) hst).trans (reconstruct (hor (ind t))).2)
    have hxl : tag s.1.1 (l (ind s)) = tag t.1.1 (l (ind t)) := g.injective hx
    have hyr : tag s.1.1 (r (ind s)) = tag t.1.1 (r (ind t)) := g.injective hy
    have hl : l (ind s) = l (ind t) := by simpa only [untag_tag] using congrArg untag hxl
    have hr : r (ind s) = r (ind t) := by simpa only [untag_tag] using congrArg untag hyr
    rw [← hl] at hxl
    rw [← hr] at hyr
    have hadj : H.Adj (l (ind s)) (r (ind s)) := H.mem_edgeSet.mp ((hlr (ind s)) ▸ s.2.2)
    apply Prod.ext (Subtype.ext (idx_eq hh hadj hxl hyr)) (Subtype.ext _)
    exact (hlr (ind s)).symm.trans ((congrArg₂ Sym2.mk hl hr).trans (hlr (ind t)))
  · rintro j e (d|d)
    · exact hmem j _ d
    · exact hmem j _ (.inr d)
  · intro j e i
    exact (hor (ind (j,e))).2.2 i ▸ hmem j _ (.inl i)

end
end Erdos571.Lower
