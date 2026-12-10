import Submission.Upper.BatchExposure

/-! # Greedy supply of original labelled tree copies

This count precedes all switches, caps and lightness tests. It is for
injective, not induced, copies. We grow a connected partial tree: an outside
neighbour has a unique parent in it, and avoiding all earlier names costs at
most the number of tree positions.
-/

namespace Erdos571.Batch

open Finset SimpleGraph

variable {R V : Type*} {F : SimpleGraph R} {G : SimpleGraph V}

private theorem outside_parent (acyc : F.IsAcyclic) {S : Finset R} (conn : (F.induce (↑S : Set R)).Connected)
    {a b : R} (ha : a ∈ S) (hb : b ∉ S) (e : F.Adj a b) {v : R} (hv : v ∈ S) (ev : F.Adj b v) : v = a := by
  obtain ⟨p,hp⟩ := conn.exists_isPath ⟨a,ha⟩ ⟨v,hv⟩
  let inc := SimpleGraph.Embedding.induce (G := F) (↑S : Set R)
  let q := p.map inc.toHom
  have hq : q.IsPath := hp.map inc.injective
  have fresh : b ∉ q.support := by
    intro h
    obtain ⟨i,-,he⟩ := List.mem_map.mp ((Walk.support_map _ _).symm ▸ h)
    exact hb (he ▸ i.property)
  have hw := (Walk.cons_isPath_iff e.symm q).mpr ⟨hq,fresh⟩
  exact (acyc.eq_snd_of_adj_start hw ev (Walk.end_mem_support _)).trans (Walk.snd_cons ..)

open Classical in
/-- Adjoin one private leaf of the current exposure. The restriction of the
new copy recovers the old entire copy, so the lower count multiplies. -/
private theorem grow_count [Fintype R] [Fintype V] [DecidableRel G.Adj] (q : ℕ)
    (deg : ∀ v, q + Fintype.card R ≤ G.degree v) (S : Finset R) {a b : R} (ha : a ∈ S) (hb : b ∉ S)
    (unique : ∀ v ∈ S, F.Adj b v → v = a) :
    Nat.card (Copy (F.induce (↑S : Set R)) G) * q ≤ Nat.card (Copy (F.induce (↑(insert b S) : Set R)) G) := by
  classical
  let H := F.induce (↑S : Set R)
  let T : Finset R := insert b S
  let H' := F.induce (↑T : Set R)
  let choices (f : Copy H G) := G.neighborFinset (f ⟨a,ha⟩) \ univ.image f
  have enough (f : Copy H G) : q ≤ (choices f).card := by
    have h₁ := card_le_card_sdiff_add_card (s := G.neighborFinset (f ⟨a,ha⟩)) (t := univ.image f)
    have h₂ : (univ.image f).card ≤ S.card := card_image_le.trans (by simp)
    have h₃ := card_le_univ S
    have h₄ := deg (f ⟨a,ha⟩)
    simp only [card_neighborFinset_eq_degree] at h₁
    change q ≤ (G.neighborFinset (f ⟨a,ha⟩) \ univ.image f).card
    omega
  choose slots hslots using fun f ↦ Function.Embedding.exists_of_card_le_finset (α := Fin q) (s := choices f)
    (by simpa using enough f)
  let old (x : S) : T := ⟨x,mem_insert_of_mem x.property⟩
  let newV : T := ⟨b,mem_insert_self ..⟩
  have grow (f : Copy H G) (j : Fin q) : ∃ g : Copy H' G,
      (∀ x : S, g (old x) = f x) ∧ g newV = slots f j := by
    obtain ⟨edge,unused⟩ := mem_sdiff.mp (hslots f ⟨j,rfl⟩)
    have fresh (x : S) : slots f j ≠ f x := fun he ↦ unused (he ▸ mem_image_of_mem f (mem_univ x))
    let back (x : T) (h : x.val ≠ b) : S := ⟨x,(mem_insert.mp x.property).resolve_left h⟩
    let g (x : T) := if h : x.val = b then slots f j else f (back x h)
    have hit {x y : T} (hx : x.val = b) (hy : y.val ≠ b) (hadj : H'.Adj x y) : G.Adj (g x) (g y) := by
      have h := unique y (back y hy).property (hx ▸ (show F.Adj x.val y.val from hadj))
      have he : back y hy = ⟨a,ha⟩ := Subtype.ext h
      simpa [g,hx,hy,he] using ((G.mem_neighborFinset _ _).mp edge).symm
    refine ⟨⟨⟨g,?_⟩,?_⟩,?_,?_⟩
    · intro x y hadj
      by_cases hx : x.val = b <;> by_cases hy : y.val = b
      · exact (hadj.ne (Subtype.ext (hx.trans hy.symm))).elim
      · exact hit hx hy hadj
      · exact (hit hy hx hadj.symm).symm
      · simpa only [g,dif_neg hx,dif_neg hy,Copy.toHom_apply] using f.toHom.map_adj (v := back x hx) (w := back y hy) hadj
    · intro x y he
      change g x = g y at he
      by_cases hx : x.val = b <;> by_cases hy : y.val = b
      · exact Subtype.ext (hx.trans hy.symm)
      · exact (fresh (back y hy) (by simpa [g,hx,hy] using he)).elim
      · exact (fresh (back x hx) (by simpa [g,hx,hy] using he.symm)).elim
      · exact Subtype.ext (congrArg (fun u : S ↦ u.val) (f.injective (a₁ := back x hx) (a₂ := back y hy) (by simpa only [g,dif_neg hx,dif_neg hy,Copy.toHom_apply] using he)))
    · intro x
      have hx : x.val ≠ b := fun he ↦ hb (he ▸ x.property)
      change g (old x) = _
      simp [g,old,hx,back]
    · change g newV = _; simp [g,newV]
  choose g hg hj using grow
  let inc : (Copy H G × Fin q) ↪ Copy H' G := ⟨Function.uncurry g, by
    rintro ⟨f,i⟩ ⟨p,j⟩ he
    change g f i = g p j at he
    obtain rfl : f = p := Copy.ext fun x ↦ (hg f i x).symm.trans (he ▸ hg p j x)
    obtain rfl : i = j := (slots f).injective ((hj f i).symm.trans (he ▸ hj f j))
    rfl⟩
  simpa only [Nat.card_prod,Nat.card_fin,H,H',T] using Nat.card_le_card_of_injective inc inc.injective

/-- A finite greedy tree count: if every vertex has degree at least `q+|R|`,
there are at least `|V|·q^(|R|−1)` distinct labelled injective embeddings. -/
theorem tree_supply [Fintype R] [Fintype V] [DecidableRel G.Adj] (tree : F.IsTree) (q : ℕ)
    (deg : ∀ v, q + Fintype.card R ≤ G.degree v) :
    Fintype.card V * q^(Fintype.card R - 1) ≤ Nat.card (Copy F G) := by
  classical
  have finish (S : Finset R) (conn : (F.induce (↑S : Set R)).Connected) :
      Nat.card (Copy (F.induce (↑S : Set R)) G) * q^(Fintype.card R - S.card) ≤ Nat.card (Copy F G) := by
    generalize hn : Fintype.card R - S.card = n
    induction n using Nat.strong_induction_on generalizing S with
    | h n ih =>
      by_cases full : S = univ
      · subst S
        have eq : n = 0 := by simpa using hn.symm
        simp only [eq,pow_zero,mul_one]
        let lift : Copy F (F.induce (↑(univ : Finset R) : Set R)) :=
          ⟨⟨fun r ↦ ⟨r,mem_univ _⟩, fun e ↦ e⟩, fun _ _ h ↦ congrArg Subtype.val h⟩
        let keep (g : Copy (F.induce (↑(univ : Finset R) : Set R)) G) : Copy F G := g.comp lift
        have hi : Function.Injective keep := fun f g he ↦ Copy.ext fun x ↦ DFunLike.congr_fun he x.val
        exact Nat.card_le_card_of_injective keep hi
      obtain ⟨y,hy⟩ : ∃ y, y ∉ S := by simpa only [eq_univ_iff_forall,not_forall] using full
      obtain ⟨x⟩ := conn.nonempty
      obtain ⟨p⟩ := tree.connected x.val y
      obtain ⟨d,-,ha,hb⟩ := p.exists_boundary_dart S x.property hy
      let S' := insert d.snd S
      have eq : (S' : Set R) = (S : Set R) ∪ {d.snd} := by ext; simp [S']
      have cn : (F.induce (↑S' : Set R)).Connected := by
        rw [eq]; exact connected_induce_union conn.preconnected Preconnected.of_subsingleton ha (Set.mem_singleton _) d.adj
      have hc : S'.card = S.card + 1 := card_insert_of_notMem hb
      have hle := card_le_univ S'
      let m := Fintype.card R - S'.card
      have hm : n = m+1 := by dsimp [m]; omega
      have grow := grow_count q deg S ha hb (fun _ hv ev ↦ outside_parent tree.isAcyclic conn ha hb d.adj hv ev)
      rw [hm,pow_succ',← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ grow).trans (ih m (by omega) S' cn rfl)
  obtain ⟨r⟩ := tree.connected.nonempty
  let S : Finset R := {r}
  have sub : Subsingleton S := ⟨fun x y ↦ Subtype.ext ((mem_singleton.mp x.property).trans (mem_singleton.mp y.property).symm)⟩
  let _ := sub
  let _ : Nonempty S := ⟨⟨r,mem_singleton_self _⟩⟩
  have first : Fintype.card V ≤ Nat.card (Copy (F.induce (↑S : Set R)) G) := by
    let f (v : V) : Copy (F.induce (↑S : Set R)) G :=
      ⟨⟨fun _ ↦ v, fun {x y} e ↦ (e.ne (Subsingleton.elim x y)).elim⟩,fun x y _ ↦ Subsingleton.elim x y⟩
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_le_card_of_injective f
    exact fun x y eq ↦ DFunLike.congr_fun eq ⟨r,mem_singleton_self _⟩
  exact (Nat.mul_le_mul_right _ first).trans (by simpa [S] using finish S ⟨Preconnected.of_subsingleton⟩)

end Erdos571.Batch
