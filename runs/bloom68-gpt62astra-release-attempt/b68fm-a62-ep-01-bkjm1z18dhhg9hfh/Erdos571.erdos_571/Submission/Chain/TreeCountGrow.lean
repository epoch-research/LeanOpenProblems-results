import Submission.Chain.TreeCountExplore

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Greedy, injective embeddings in a host core, counted with the correct type. -/
namespace SC.TreeCount
open Finset
open scoped Classical
noncomputable section

/-- A prefix of an exploration. We record the actual oriented edges checked so far,
not all pairs incident with a visited vertex. -/
private structure PrefixFit (P : Form) (H : Host) (o : Bool) (T S : Finset ℕ)
    (E : Finset (ℕ × ℕ)) (g : Lab) : Prop where
  sub : E ⊆ P.edges
  size : E.card + 1 = S.card
  inj : Set.InjOn g ↑S
  typed : ∀ x ∈ S, g x ∈ T ∧ H.side (g x) = xor (P.side x) o
  checked : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ H.Adj (g e.1) (g e.2)

private theorem forced_color : ∀ (a b c d o : Bool), a ≠ b → c ≠ d → c = xor a o →
    d = xor b o := by decide

private lemma host_sides {H : Host} {a b : ℕ} (h : H.Adj a b) : H.side a ≠ H.side b := by
  rcases h with h | h
  · obtain ⟨_, _, ha, hb⟩ := H.valid (a,b) h
    simp_all
  · obtain ⟨_, _, hb, ha⟩ := H.valid (b,a) h
    simp_all

private lemma form_sides {P : Form} (hv : P.Valid) {x y : ℕ} (h : P.Join x y) :
    P.side x ≠ P.side y := by
  rcases h with h | h
  · exact (hv.2 (x,y) h).2.2
  · exact (hv.2 (y,x) h).2.2.symm

private lemma add_vertex {P : Form} {H : Host} {o : Bool} {T S : Finset ℕ}
    {E : Finset (ℕ × ℕ)} {g : Lab} (p : PrefixFit P H o T S E g) (hv : P.Valid)
    {x y z : ℕ} (hx : x ∈ S) (hy : y ∉ S) (hj : P.Join x y)
    (hz : z ∈ T) (ha : H.Adj (g x) z) (hfresh : z ∉ S.image g) :
    ∃ E', PrefixFit P H o T (insert y S) E' (Function.update g y z) := by
  obtain ⟨e, he, hdir⟩ : ∃ e ∈ P.edges, e = (x,y) ∨ e = (y,x) :=
    hj.elim (fun h ↦ ⟨_, h, Or.inl rfl⟩) (fun h ↦ ⟨_, h, Or.inr rfl⟩)
  have hnew : e ∉ E := by
    intro he'
    have hh := p.checked e he'
    rcases hdir with rfl | rfl
    · exact hy hh.2.1
    · exact hy hh.1
  have hu (v) (hm : v ∈ S) : Function.update g y z v = g v :=
    Function.update_of_ne (show v ≠ y from fun heq ↦ hy (heq ▸ hm)) _ _
  refine ⟨insert e E, insert_subset he p.sub, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hnew, card_insert_of_notMem hy, p.size]
  · rw [coe_insert, Set.injOn_insert hy]
    constructor
    · intro v hvm w hwm heq
      exact p.inj hvm hwm (by simpa only [hu _ hvm, hu _ hwm] using heq)
    · rintro ⟨v, hm, heq⟩
      exact hfresh (mem_image.mpr ⟨v, hm, by simpa only [hu _ hm, Function.update_self] using heq⟩)
  · intro v hm
    rcases mem_insert.mp hm with rfl | hm
    · rw [Function.update_self]
      exact ⟨hz, forced_color _ _ _ _ _ (form_sides hv hj) (host_sides ha) (p.typed x hx).2⟩
    · simpa only [hu v hm] using p.typed v hm
  · intro a hm
    rcases mem_insert.mp hm with rfl | hm
    · rcases hdir with rfl | rfl
      · exact ⟨mem_insert_of_mem hx, mem_insert_self .., by simpa only [hu x hx, Function.update_self] using ha⟩
      · exact ⟨mem_insert_self .., mem_insert_of_mem hx, by simpa only [hu x hx, Function.update_self] using adj_swap ha⟩
    · obtain ⟨h₁, h₂, he'⟩ := p.checked a hm
      exact ⟨mem_insert_of_mem h₁, mem_insert_of_mem h₂, by simpa only [hu _ h₁, hu _ h₂] using he'⟩

/-- At the full set the `|V|-1` checked edges are *all* the stored edges.
Canonicalize the partial labelling off the form to get an actual member of `rows`. -/
private lemma finish_prefix {P : Form} {H : Host} {o : Bool} {T : Finset ℕ}
    {E : Finset (ℕ × ℕ)} {g : Lab} (ht : P.Tree) (hT : T ⊆ H.verts)
    (p : PrefixFit P H o T P.verts E g) : (pinned P H o P.verts g).Nonempty := by
  have hE : E = P.edges := eq_of_subset_of_card_le p.sub (by have := p.size; have := ht.2.2; omega)
  let a : P.verts → H.verts := fun x ↦ ⟨g x, hT (p.typed _ x.prop).1⟩
  let f : Lab := fun x ↦ if h : x ∈ P.verts then ((a ⟨x,h⟩ : H.verts) : ℕ) else 0
  have hf (x) (hx : x ∈ P.verts) : f x = g x := by simp [f, hx, a]
  refine ⟨f, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨a, mem_univ _, rfl⟩, ?_⟩, hf⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v hv w hw heq
    exact p.inj hv hw (by simpa only [hf v hv, hf w hw] using heq)
  · intro x hx
    rw [hf x hx]
    exact ⟨hT (p.typed x hx).1, (p.typed x hx).2⟩
  · intro e he
    obtain ⟨h₁, h₂, ha⟩ := p.checked e (hE ▸ he)
    simpa only [hf _ h₁, hf _ h₂] using ha

private lemma grow {P : Form} {H : Host} {o : Bool} {T S : Finset ℕ}
    {E : Finset (ℕ × ℕ)} {g : Lab} {q : ℕ} (ht : P.Tree) (hT : T ⊆ H.verts)
    (hd : ∀ v ∈ T, q + P.verts.card ≤ (H.nb v ∩ T).card) (hS : S ⊆ P.verts)
    (hn : S.Nonempty) (p : PrefixFit P H o T S E g) :
    q ^ (P.verts.card - S.card) ≤ (pinned P H o S g).card := by
  refine cut_induction (Q := fun A ↦ ∀ E' a, PrefixFit P H o T A E' a →
    q ^ (P.verts.card - A.card) ≤ (pinned P H o A a).card) ht.2.1 ?_ ?_ hS hn E g p
  · intro E' a hp
    rw [Nat.sub_self, pow_zero]
    exact card_pos.mpr (finish_prefix ht hT hp)
  · intro A hA x hx y hyv hy hj ih E' a hp
    let pool := (H.nb (a x) ∩ T) \ A.image a
    have hq : q ≤ pool.card := by
      refine le_trans ?_ (le_card_sdiff ..)
      have him : (A.image a).card ≤ P.verts.card := card_image_le.trans (card_le_card hA)
      have hmin := hd _ (hp.typed x hx).1
      omega
    rw [remaining_succ hA hyv hy, pow_succ, mul_comm]
    refine (Nat.mul_le_mul_right _ hq).trans (fiber_lower _ (fun f : Lab ↦ f y) pool ?_)
    intro z hz
    obtain ⟨hnb, hfresh⟩ := mem_sdiff.mp hz
    obtain ⟨hnbr, hzt⟩ := mem_inter.mp hnb
    obtain ⟨E'', hp'⟩ := add_vertex hp ht.1 hx hy hj hzt (mem_filter.mp hnbr).2 hfresh
    rw [pin_fiber hy]
    exact ih E'' _ hp'

/-- Choose a root image on the prescribed side, then make at least `q` fresh choices
per edge, all within `T` during exploration. `rows` counts total canonical labellings. -/
lemma core_tree_count {P : Form} {H : Host} (o : Bool) {T : Finset ℕ} {q : ℕ}
    (ht : P.Tree) (hT : T ⊆ H.verts) (hd : ∀ v ∈ T, q + P.verts.card ≤ (H.nb v ∩ T).card)
    {x : ℕ} (hx : x ∈ P.verts) :
    (T.filter fun v ↦ H.side v = xor (P.side x) o).card * q ^ P.edges.card ≤ (rows P H o).card := by
  apply fiber_lower _ (fun f : Lab ↦ f x)
  intro z hz
  have hp : PrefixFit P H o T {x} ∅ (fun _ ↦ z) := by
    refine ⟨empty_subset _, by simp, ?_, ?_, by simp⟩
    · simpa only [coe_singleton] using Set.injOn_singleton (f := fun _ : ℕ ↦ z) x
    · simpa using mem_filter.mp hz
  rw [← pin_singleton]
  simpa only [← ht.2.2, card_singleton, Nat.add_sub_cancel] using
    grow ht hT hd (singleton_subset_iff.mpr hx) (singleton_nonempty _) hp

end
end SC.TreeCount
