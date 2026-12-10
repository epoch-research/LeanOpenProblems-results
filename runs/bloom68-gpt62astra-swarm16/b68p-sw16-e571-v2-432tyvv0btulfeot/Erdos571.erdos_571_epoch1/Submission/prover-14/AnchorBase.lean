import Submission.Erdos571RootPower

/-! # Initial rooted pattern for anchored subdivisions

The base is the two-edge path with one endpoint as its sole root. Its powers are
spiders of length two and hence have linear extremal number. Both color classes
contain a free vertex, so a subsequent two-apex enlargement has no isolated apex.
-/

open Finset SimpleGraph Filter
open scoped Asymptotics

namespace Erdos571.AnchorBase

abbrev V₀ := Unit ⊕ Bool

def color : V₀ → Bool := Sum.elim (fun _ ↦ false) (!·)

def base : SimpleGraph V₀ := (⊤ : SimpleGraph Bool).comap color

instance : DecidableRel base.Adj := fun u v ↦ inferInstanceAs (Decidable (color u ≠ color v))

lemma proper_color {u v : V₀} (h : base.Adj u v) : color u ≠ color v := h
lemma root_independent (u v : Unit) : ¬base.Adj (.inl u) (.inl v) := by simp [base,color]
lemma root_neighbor (u : Unit) : base.Adj (.inl u) (.inr false) := by decide +revert
lemma free_edge : base.Adj (.inr false) (.inr true) := by decide
lemma bipartite : base.IsBipartite := by
  simpa [IsBipartite] using (Coloring.mk (G := base) color proper_color).colorable

/-- There are as many edges as nonroots at the base, namely two. -/
lemma edges : Nat.card base.edgeSet = 2 := by
  rw [Nat.card_eq_fintype_card, base.card_edgeSet]
  have he : base.edgeFinset = {s(Sum.inl (), Sum.inr false), s(Sum.inr false, Sum.inr true)} := by
    ext v
    induction v using Sym2.ind with
    | _ u v => rcases u with _ | (_|_) <;> rcases v with _ | (_|_) <;> decide +revert
  rw [he, card_pair]; decide

abbrev P (t : ℕ) := RootPower.graph base t

lemma base_reachable (v : V₀) : base.Reachable (.inl ()) v := by
  rcases v with u|(_|_)
  · exact .refl _
  · exact (root_neighbor ()).reachable
  · exact (root_neighbor ()).reachable.trans free_edge.reachable

theorem connected (t : ℕ) : (P t).Connected := by
  apply (connected_iff_exists_forall_reachable _).2
  refine ⟨.inl (),?_⟩
  rintro (u | ⟨i,b⟩)
  · exact .refl _
  · exact (base_reachable (.inr b)).map (RootPower.inclCopy base i).toHom

/-- A host of minimum degree at least `2*t+1` contains the length-two `t`-spider. -/
theorem embed_of_degrees {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (hd : ∀ v, 2*t+1 ≤ G.degree v) : P t ⊑ G := by
  classical
  let w := Classical.arbitrary V
  have ht : t ≤ #(G.neighborFinset w) := by rw [card_neighborFinset_eq_degree]; have := hd w; omega
  obtain ⟨A,hA,hAt⟩ := exists_subset_card_eq ht
  let a (i : Fin t) : V := ((A.equivFinOfCardEq hAt).symm i).val
  have ha : Function.Injective a := Subtype.val_injective.comp (A.equivFinOfCardEq hAt).symm.injective
  have hma (i : Fin t) : a i ∈ A := ((A.equivFinOfCardEq hAt).symm i).prop
  have hwa (i : Fin t) : G.Adj w (a i) := (G.mem_neighborFinset ..).1 (hA (hma i))
  let N (i : Fin t) := G.neighborFinset (a i) \ insert w A
  have hN (i : Fin t) : t ≤ #(N i) := by
    have h1 := Finset.card_insert_le w A
    have hh := Finset.card_le_card_sdiff_add_card (s := G.neighborFinset (a i)) (t := insert w A)
    rw [card_neighborFinset_eq_degree] at hh
    change t ≤ #(G.neighborFinset (a i) \ insert w A)
    have := hd (a i); omega
  obtain ⟨b,hb,hmb⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).1 (by
    intro S
    obtain rfl|⟨u,hu⟩ := S.eq_empty_or_nonempty
    · simp
    · exact le_trans (by simpa using (card_le_univ S) : #S ≤ t)
        ((hN u).trans <| card_le_card fun _ h ↦ mem_biUnion.mpr ⟨u,hu,h⟩))
  have hwB (i : Fin t) : b i ≠ w := fun e ↦ (mem_sdiff.mp (hmb i)).2 (by simp [e])
  have hnAB (i j : Fin t) : b i ≠ a j := fun e ↦ (mem_sdiff.mp (hmb i)).2
    (mem_insert_of_mem <| e ▸ hma j)
  have hAB (i : Fin t) : G.Adj (a i) (b i) := (G.mem_neighborFinset ..).1 (mem_sdiff.mp (hmb i)).1
  let f : Unit ⊕ Fin t × Bool → V := Sum.elim (fun _ ↦ w) (fun (i,v) ↦ bif v then b i else a i)
  have hf : Function.Injective f := by
    rintro (x|⟨i, _|_⟩) (y|⟨j, _|_⟩) hh <;> simp only [f,Sum.elim_inl,Sum.elim_inr,cond_true,cond_false] at hh ⊢
    · exact ((hwa j).ne hh).elim
    · exact (hwB j hh.symm).elim
    · exact ((hwa i).ne' hh).elim
    · simp [ha hh]
    · exact (hnAB j i hh.symm).elim
    · exact (hwB i hh).elim
    · exact (hnAB i j hh).elim
    · simp [hb hh]
  refine ⟨⟨⟨f,?_⟩,hf⟩⟩
  intro u v huv
  obtain ⟨i,x,y,hxy,rfl,rfl⟩ := RootPower.graph_adj.mp huv
  change color x ≠ color y at hxy
  rcases x with _ | (_|_) <;> rcases y with _ | (_|_) <;>
    simp_all [color,RootPower.vertexMap_inl,RootPower.vertexMap_inr,f]
  · exact (hwa i).symm
  · exact (hAB i).symm

/-- Remove a low-degree vertex repeatedly; this gives a linear upper bound even when
`t=0` or the number of vertices is small. -/
theorem extremalNumber_bound (t n : ℕ) : extremalNumber n (P t) ≤ (2*t+1)*n := by
  classical
  induction n with
  | zero =>
    rw [← Fintype.card_fin 0, extremalNumber_le_iff]
    intro G _ _
    simp [show G = ⊥ from Subsingleton.elim _ _]
  | succ n ih =>
    rw [← Fintype.card_fin (n+1), extremalNumber_le_iff]
    intro G _ hf
    obtain ⟨v,hv⟩ : ∃ v, G.degree v < 2*t+1 := by
      by_contra! h
      exact hf (embed_of_degrees G t h)
    have hDel := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hf v
    rw [G.card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, Nat.add_sub_cancel] at hDel
    rw [Fintype.card_fin, Nat.mul_succ]
    omega

theorem upper (t : ℕ) :
    (fun n : ℕ ↦ (extremalNumber n (P t):ℝ)) =O[atTop] (fun n : ℕ ↦ (n:ℝ)) := by
  apply Asymptotics.isBigO_iff.2
  refine ⟨2*(t:ℝ)+1, .of_forall fun n ↦ ?_⟩
  simp only [Real.norm_eq_abs,Nat.abs_cast]
  exact_mod_cast extremalNumber_bound t n

end Erdos571.AnchorBase
