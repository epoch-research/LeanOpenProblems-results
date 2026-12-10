import Submission.RootPower

/-! # Conditional upper bound from forbidden ample subtrees

A dense host contains enough injective embeddings of an ordered tree. To turn this many
embeddings into a single rooted power, it suffices to control the number of ample
proper subtrees that can be exposed by fixing extra coordinates. This file proves a
finite non-asymptotic version of that implication. -/

open SimpleGraph Fintype Finset Function
open Erdos571.TreeCount Erdos571.RootPower

namespace Erdos571.Obstructions

universe u v

variable {J : Type u} {V : Type v} {T : SimpleGraph J} {G : SimpleGraph V}

/-- Rooted piece present on a subset of the vertex labels of `T`. -/
structure Piece (J : Type u) where
  verts : Finset J
  roots : Finset J

namespace Piece

variable (Q : Piece J)

/-- Restrict a copy to the induced subgraph on the selected labels. -/
def restrict (f : Copy T G) : Copy (T.induce (Q.verts : Set J)) G :=
  f.comp (Copy.induce T _)

@[simp] lemma restrict_apply (f : Copy T G) (j : Q.verts) : Q.restrict f j = f j := rfl

/-- This root tuple in the host admits `k` copies of the piece disjoint outside its roots. -/
def Ample (k : ℕ) (v : Copy (T.induce (Q.verts : Set J)) G) : Prop :=
  ∃ w : Fin k → Copy (T.induce (Q.verts : Set J)) G,
    (∀ i a, a.val ∈ Q.roots → w i a = v a) ∧
    (∀ i j, i ≠ j → ∀ a b, w i a = w j b → a = b ∧ a.val ∈ Q.roots)

/-- A parent order suffices to bound extensions of a single copy of the piece. Any nonempty
vertex set in a connected graph has such an order, assigning graph distance to the set. -/
structure ParentOrder (T : SimpleGraph J) where
  par : J → J
  rank : J → ℕ
  edge : ∀ x, x ∉ Q.verts → T.Adj (par x) x
  decr : ∀ x, x ∉ Q.verts → rank (par x) < rank x

lemma extension_bound [Fintype J] [Fintype V] [dG : DecidableRel G.Adj]
    (P : Q.ParentOrder T) {D : ℕ} (hD : ∀ x, G.degree x ≤ D)
    (f₀ : Copy (T.induce (Q.verts : Set J)) G) :
    open Classical in #{f : Copy T G | Q.restrict f = f₀} ≤ D^(card J - #Q.verts) := by
  classical
  let A := univ.filter fun f : Copy T G ↦ Q.restrict f = f₀
  let tag (v : V) : G.neighborSet v ↪ Fin D := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa only [card_neighborSet_eq_degree, Fintype.card_fin] using hD v))
  have unique {v w x y : V} (h : v=w) (hx : x ∈ G.neighborSet v) (hy : y ∈ G.neighborSet w)
      (eq : tag v ⟨x,hx⟩ = tag w ⟨y,hy⟩) : x=y := by
    subst_vars
    exact congrArg Subtype.val ((tag _).injective eq)
  let F (v : A) (x : ↑(Q.vertsᶜ)) : Fin D :=
    tag (v.val (P.par x)) ⟨v.val x.val,v.val.toHom.map_adj (P.edge x (mem_compl.mp x.prop))⟩
  have hi : Injective F := by
    intro v w he
    have hh (n : ℕ) : ∀ x : J, P.rank x = n → v.val x = w.val x := by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x hn
        by_cases hx : x ∈ Q.verts
        · have hev := (mem_filter.mp v.prop).2
          have hew := (mem_filter.mp w.prop).2
          exact congrArg (fun f : Copy (T.induce (Q.verts : Set J)) G ↦ f ⟨x,hx⟩) (hev.trans hew.symm)
        · have hparent := ih (P.rank (P.par x)) (hn ▸ P.decr x hx) (P.par x) rfl
          have ha := congrFun he (⟨x,mem_compl.mpr hx⟩ : ↑(Q.vertsᶜ))
          dsimp only [F] at ha
          exact unique hparent _ _ ha
    apply Subtype.ext
    exact Copy.ext fun x ↦ hh _ x rfl
  have hb := Fintype.card_le_of_injective F hi
  simpa only [A, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Finset.card_compl] using hb

lemma bound_lifts_of_ample [Fintype J] [Fintype V] [DecidableRel G.Adj] (P : Q.ParentOrder T)
    {k D : ℕ} (hD : ∀ x, G.degree x ≤ D) :
    open Classical in #{f : Copy T G | Q.Ample (T := T) k (Q.restrict f)} ≤
      D^(card J - #Q.verts) * #{g : Copy (T.induce (Q.verts : Set J)) G | Q.Ample (T := T) k g} := by
  classical
  apply Finset.card_le_mul_card_image_of_maps_to (f := Q.restrict)
  · intro f hf
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩
  · intro b _
    refine le_trans (Finset.card_le_card ?_) (Q.extension_bound P hD b)
    intro c hc
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩

end Piece

/-- If labels beyond `R` get pinned, some piece from the family sees precisely its own roots. -/
def ExposesPiece {J : Type*} [Fintype J] (R : Finset J) (fam : Finset (Piece J)) : Prop :=
  ∀ s : Finset J, R ⊂ s → s ≠ univ → ∃ Q ∈ fam, ∀ u ∈ Q.verts, u ∈ s ↔ u ∈ Q.roots

instance [Finite J] : Finite (Piece J) := Finite.of_injective (fun Q : Piece J ↦ (Q.verts,Q.roots))
  (by rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa using h)

/-- Enlarged-root alternatives imply the existence of an ample piece, whenever the family
has the stated (purely finite) mask coverage property. -/
theorem many_copies_alternative [Fintype J] (T : SimpleGraph J) (R : Finset J) (fam : Finset (Piece J))
    (hobs : ExposesPiece R fam) (k t : ℕ) (ht : 0<t) :
    ∃ N : ℕ, ∀ {V : Type v} (G : SimpleGraph V) (f : Fin N ↪ Copy T G),
      (∀ i j u, u ∈ R → f i u = f j u) →
      graph T R t ⊑ G ∨ ∃ i : Fin N, ∃ Q ∈ fam, Q.Ample (T := T) k (Q.restrict (f i)) := by
  classical
  let l := max k t + 3
  have hlk : k ≤ l := by dsimp [l]; omega
  have hlt : t ≤ l := by dsimp [l]; omega
  obtain ⟨N,hN⟩ := Sunflower.labelled (J := J) l (by dsimp [l]; omega)
  use N
  intro V G f hf
  obtain ⟨g,s,hs⟩ := hN fun i ↦ (f i).toEmbedding
  let i₀ : Fin l := ⟨0,by dsimp [l]; omega⟩
  let i₁ : Fin l := ⟨1,by dsimp [l]; omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have hRs : R ⊆ s := fun u hu ↦ ((hs hne _ _).mp (hf _ _ u hu)).2
  have hnu : s ≠ univ := by
    rintro rfl
    exact hne (g.injective (f.injective (Copy.ext fun j ↦ (hs hne _ _).mpr ⟨rfl,mem_univ _⟩)))
  by_cases h : R=s
  · left; subst s
    let q := Fin.castLEEmb hlt
    exact map_to_host ht (fun i ↦ (f (g (q i))).toEmbedding)
      (fun i _ _ ↦ (f (g (q i))).toHom.map_adj) (fun _ _ hij ↦ hs (q.injective.ne hij))
  · right
    obtain ⟨Q,hQ,hroot⟩ := hobs s (ssubset_of_subset_of_ne hRs h) hnu
    let q := Fin.castLEEmb hlk
    refine ⟨g i₀,Q,hQ,fun j ↦ Q.restrict (f (g (q j))), ?_, ?_⟩
    · intro i a ha
      by_cases hq : q i = i₀
      · exact congrArg (fun j ↦ Q.restrict (f (g j)) a) hq
      · exact (hs hq _ _).mpr ⟨rfl, (hroot a a.prop).mpr ha⟩
    · intro i j hij a b e
      obtain ⟨hab,ha⟩ := (hs (q.injective.ne hij) _ _).mp e
      exact ⟨Subtype.ext hab, (hroot _ a.prop).mp ha⟩

/-- Quantitative finite form of the negligibility reduction. For a host without the target
power, count all embeddings by the bounded clean fibers and the extensions of ample pieces. -/
theorem bound_copies [Fintype J] (T : SimpleGraph J) (R : Finset J) (fam : Finset (Piece J))
    (hobs : ExposesPiece R fam) (parents : ∀ Q ∈ fam, Q.ParentOrder T) (k t : ℕ) (ht : 0<t) :
    ∃ N : ℕ, ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
      (∀ v, G.degree v ≤ D) → (graph T R t).Free G →
      open Classical in Fintype.card (Copy T G) ≤ N * (Fintype.card V)^#R +
        ∑ Q ∈ fam, D^(Fintype.card J-#Q.verts) * #{g : Copy (T.induce (Q.verts : Set J)) G | Q.Ample (T := T) k g} := by
  classical
  obtain ⟨N,hN⟩ := many_copies_alternative T R fam hobs k t ht
  use N
  intro V _ G _ D hD hfree
  let bad (Q : Piece J) := univ.filter fun f : Copy T G ↦ Q.Ample (T := T) k (Q.restrict f)
  let B := fam.biUnion bad
  let C := Bᶜ
  let tag (f : Copy T G) : R → V := fun u ↦ f u.val
  have hc : #C ≤ N * (card V)^#R := by
    have hcc : #(univ : Finset (R → V)) = card V ^ #R := by simp
    rw [← hcc]
    apply card_le_mul_card_image_of_maps_to (f := tag) (fun _ _ ↦ mem_univ _)
    intro x _
    by_contra! hhigh
    let X := C.filter (fun f ↦ tag f = x)
    have hN' : card (Fin N) ≤ Fintype.card X := by simpa only [Fintype.card_fin,Fintype.card_coe] using hhigh.le
    obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le hN'
    let f : Fin N ↪ Copy T G := q.trans (Function.Embedding.subtype (· ∈ X))
    have ht (i : Fin N) : tag (f i) = x := (mem_filter.mp (q i).prop).2
    have hr : ∀ i j u, u∈R → f i u=f j u := fun i j u hu ↦ congrFun ((ht i).trans (ht j).symm) ⟨u,hu⟩
    obtain hf | ⟨i,Q,hQ,hamp⟩ := hN G f hr
    · exact hfree hf
    · have hfc : f i ∈ C := (mem_filter.mp (q i).prop).1
      exact (mem_compl.mp hfc) (mem_biUnion.mpr ⟨Q,hQ,mem_filter.mpr ⟨mem_univ _,hamp⟩⟩)
  have hb : #B ≤ ∑ Q ∈ fam, D^(card J-#Q.verts)*#{g : Copy (T.induce (Q.verts : Set J)) G | Q.Ample (T := T) k g} :=
    Finset.card_biUnion_le.trans (sum_le_sum fun q h ↦ q.bound_lifts_of_ample (parents q h) hD)
  have htotal : #C + #B = card (Copy T G) := Finset.card_compl_add_card B
  exact htotal ▸ Nat.add_le_add hc hb

end Erdos571.Obstructions
