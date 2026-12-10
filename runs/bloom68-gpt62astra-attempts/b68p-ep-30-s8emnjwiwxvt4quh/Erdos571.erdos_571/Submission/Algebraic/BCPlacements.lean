import Submission.Algebraic.BCPatterns
import Submission.Algebraic.BCRoots
import Submission.Algebraic.BCGraphs

/-! # Realization of marked grids by tuples of anchored copies -/
namespace BC
open SimpleGraph Finset Fintype
noncomputable section
open Classical

abbrev Host (b : ℕ) (K : Type) := Point b K ⊕ Point b K

def coord {b : ℕ} {K : Type} : Host b K → Point b K := Sum.elim id id

def levelGraph {b s a : ℕ} {K : Type} [Field K] (c : Fin a × Mons b s → K) (w : Fin a → K) : SimpleGraph (Host b K) :=
  relationGraph (fun x y ↦ edgeValue c x y = w)

/-- Any tuple of injective placements gives a finite configuration. Edges
are deduplicated as `Sym2` values *before* using interpolation. -/
theorem placements_config {a b r s : ℕ} {K : Type} [Field K]
    (T : SimpleGraph (Vertex r a)) (heT : T.edgeFinset.card = b) (hbal : Balanced T b)
    (c : Fin a × Mons b s → K) (w : Fin a → K)
    (f : Fin s → Vertex r a ↪ Host b K) (root : Fin r → Host b K) (same : ∀ i k, f i (.inl k) = root k)
    (hadj : ∀ i x y, T.Adj x y → (levelGraph c w).Adj (f i x) (f i y))
    (x₀ : Vertex r a) (k₀ : Fin b) :
    ∃ W : Config b s K, W.Good r c (fun i ↦ coord (f i x₀) k₀) := by
  let V := univ.biUnion (fun i ↦ verticesOf (f i))
  let E := univ.biUnion (fun i ↦ edgesOf T (f i))
  have hv (i : Fin s) (x : Vertex r a) : f i x ∈ V :=
    mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (mem_univ x)⟩
  have hep (e : E) : ∃ x y : Point b K, e.val = s(Sum.inl x,Sum.inr y) ∧
      Sum.inl x ∈ V ∧ Sum.inr y ∈ V ∧ edgeValue c x y = w := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp e.property
    obtain ⟨d,hd,hed⟩ := mem_image.mp hi
    induction d using Sym2.inductionOn with | hf x y =>
    have h := hadj i x y (mem_edgeFinset.mp hd)
    rw [Sym2.map_mk] at hed
    cases h₁ : f i x with
    | inl x' =>
      cases h₂ : f i y with
      | inl y' => simp [h₁,h₂,levelGraph,relationGraph] at h
      | inr y' =>
        rw [h₁,h₂] at h hed
        exact ⟨x',y',hed.symm,h₁ ▸ hv i x,h₂ ▸ hv i y,h⟩
    | inr x' =>
      cases h₂ : f i y with
      | inr y' => simp [h₁,h₂,levelGraph,relationGraph] at h
      | inl y' =>
        rw [h₁,h₂] at h hed
        exact ⟨y',x',hed.symm.trans Sym2.eq_swap,h₂ ▸ hv i y,h₁ ▸ hv i x,h⟩
  choose X Y hexy hX hY hval using hep
  let W : Config b s K := {
    V := V, E := E, pos v := coord v.val,
    edge e := (⟨.inl (X e),hX e⟩,⟨.inr (Y e),hY e⟩),
    mark i := (⟨f i x₀,hv i x₀⟩,k₀) }
  refine ⟨W,?_,?_,?_,?_,fun _ ↦ rfl,w,fun e ↦ hval e⟩
  · change Fintype.card V ≤ _
    rw [Fintype.card_coe]
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ : Fin s, (r+a) := by
        apply sum_le_sum; intro i _
        simpa [verticesOf, Vertex] using (card_image_le (s := univ) (f := (f i : Vertex r a → Host b K)))
      _ = _ := by simp
  · change Fintype.card E ≤ _
    rw [Fintype.card_coe]
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ : Fin s, b := by
        apply sum_le_sum; intro i _
        exact card_image_le.trans heT.le
      _ = _ := by simp
  · change b*Fintype.card V ≤ b*r + a*Fintype.card E
    simpa using tuple_budget T hbal f root same
  · intro e e' he
    have hx : X e = X e' := funext fun k ↦ congrFun he (.inl k)
    have hy : Y e = Y e' := funext fun k ↦ congrFun he (.inr k)
    apply Subtype.ext
    rw [hexy e, hexy e', hx, hy]

/-- Uniform bounds on every scalar projection of any anchored family (allowing
overlaps, even identical placements). This applies to every root tuple and
**every edge level** for the same integer polynomial coefficients. -/
theorem rooted_mark_bound (r a b : ℕ) (T : SimpleGraph (Vertex r a))
    (he : T.edgeFinset.card = b) (hbal : Balanced T b) :
    let s := b*r+a+2
    ∃ c : Fin a × Mons b s → ℤ, ∃ D N : ℕ, ∀ p > N, [Fact p.Prime] →
    ∀ (w : Fin a → ZMod p) (root : Fin r → Host b (ZMod p)) (I : Type) [Fintype I]
      (f : I → Vertex r a ↪ Host b (ZMod p)), (∀ i k, f i (.inl k) = root k) →
      (∀ i x y, T.Adj x y → (levelGraph (fun j ↦ (c j : ZMod p)) w).Adj (f i x) (f i y)) →
      ∀ x k, (univ.image (fun i ↦ coord (f i x) k)).card ≤ D := by
  dsimp only
  obtain ⟨c,D,N,h⟩ := uniform_affine_grid a b r (b*r+a+2) (by omega)
  refine ⟨c,D,N,?_⟩
  intro p hp _ w root I _ f same hadj x k
  apply h p hp
  intro z hz
  choose i _ hh using fun j ↦ mem_image.mp (hz j)
  simpa only [Function.comp_apply, hh] using placements_config T he hbal (fun j ↦ (c j : ZMod p)) w (f ∘ i) root
    (fun j ↦ same (i j)) (fun j ↦ hadj (i j)) x k

end
end BC
