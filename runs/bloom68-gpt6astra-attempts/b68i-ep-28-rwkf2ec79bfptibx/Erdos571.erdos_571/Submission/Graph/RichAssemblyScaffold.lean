import Submission.Graph.RichAssemblyExtraction
import Submission.Graph.RichAssemblyRealization

/-! Assemble the protected finite scaffold after all tree extractions, then
realize the alternating rich links with private interiors. -/
namespace Erdos571Proof
namespace RichAssembly

open Function Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V}
variable [DecidableEq V]

noncomputable def scaffoldMap {s t q i : ℕ} (v : V)
    (T : TreeEmbedding G (width s t) (i+1)) (A : TreeEmbedding G s 1)
    (R : TreeEmbedding G (Fintype.card (Connector s t q)) 1)
    (C : Chosen s t q ↪ V) : Scaffold s t q i → V
  | .origin => v
  | .second u => T u
  | .first u => A u
  | .reserve u => R u
  | .chosen u => C u

lemma scaffoldMap_injective {s t q i : ℕ} (v : V)
    (T : TreeEmbedding G (width s t) (i+1)) (A : TreeEmbedding G s 1)
    (R : TreeEmbedding G (Fintype.card (Connector s t q)) 1)
    (C : Chosen s t q ↪ V)
    (hT : Disjoint T.support {v})
    (hA : Disjoint A.support ({v} ∪ T.support))
    (hR : Disjoint R.support (({v} ∪ T.support) ∪ A.support))
    (hC : ∀ x, C x ∉ (({v} ∪ T.support) ∪ A.support) ∪ R.support) :
    Injective (scaffoldMap v T A R C) := by
  classical
  have hmT : ∀ u, T u ∈ T.support := fun u => (T.mem_support _).2 ⟨u,rfl⟩
  have hmA : ∀ u, A u ∈ A.support := fun u => (A.mem_support _).2 ⟨u,rfl⟩
  have hmR : ∀ u, R u ∈ R.support := fun u => (R.mem_support _).2 ⟨u,rfl⟩
  have hTv : ∀ u, T u ≠ v := fun u he =>
    Finset.disjoint_left.mp hT (hmT u) (by simpa using he)
  have hAv : ∀ u, A u ≠ v := fun u he =>
    Finset.disjoint_left.mp hA (hmA u) (mem_union_left _ (by simpa using he))
  have hRv : ∀ u, R u ≠ v := fun u he =>
    Finset.disjoint_left.mp hR (hmR u) (mem_union_left _ (mem_union_left _ (by simpa using he)))
  have hAT : ∀ u w, A u ≠ T w := fun u w he =>
    Finset.disjoint_left.mp hA (hmA u) (mem_union_right _ (he.symm ▸ hmT w))
  have hRT : ∀ u w, R u ≠ T w := fun u w he =>
    Finset.disjoint_left.mp hR (hmR u) (mem_union_left _ (mem_union_right _ (he.symm ▸ hmT w)))
  have hRA : ∀ u w, R u ≠ A w := fun u w he =>
    Finset.disjoint_left.mp hR (hmR u) (mem_union_right _ (he.symm ▸ hmA w))
  have hCv : ∀ x, C x ≠ v := fun x he => hC x (by simp [he])
  have hCT : ∀ x u, C x ≠ T u := fun x u he => hC x
    (mem_union_left _ (mem_union_left _ (mem_union_right _ (he.symm ▸ hmT u))))
  have hCA : ∀ x u, C x ≠ A u := fun x u he => hC x
    (mem_union_left _ (mem_union_right _ (he.symm ▸ hmA u)))
  have hCR : ∀ x u, C x ≠ R u := fun x u he => hC x
    (mem_union_right _ (he.symm ▸ hmR u))
  intro u w he
  cases u <;> cases w <;> simp only [scaffoldMap] at he
  all_goals first
    | exact rfl
    | exact congrArg Scaffold.second (T.injective he)
    | exact congrArg Scaffold.first (A.injective he)
    | exact congrArg Scaffold.reserve (R.injective he)
    | exact congrArg Scaffold.chosen (C.injective he)
    | exact (hTv _ he).elim
    | exact (hTv _ he.symm).elim
    | exact (hAv _ he).elim
    | exact (hAv _ he.symm).elim
    | exact (hRv _ he).elim
    | exact (hRv _ he.symm).elim
    | exact (hAT _ _ he).elim
    | exact (hAT _ _ he.symm).elim
    | exact (hRT _ _ he).elim
    | exact (hRT _ _ he.symm).elim
    | exact (hRA _ _ he).elim
    | exact (hRA _ _ he.symm).elim
    | exact (hCv _ he).elim
    | exact (hCv _ he.symm).elim
    | exact (hCT _ _ he).elim
    | exact (hCT _ _ he.symm).elim
    | exact (hCA _ _ he).elim
    | exact (hCA _ _ he.symm).elim
    | exact (hCR _ _ he).elim
    | exact (hCR _ _ he.symm).elim

lemma endpoint_chosen {s t q i : ℕ} (a : Fin s) (b : Fin t) (r : Fin (q+1))
    (hr : r.val%2 ≠ q%2) : ∃ x : Chosen s t q, endpoint i a b r = .chosen x := by
  have hrq : r.val ≠ q := by intro he; apply hr; rw [he]
  unfold endpoint
  simp only [hrq, ↓reduceIte]
  by_cases hr0 : r.val = 0
  · have hq : q%2 ≠ 0 := by simp only [hr0, Nat.zero_mod] at hr; exact Ne.symm hr
    simp only [hr0, hq, ↓reduceIte]
    exact ⟨.inl a, rfl⟩
  · simp only [hr0, hr, ↓reduceIte]
    exact ⟨.inr (a,b,r), rfl⟩

lemma endpoint_rich {s t q i j M : ℕ} (base : Scaffold s t q i → V)
    (hT : ∀ x (l : TreeLeaf (width s t) (i+1)),
      Rich G j M (base (.chosen x)) (base (.second (treeLeafNode _ _ l))))
    (hA : ∀ x (a : Fin s), Rich G j M (base (.chosen x)) (base (.first (starLeaf a))))
    (hR : ∀ x (r : Fin (Fintype.card (Connector s t q))),
      Rich G j M (base (.chosen x)) (base (.reserve (starLeaf r))))
    (a : Fin s) (b : Fin t) (r : Fin (q+1)) (hr : r.val%2 = q%2)
    (x : Chosen s t q) : Rich G j M (base (.chosen x)) (base (endpoint i a b r)) := by
  by_cases hrq : r.val = q
  · simp only [endpoint, hrq, ↓reduceIte, tailNode_last]
    exact hT x _
  · simp only [endpoint, hrq, ↓reduceIte]
    by_cases hr0 : r.val = 0
    · have hq : q%2 = 0 := by simpa only [hr0, Nat.zero_mod] using hr.symm
      simp only [hr0, hq, ↓reduceIte]
      exact hA x a
    · simp only [hr0, hr, ↓reduceIte, reservoirLeaf]
      exact hR x _

lemma links_rich {s t q i j M : ℕ} (base : Scaffold s t q i → V)
    (hT : ∀ x (l : TreeLeaf (width s t) (i+1)),
      Rich G j M (base (.chosen x)) (base (.second (treeLeafNode _ _ l))))
    (hA : ∀ x (a : Fin s), Rich G j M (base (.chosen x)) (base (.first (starLeaf a))))
    (hR : ∀ x (r : Fin (Fintype.card (Connector s t q))),
      Rich G j M (base (.chosen x)) (base (.reserve (starLeaf r)))) :
    ∀ e : Links s t q, Rich G j M (base (linkLeft i e)) (base (linkRight i e)) := by
  rintro ⟨a,b,r⟩
  by_cases hr : r.val%2 = q%2
  · have hrs : r.succ.val%2 ≠ q%2 := by simp only [Fin.val_succ]; omega
    obtain ⟨x,hx⟩ := endpoint_chosen (i := i) a b r.succ hrs
    change Rich G j M (base (endpoint i a b r.castSucc)) (base (endpoint i a b r.succ))
    rw [hx]
    exact rich_symm (endpoint_rich base hT hA hR a b r.castSucc hr x)
  · have hrs : r.succ.val%2 = q%2 := by simp only [Fin.val_succ]; omega
    obtain ⟨x,hx⟩ := endpoint_chosen (i := i) a b r.castSucc hr
    change Rich G j M (base (endpoint i a b r.castSucc)) (base (endpoint i a b r.succ))
    rw [hx]
    exact endpoint_rich base hT hA hR a b r.succ hrs x

/-- Assembly from the three extracted trees and their final common `X` set.
The vertex injection into `X` is selected here, after every extraction. -/
lemma assemble {s t q i j M : ℕ} (hq : 1 ≤ q) (hj : 2 ≤ j)
    (v : V) (X : Finset V)
    (T : TreeEmbedding G (width s t) (i+1)) (A : TreeEmbedding G s 1)
    (R : TreeEmbedding G (Fintype.card (Connector s t q)) 1)
    (hT : Disjoint T.support {v})
    (hA : Disjoint A.support ({v} ∪ T.support))
    (hR : Disjoint R.support (({v} ∪ T.support) ∪ A.support))
    (hX : ∀ x ∈ X, x ∉ (({v} ∪ T.support) ∪ A.support) ∪ R.support)
    (hXv : ∀ x ∈ X, G.Adj v x)
    (hcard : Fintype.card (Chosen s t q) ≤ X.card)
    (hQT : ∀ x ∈ X, ∀ l : TreeLeaf (width s t) (i+1),
      Rich G j M x (T (treeLeafNode _ _ l)))
    (hQA : ∀ x ∈ X, ∀ l : TreeLeaf s 1, Rich G j M x (A (treeLeafNode _ _ l)))
    (hQR : ∀ x ∈ X, ∀ l : TreeLeaf (Fintype.card (Connector s t q)) 1,
      Rich G j M x (R (treeLeafNode _ _ l)))
    (hM : Fintype.card (Scaffold s t q i) + Fintype.card (Links s t q) * (j+1) < M) :
    (TwoHubComplete s t (q*j+i)).IsContained G := by
  classical
  obtain ⟨C₀,hC₀⟩ := exists_fin_embedding_into X hcard
  let C : Chosen s t q ↪ V := (Fintype.equivFin _).toEmbedding.trans C₀
  have hCX : ∀ x, C x ∈ X := fun x => hC₀ _
  let base : Scaffold s t q i ↪ V :=
    ⟨scaffoldMap v T A R C, scaffoldMap_injective v T A R C hT hA hR (fun x => hX _ (hCX x))⟩
  have hr : ∀ e, Rich G (j-1+1) M (base (linkLeft i e)) (base (linkRight i e)) := by
    have hr' := links_rich (G := G) (j := j) (M := M) base
      (fun x l => hQT _ (hCX x) l)
      (fun x a => hQA _ (hCX x) (a, ()))
      (fun x r => hQR _ (hCX x) (r, ()))
    simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using hr'
  obtain ⟨F,hF,hlinks⟩ := realize_links base (linkLeft i) (linkRight i)
    (by simpa only [show j-1+2 = j+1 by omega] using hM) hr
  refine ⟨layoutCopy hq (by omega : 1 ≤ j) F ?_ ?_ hlinks⟩
  · intro u w hu
    rw [hF, hF]
    exact T.map_child hu
  · intro a
    rw [hF, hF]
    by_cases hq2 : q%2=0
    · simp only [firstHub, firstBranch, hq2, ↓reduceIte]
      exact A.map_child (star_child a)
    · simp only [firstHub, firstBranch, hq2, ↓reduceIte]
      exact hXv _ (hCX (.inl a))

end RichAssembly
end Erdos571Proof
