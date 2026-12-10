import Submission.Itinerary

/-! Allocate one bridge to each transition, matching unordered label pairs. -/

namespace EG.BlueprintConstruction
open Finset
variable {V I D : Type*} [Fintype V] [Fintype I] [Fintype D] {G : SimpleGraph V}
  {W S : Finset V} {k : ℕ} {R : Routers G W S k} {B : Bridges R}

/-- In each row, transitions inject both into requests and into the internal
edges of that row. Its capped capacity therefore suffices for an embedding.
Embeddings from different rows have disjoint images. -/
theorem assign (P : Requests B I) (idx : D → I) (row : D → Sym2 (Finset V))
    (nodiag : ∀ p, ¬(row p).IsDiag)
    (once : ∀ a b, idx a = idx b → row a = row b → a = b)
    (witness : ∀ p, ∃ e ∈ (P.walk (idx p)).edges, Sym2.map R.label e = row p) :
    ∃ f : D ↪ Sym2 V, ∀ p, f p ∈ betweenLabels B.avail R.label (row p) := by
  classical
  choose old hold hrow using witness
  let F (r : Sym2 (Finset V)) := {p : D // row p = r}
  have enough (r : Sym2 (Finset V)) (hr : ¬r.IsDiag) :
      Fintype.card (F r) ≤ (betweenLabels B.avail R.label r).card := by
    have hi : Function.Injective (fun p : F r => idx p.val) := by
      intro a b h
      exact Subtype.ext (once _ _ h (a.property.trans b.property.symm))
    have hcount := (Fintype.card_le_of_injective _ hi).trans P.count
    let E := betweenLabels (inside G B.A \ B.removed) R.label r
    let orig (p : F r) : E := ⟨old p.val, mem_filter.mpr
      ⟨P.sub _ (List.mem_toFinset.mpr (hold p.val)), (hrow p.val).trans p.property⟩⟩
    have hinj : Function.Injective orig := by
      intro a b h
      apply hi
      change idx a.val = idx b.val
      by_contra hab
      have he : old a.val = old b.val := congrArg Subtype.val h
      apply disjoint_left.mp (P.disj _ _ hab) (List.mem_toFinset.mpr (hold a.val))
      rw [he]
      exact List.mem_toFinset.mpr (hold b.val)
    have hinternal : Fintype.card (F r) ≤ E.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective orig hinj
    exact (le_min hcount hinternal).trans (B.cap r hr)
  choose emb hemb using fun r hr => Function.Embedding.exists_of_card_le_finset (enough r hr)
  let f (p : D) := emb (row p) (nodiag p) ⟨p, rfl⟩
  have hf (p : D) : f p ∈ betweenLabels B.avail R.label (row p) :=
    hemb (row p) (nodiag p) ⟨⟨p, rfl⟩, rfl⟩
  have eval (r : Sym2 (Finset V)) (hr : ¬r.IsDiag) (p : F r) : f p.val = emb r hr p := by
    rcases p with ⟨p, rfl⟩
    rfl
  refine ⟨⟨f, ?_⟩, hf⟩
  intro a b hab
  have same : row a = row b := calc
    row a = Sym2.map R.label (f a) := (mem_filter.mp (hf a)).2.symm
    _ = Sym2.map R.label (f b) := congrArg _ hab
    _ = row b := (mem_filter.mp (hf b)).2
  let b' : F (row a) := ⟨b, same.symm⟩
  have he : emb (row a) (nodiag a) ⟨a, rfl⟩ = emb (row a) (nodiag a) b' :=
    hab.trans (eval _ (nodiag a) b')
  exact congrArg Subtype.val ((emb (row a) (nodiag a)).injective he)

end EG.BlueprintConstruction
