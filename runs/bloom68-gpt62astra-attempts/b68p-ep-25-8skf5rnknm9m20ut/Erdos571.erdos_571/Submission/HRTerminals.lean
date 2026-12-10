import Submission.HRConnector

/-! Choice of both caps and all the ports, before allocating any private
vertices. The parity choice is made even when there are no edges to route. -/
namespace E571.HR
open SimpleGraph Finset Function

variable {V : Type} {G : SimpleGraph V} {h j M : ℕ}

structure Terminals (P : Pat) (R : Reservoir G h j M) (hl : P.l ≤ h) (t : ℕ) where
  emb : Bool ⊕ P.Vert ↪ V
  first_eq : emb (.inl false) = R.s
  left_eq : ∀ i : Fin P.l, emb (.inr (.inl i)) = R.x (i.castLE hl)
  second_mem : emb (.inl true) ∈ pool R (t+1)
  right_adj : ∀ i : Fin P.r, G.Adj (emb (.inl true)) (emb (.inr (.inr i)))
  right_mem : ∀ i : Fin P.r, emb (.inr (.inr i)) ∈ pool R t

/-- Choose the second cap freshly in the opposite pool from the right ports,
then embed all right ports in its neighborhood off the first cap and anchors. -/
theorem terminals (P : Pat) (R : Reservoir G h j M) (hl : P.l ≤ h) (t : ℕ)
    (hM : h + P.r + 2 ≤ M) : Nonempty (Terminals P R hl t) := by
  classical
  let A := insert R.s (univ.map R.x)
  have hA : A.card ≤ h + 1 := by simpa [A] using card_insert_le R.s (univ.map R.x)
  have hs : R.s ∈ A := mem_insert_self ..
  have hx (i : Fin h) : R.x i ∈ A := mem_insert_of_mem (mem_map_of_mem _ (mem_univ i))
  obtain ⟨c, hc, hcA⟩ := exists_mem_notMem_of_card_lt_card
    ((show A.card < M by omega).trans_le (card_pool R (t+1)))
  let N := (pool R t).filter (G.Adj c)
  have hN : M ≤ N.card := degree_prev R t hc
  have hsize : Fintype.card (Fin P.r) ≤ (N \ A).card := by
    rw [Fintype.card_fin]
    exact (show P.r ≤ N.card - A.card by omega).trans (le_card_sdiff A N)
  obtain ⟨U, hU⟩ := Embedding.exists_of_card_le_finset hsize
  have hUN (i : Fin P.r) : U i ∈ N ∧ U i ∉ A := mem_sdiff.mp (hU ⟨i, rfl⟩)
  have hr (i : Fin P.r) : U i ∈ pool R t ∧ G.Adj c (U i) := mem_filter.mp (hUN i).1
  let L := (Fin.castLEEmb hl).trans R.x
  have hLA (i : Fin P.l) : L i ∈ A := hx _
  let ports : P.Vert → V := Sum.elim L U
  have hports : Injective ports := L.injective.sumElim U.injective
    (fun i k eq ↦ (hUN k).2 (eq ▸ hLA i))
  let C : Bool → V := fun | false => R.s | true => c
  have hsne : R.s ≠ c := fun eq ↦ hcA (eq ▸ hs)
  have hC : Injective C := by
    intro a b eq
    cases a <;> cases b
    · rfl
    · exact (hsne eq).elim
    · exact (hsne eq.symm).elim
    · rfl
  have hdis (b : Bool) (p : P.Vert) : C b ≠ ports p := by
    cases b <;> rcases p with i | k
    · exact (R.adjx _).ne
    · exact fun (eq : R.s = U k) ↦ (hUN k).2 (eq ▸ hs)
    · exact fun (eq : c = L i) ↦ hcA (eq ▸ hLA i)
    · exact (hr k).2.ne
  exact ⟨⟨⟨Sum.elim C ports, hC.sumElim hports hdis⟩, rfl, fun _ ↦ rfl,
    hc, fun i ↦ (hr i).2, fun i ↦ (hr i).1⟩⟩

end E571.HR
