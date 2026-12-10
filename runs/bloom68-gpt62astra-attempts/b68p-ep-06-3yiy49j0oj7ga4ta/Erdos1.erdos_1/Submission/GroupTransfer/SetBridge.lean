import Submission.GroupTransfer.Rows

/-! # Interface to the finset predicate (only its definition is used) -/
namespace Erdos1.GroupTransfer
open Finset

/-- Definitional copy of the predicate from the entry module, to avoid an import cycle. -/
abbrev IsSumDistinctSet (A : Finset ℕ) (N : ℕ) : Prop :=
    A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective

variable {X : Type*} [Fintype X] {w : X → ℕ}

theorem TernaryFree.injective_sums (h : TernaryFree w) :
    Function.Injective (fun s : Finset X => s.sum w) := by
  classical
  intro s t hst
  let e (i : X) : ℤ := (if i ∈ s then 1 else 0) - (if i ∈ t then 1 else 0)
  have he (i) : |e i| ≤ 1 := by unfold e; split_ifs <;> decide
  have hst' : s.sum (fun i => (w i : ℤ)) = t.sum (fun i => (w i : ℤ)) := by exact_mod_cast hst
  have hz : ∑ i, e i * (w i : ℤ) = 0 := by
    simp [e, sub_mul, ite_mul, sum_sub_distrib, sum_ite_mem, hst']
  ext i
  have hi := h e he hz i
  dsimp only [e] at hi
  split_ifs at hi <;> simp_all

/-- Convert an indexed row to a set *without* losing cardinality to duplicate weights. -/
theorem TernaryFree.exists_set (h : TernaryFree w) {N : ℕ} (hw : ∀ i, 0 < w i ∧ w i ≤ N) :
    ∃ A : Finset ℕ, IsSumDistinctSet A N ∧ A.card = Fintype.card X := by
  classical
  have hinj := h.injective_sums
  have hwi : Function.Injective w := by
    intro i j hij
    have heq : ({i} : Finset X).sum w = ({j} : Finset X).sum w := by simpa using hij
    simpa using hinj heq
  let emb : X ↪ ℕ := ⟨w, hwi⟩
  refine ⟨univ.map emb, ⟨?_, ?_⟩, by simp⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact mem_Icc.mpr (hw i)
  · intro s t hst
    obtain ⟨u, _, hu⟩ := subset_map_iff.mp (mem_powerset.mp s.2)
    obtain ⟨v, _, hv⟩ := subset_map_iff.mp (mem_powerset.mp t.2)
    change s.val.sum id = t.val.sum id at hst
    rw [hu,hv] at hst
    have huv : u = v := hinj (by simpa [emb] using hst)
    exact Subtype.ext (hu.trans ((huv ▸ hv).symm))

end Erdos1.GroupTransfer
