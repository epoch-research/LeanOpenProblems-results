import Submission.Contracts

/-! A finite greedy packing lemma. A block has `m` private positions; its
specification can depend on the index of the block. -/
namespace E571.HR
open Finset Function
variable {V : Type}

/-- Extend an embedding of the earlier blocks by one disjoint last block. -/
private def addBlock {n m : ℕ} (old : Fin n × Fin m ↪ V) (new : Fin m ↪ V)
    (sep : ∀ a k, old a ≠ new k) : Fin (n+1) × Fin m ↪ V where
  toFun a := Fin.lastCases (motive := fun _ ↦ V) (new a.2) (fun i ↦ old (i, a.2)) a.1
  inj' := by
    rintro ⟨i,k⟩ ⟨j,l⟩
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [new.injective.eq_iff]
      | cast j => simp [(sep (j,l) k).symm]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [sep (i,k) l]
      | cast j => simp [old.injective.eq_iff]

private theorem addBlock_last {n m : ℕ} (old : Fin n × Fin m ↪ V) (new : Fin m ↪ V)
    (sep : ∀ a k, old a ≠ new k) (k : Fin m) :
    addBlock old new sep (Fin.last n, k) = new k := by
  change Fin.lastCases (motive := fun _ ↦ V) (new k) (fun i ↦ old (i,k)) (Fin.last n) = _
  exact Fin.lastCases_last

private theorem addBlock_cast {n m : ℕ} (old : Fin n × Fin m ↪ V) (new : Fin m ↪ V)
    (sep : ∀ a k, old a ≠ new k) (i : Fin n) (k : Fin m) :
    addBlock old new sep (i.castSucc, k) = old (i,k) := by
  change Fin.lastCases (motive := fun _ ↦ V) (new k) (fun i ↦ old (i,k)) i.castSucc = _
  exact Fin.lastCases_castSucc i

/-- Select a whole family of blocks outside `S`, with global injectivity on
(index, position). In each request one may forbid `S` and the earlier blocks. -/
theorem pack (n m : ℕ) (S : Finset V) (W : Fin n → (Fin m → V) → Prop)
    (get : ∀ i (B : Finset V), S ⊆ B → B.card ≤ S.card + n*m →
      ∃ f : Fin m ↪ V, W i f ∧ ∀ k, f k ∉ B) :
    ∃ f : Fin n × Fin m ↪ V, (∀ i, W i (fun k ↦ f (i,k))) ∧ ∀ z, f z ∉ S := by
  classical
  induction n with
  | zero =>
    exact ⟨⟨fun z ↦ z.1.elim0, fun {a} ↦ a.1.elim0⟩, fun i ↦ i.elim0, fun z ↦ z.1.elim0⟩
  | succ n ih =>
    obtain ⟨old, hold, hfresh⟩ := ih (fun i ↦ W i.castSucc) (fun i B hB hc ↦
      get i.castSucc B hB (by rw [Nat.succ_mul]; omega))
    let used := univ.map old
    have hu (a) : old a ∈ used := mem_map.mpr ⟨a, mem_univ _, rfl⟩
    have hcard : (S ∪ used).card ≤ S.card + (n+1)*m := by
      have := card_union_le S used
      have hused : used.card = n*m := by simp [used]
      rw [Nat.succ_mul]
      omega
    obtain ⟨new, hnew, hdis⟩ := get (Fin.last n) (S ∪ used) subset_union_left hcard
    have sep (a k) : old a ≠ new k := fun e ↦ hdis k (mem_union_right _ (e ▸ hu a))
    refine ⟨addBlock old new sep, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun a ↦ ?_) i
      · simpa only [addBlock_last] using hnew
      · simpa only [addBlock_cast] using hold a
    · rintro ⟨i,k⟩
      refine Fin.lastCases ?_ (fun a ↦ ?_) i
      · rw [addBlock_last]
        exact fun he ↦ hdis k (mem_union_left _ he)
      · simpa only [addBlock_cast] using hfresh (a,k)

end E571.HR
