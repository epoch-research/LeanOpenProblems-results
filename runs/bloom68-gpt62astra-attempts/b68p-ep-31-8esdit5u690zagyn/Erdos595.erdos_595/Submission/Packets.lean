import Submission.ReplayDefs

namespace Mask595

open Cardinal Set

/-- In every row, replay each earlier test in its coded slot and fill the remaining
slots with dummies. Choosing the whole array at once keeps it independent. -/
theorem makePackets {V : Type} (G : SimpleGraph V) (c : V → V → ℕ) (E : CanExtend G)
    {i : Stage} (prev : Prev G c i) :
    ∃ p : Packets V i, (∀ x k, p x k ∉ oldSet prev) ∧
      Function.Injective (fun z : Row × Pos i ↦ p z.1 z.2) ∧
      (∀ x k x' k', ¬G.Adj (p x k) (p x' k')) ∧
      (∀ x k, (∀ v ∈ oldSet prev, ¬G.Adj (p x k) v) ∨
        ∃ (h : Set.Iio i) (q : (prev h).Q),
          ∀ v ∈ oldSet prev, G.Adj (p x k) v → v ∈ (prev h).mask ((prev h).source q)) ∧
      (∀ (h : Set.Iio i) (q : (prev h).Q) (x : Row),
        ∃ k, Realizes G c (prev h).p q.val (p x k)) := by
  classical
  let Request := Σ h : Iio i, (prev h).Q
  let code : Request ↪ (Σ h : Iio i, Pos h.val → ℕ) :=
    (Function.Embedding.refl (Iio i)).sigmaMap fun h ↦ (prev h).code
  obtain ⟨slots⟩ := slot_embed i
  let slot : Request ↪ Pos i := code.trans slots
  let decode : Pos i → Option Request := Function.partialInv slot
  have decode_slot (r : Request) : decode (slot r) = some r :=
    Function.partialInv_left slot.injective r

  let allow : Option Request → Set V
    | none => ∅
    | some r => (prev r.1).mask ((prev r.1).source r.2)
  let R : Option Request → V → Prop
    | none => fun _ ↦ True
    | some r => Realizes G c (prev r.1).p r.2.val
  have sub (o : Option Request) : allow o ⊆ oldSet prev := by
    rcases o with _ | r
    · exact empty_subset _
    · intro v hv
      exact mem_iUnion.mpr ⟨r.1, (prev r.1).keep_mask _ hv⟩
  have live (o : Option Request) : Live G (allow o) (R o) := by
    rcases o with _ | r
    · intro S hS
      obtain ⟨y, hy, hadj⟩ := E S ∅ hS (empty_subset S) (by simp)
      exact ⟨y, hy, trivial, fun v hv ↦ (hadj v hv).mp⟩
    · exact (prev r.1).live r.2

  have hsize : #(Row × Pos i) ≤ budget := by
    simp only [mk_prod, lift_id]
    exact mul_le_of_le budget_inf row_le_budget (pos_le_budget i)
  obtain ⟨f, hinj, hf, hind⟩ := choose_batch budget budget_inf hsize G (oldSet prev)
    (oldSet_small prev) (fun z ↦ allow (decode z.2)) (fun z ↦ sub (decode z.2))
    (fun z ↦ R (decode z.2)) (fun z ↦ live (decode z.2))
  refine ⟨fun x k ↦ f (x, k), fun x k ↦ (hf (x, k)).1, hinj,
    fun x k x' k' ↦ hind (x, k) (x', k'), ?_, ?_⟩
  · intro x k
    have hmask : ∀ v ∈ oldSet prev, G.Adj (f (x, k)) v → v ∈ allow (decode k) :=
      (hf (x, k)).2.2
    rcases hk : decode k with _ | r <;> rw [hk] at hmask
    · exact Or.inl hmask
    · exact Or.inr ⟨r.1, r.2, hmask⟩
  · intro h q x
    let r : Request := ⟨h, q⟩
    refine ⟨slot r, ?_⟩
    have hr : R (decode (slot r)) (f (x, slot r)) := (hf (x, slot r)).2.1
    rw [decode_slot r] at hr
    exact hr

end Mask595
