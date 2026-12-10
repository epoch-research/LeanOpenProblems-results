import Submission.Configuration

/-! # Finiteness of configurations and containment from a full configuration -/

namespace Erdos548.Count

/-- A length bounded by `n`, together with the ordered entries at that length. -/
private abbrev ListCode (V : Type*) (n : ℕ) := Σ k : Fin (n + 1), List.Vector V k.val

private def packList {V : Type*} {n : ℕ} (l : List V) (h : l.length ≤ n) : ListCode V n :=
  ⟨⟨l.length, Nat.lt_succ_of_le h⟩, ⟨l, rfl⟩⟩

variable {R V : Type*} [Fintype R] [Fintype V] [Inhabited V]

private theorem length_bounds {T : SimpleGraph R} {G : SimpleGraph V} {S : Finset R}
    {q : R → ℕ} {two : Bool} (c : Config T G S q two) :
    c.free.length ≤ Fintype.card V ∧ c.rest.length ≤ Fintype.card V ∧
      ∀ v, ∀ l ∈ c.bins v, l.length ≤ Fintype.card V := by
  have mass := congrArg Multiset.card c.full
  simp only [Multiset.card_add, Multiset.card_map, Multiset.card_sum, Multiset.coe_card,
    Finset.card_val, Finset.card_univ] at mass
  refine ⟨by omega, by omega, ?_⟩
  intro v l hl
  calc
    l.length ≤ (c.bins v).flatten.length := (List.sublist_flatten_of_mem hl).length_le
    _ ≤ ∑ w, (c.bins w).flatten.length :=
      Finset.single_le_sum (fun w _ => Nat.zero_le (c.bins w).flatten.length) (Finset.mem_univ v)
    _ ≤ Fintype.card V := by omega

/-- A configuration is determined by its images and its length-bounded ordered lists. -/
instance configFinite (T : SimpleGraph R) (G : SimpleGraph V) (S : Finset R) (q : R → ℕ)
    (two : Bool) : Finite (Config T G S q two) := by
  let W := ListCode V (Fintype.card V)
  let encode (c : Config T G S q two) : (R → V) × ((v : R) → Fin (q v) → W) × W × W :=
    let bounds := length_bounds c
    (c.img, fun v i =>
      have hi : i.val < (c.bins v).length := by simpa only [c.lengths] using i.isLt
      packList ((c.bins v)[i.val]'hi) (bounds.2.2 v _ (List.getElem_mem hi)),
      packList c.free bounds.1, packList c.rest bounds.2.1)
  refine Finite.of_injective encode ?_
  intro c d h
  apply Config.ext
  · exact congrArg Prod.fst h
  · funext v
    apply List.ext_getElem ((c.lengths v).trans (d.lengths v).symm)
    intro j hj _
    let i : Fin (q v) := ⟨j, by simpa only [c.lengths] using hj⟩
    exact congrArg (fun x => (x.2.1 v i).2.toList) h
  · exact congrArg (fun x => x.2.2.1.2.toList) h
  · exact congrArg (fun x => x.2.2.2.2.toList) h

/-- When every role is active, the image map gives an injective graph homomorphism. -/
theorem contained_of_config (T : SimpleGraph R) (G : SimpleGraph V) {q : R → ℕ} {two : Bool}
    (c : Config T G Finset.univ q two) : T.IsContained G := by
  have hle : (Finset.univ : Finset R).val.map c.img ≤ (Finset.univ : Finset V).val := by
    rw [← c.full, add_assoc, add_assoc]
    exact Multiset.le_add_right _ _
  have nd := Multiset.nodup_of_le hle Finset.univ.nodup
  refine ⟨⟨⟨c.img, fun {v w} h => c.adj v (Finset.mem_univ v) w (Finset.mem_univ w) h⟩, ?_⟩⟩
  exact fun {v w} => Multiset.inj_on_of_nodup_map nd v (Finset.mem_univ v) w (Finset.mem_univ w)

end Erdos548.Count
