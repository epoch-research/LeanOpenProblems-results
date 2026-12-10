import Submission.Common

/-! The predecessor budget for extending a successful marked prefix. -/
namespace ES548

variable {V : Type*}

/-- If the mark is successful but its open prefix fails, the mark is unique in the word:
any strictly later open prefix extends the successful mark. -/
private lemma exceptional_mark_unique {P : V → List V → Prop} {Q : List V → Prop}
    (extend : ∀ c (i s : List V), P c i → Q (i ++ c :: s))
    {b c : V} {i j o t : List V} (hi : P b i) (hni : ¬ Q i) (hj : P c j) (hnj : ¬ Q j)
    (he : i ++ b :: o = j ++ c :: t) : i = j ∧ b = c ∧ o = t := by
  simp only [List.append_eq_append_iff, List.cons_eq_append_iff, List.cons_eq_cons] at he
  rcases he with (⟨u, rfl, ⟨rfl, rfl, rfl⟩ | ⟨s, rfl, rfl⟩⟩ |
    ⟨u, rfl, ⟨rfl, rfl, rfl⟩ | ⟨s, rfl, rfl⟩⟩)
  · simp
  · exact (hnj (extend _ _ _ hi)).elim
  · simp
  · exact (hni (extend _ _ _ hj)).elim

/-- The `Q` failures which cannot be paid for by a `P` failure at the very same dart/state. -/
private noncomputable def exceptions [Fintype V] (G : SimpleGraph V)
    (P : V → V → List V → Prop) (Q : V → List V → Prop) (a b : V) : Finset (List V × List V) := by
  classical exact (states a b).filter fun z => G.Adj a b ∧ P a b z.1 ∧ ¬ Q a z.1

private lemma badAt_le_add_exceptions [Fintype V] (G : SimpleGraph V)
    (P : V → V → List V → Prop) (Q : V → List V → Prop) (a b : V) :
    haveI := Classical.propDecidable
    (if G.Adj a b then badAt (fun x _ i => Q x i) a b else 0) ≤
      (if G.Adj a b then badAt P a b else 0) + (exceptions G P Q a b).card := by
  classical
  by_cases hab : G.Adj a b
  · simp only [if_pos hab, badAt]
    let B := (states a b).filter fun z => ¬ P a b z.1
    calc
      _ ≤ (B ∪ exceptions G P Q a b).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨hs, hq⟩ := Finset.mem_filter.mp hz
        by_cases hp : P a b z.1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, hab, hp, hq⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hp⟩)
      _ ≤ _ := Finset.card_union_le _ _
  · simp [hab]

/-- For a fixed tail `a`, reinsert the marked head `b` in each exceptional state. The
resulting words are permutations of all vertices except `a`, and determine their marks. -/
private lemma sum_exceptions_le [Fintype V] (G : SimpleGraph V)
    (P : V → V → List V → Prop) (Q : V → List V → Prop)
    (extend : ∀ a c (i s : List V), P a c i → Q a (i ++ c :: s)) (a : V) :
    ∑ b : V, (exceptions G P Q a b).card ≤ (Fintype.card V - 1).factorial := by
  classical
  let U : Finset V := Finset.univ.erase a
  let E := Finset.univ.sigma (exceptions G P Q a)
  let word (x : Σ _ : V, List V × List V) := x.2.1 ++ x.1 :: x.2.2
  have spec {b : V} {i o : List V} (hx : ⟨b, (i, o)⟩ ∈ E) :
      (i, o) ∈ states a b ∧ G.Adj a b ∧ P a b i ∧ ¬ Q a i := by
    simpa only [E, Finset.mem_sigma, Finset.mem_univ, true_and, exceptions, Finset.mem_filter] using hx
  calc
    _ = E.card := (Finset.card_sigma _ _).symm
    _ ≤ U.toList.permutations.toFinset.card := by
      apply Finset.card_le_card_of_injOn word
      · rintro ⟨b, i, o⟩ hx
        obtain ⟨hz, hab, -, -⟩ := spec hx
        have hperm : (i ++ o).Perm (U.erase b).toList :=
          ES548IntervalReflection.mem_wordStates.mp hz
        have hb : b ∈ U := Finset.mem_erase.mpr ⟨hab.ne.symm, Finset.mem_univ b⟩
        have hins := Finset.toList_insert (Finset.notMem_erase b U)
        rw [Finset.insert_erase hb] at hins
        exact List.mem_toFinset.mpr <| List.mem_permutations.mpr <|
          List.perm_middle.trans ((hperm.cons b).trans hins.symm)
      · rintro ⟨b, i, o⟩ hx ⟨c, j, t⟩ hy he
        obtain ⟨-, -, hi, hni⟩ := spec hx
        obtain ⟨-, -, hj, hnj⟩ := spec hy
        obtain ⟨rfl, rfl, rfl⟩ := exceptional_mark_unique (extend a) hi hni hj hnj he
        rfl
    _ ≤ U.toList.permutations.length := List.toFinset_card_le _
    _ = _ := by rw [List.length_permutations, Finset.length_toList,
                      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

/-- The total failure count for open prefixes is at most the marked failure count plus
one exceptional mark per tail and order. -/
theorem bad_pred {V : Type*} [Fintype V] (G : SimpleGraph V) (P : V → V → List V → Prop)
    (Q : V → List V → Prop) (extend : ∀ a c (i s : List V), P a c i → Q a (i ++ c :: s)) :
    bad G (fun a _ i => Q a i) ≤ bad G P + budget V := by
  classical
  calc
    _ ≤ bad G P + ∑ a : V, ∑ b : V, (exceptions G P Q a b).card := by
      unfold bad
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        badAt_le_add_exceptions G P Q a b
    _ ≤ bad G P + budget V := by
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _a : V, (Fintype.card V - 1).factorial :=
          Finset.sum_le_sum fun a _ => sum_exceptions_le G P Q extend a
        _ = budget V := by simp [budget]

end ES548
