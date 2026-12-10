import Submission.Anchored

/-!
# Balance of the anchored subdivision

Each active shadow edge pays for its selected interior vertices and one additional incident
segment. The extra segments, together with shadow balance, pay for the change of density.
-/

namespace Erdos571.Pattern

variable {R U E : Type*}

/-- Slice a finite set of pairs at a given first coordinate. -/
private noncomputable def pairSlice {α β : Type*} [Fintype β] (s : Finset (α × β)) (a : α) :
    Finset β := by
  classical exact Finset.univ.filter fun b => (a, b) ∈ s

@[simp] private theorem mem_pairSlice {α β : Type*} [Fintype β] {s : Finset (α × β)}
    {a : α} {b : β} : b ∈ pairSlice s a ↔ (a, b) ∈ s := by
  classical simp [pairSlice]

/-- Use the segment to the left of each selected position, and the segment to the right of the
last selected position. This only concerns the linear order of the positions, not the endpoints. -/
private theorem card_add_one_le_segments {m : ℕ} {t : Finset (Fin m)}
    {c : Finset (Fin (m+1))} (ht : t.Nonempty) (hl : ∀ i ∈ t, i.castSucc ∈ c)
    (hr : ∀ i ∈ t, i.succ ∈ c) : t.card + 1 ≤ c.card := by
  classical
  have hnot : (t.max' ht).succ ∉ t.map Fin.castSuccEmb := by
    intro h
    obtain ⟨i, hi, heq⟩ := Finset.mem_map.mp h
    have hle : i.val ≤ (t.max' ht).val := t.le_max' i hi
    have hval : i.val = (t.max' ht).val + 1 := congrArg Fin.val heq
    omega
  calc
    t.card + 1 = (insert (t.max' ht).succ (t.map Fin.castSuccEmb)).card := by
      simp [Finset.card_insert_of_notMem hnot]
    _ ≤ c.card := by
      apply Finset.card_le_card
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hr _ (t.max'_mem ht)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
        exact hl i hi

/-- On an active shadow edge there is at least one more incident segment than selected interiors. -/
private theorem active_chain_count (J : Pattern R U E) (m : ℕ)
    (S : Finset (U ⊕ (E × Fin m))) (e : E) (c : Finset (Fin (m+1)))
    (hc : ∀ j, (J.anchored m).Incident S (.inr (e, j)) → j ∈ c)
    (ha : J.Incident S.toLeft e ∨ (pairSlice S.toRight e).Nonempty) :
    (pairSlice S.toRight e).card + 1 ≤ c.card := by
  classical
  by_cases ht : (pairSlice S.toRight e).Nonempty
  · apply card_add_one_le_segments ht
    · intro i hi
      exact hc _ ⟨true, .inr (e, i), by simpa using hi, J.chainVertex_inner m e i⟩
    · intro i hi
      exact hc _ ⟨false, .inr (e, i), by simpa using hi, J.chainVertex_inner m e i⟩
  · obtain ⟨side, u, hu, he⟩ := ha.resolve_right ht
    have hne : c.Nonempty := by
      cases side
      · refine ⟨0, hc _ ⟨false, .inl u, Finset.mem_toLeft.mp hu, ?_⟩⟩
        change J.chainVertex m e 0 = _
        simp [he, shadowVertex]
      · refine ⟨Fin.last m, hc _ ⟨true, .inl u, Finset.mem_toLeft.mp hu, ?_⟩⟩
        change J.chainVertex m e (Fin.last (m+1)) = _
        simp [he, shadowVertex]
    simpa [Finset.not_nonempty_iff_eq_empty.mp ht] using Finset.card_pos.mpr hne

private theorem sum_card_pairSlice {α β : Type*} [Fintype α] [Fintype β]
    (s : Finset (α × β)) : ∑ a, (pairSlice s a).card = s.card := by
  classical
  simp only [pairSlice, Finset.card_filter]
  rw [← Fintype.sum_prod_type']
  simp [Finset.sum_ite_mem]

/-- The density bookkeeping, with no positivity or division assumptions. -/
private theorem anchored_density_bound {a b p q s c n m : ℕ} (hs : p + q = s)
    (hp : b * p ≤ a * c) (hq : q ≤ m * c) (hn : s + c ≤ n) :
    (a + b * (m+1)) * s ≤ (a + b*m) * n := by
  have h : b * s ≤ (a + b*m) * c := calc
    b * s = b*p + b*q := by rw [← hs, Nat.mul_add]
    _ ≤ a*c + b*(m*c) := Nat.add_le_add hp (Nat.mul_le_mul_left b hq)
    _ = _ := by ring
  calc
    _ = (a + b*m) * s + b*s := by ring
    _ ≤ (a + b*m) * s + (a + b*m) * c := Nat.add_le_add_left h _
    _ = (a + b*m) * (s+c) := (Nat.mul_add _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hn

/-- Attaching the anchor teeth and replacing each shadow edge by a chain of `m+1` edges
preserves balance. No restrictions on the endpoints, nor positivity of any count, are needed. -/
theorem anchored_balanced (J : Pattern R U E) [Fintype U] [Fintype E] (hbal : J.Balanced)
    (m : ℕ) : (J.anchored m).Balanced := by
  classical
  intro S
  let t := pairSlice S.toRight
  let A := Finset.univ.filter fun e => J.Incident S.toLeft e ∨ (t e).Nonempty
  let I := Finset.univ.filter ((J.anchored m).Incident S)
  let d := pairSlice I.toRight
  have memA (e : E) : e ∈ A ↔ J.Incident S.toLeft e ∨ (t e).Nonempty := by simp [A]
  have memI (z) : z ∈ I ↔ (J.anchored m).Incident S z := by simp [I]
  have inactive (e : E) (he : e ∉ A) : t e = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp (fun ht => he ((memA e).mpr (.inr ht)))
  -- Every active chain contributes an extra segment, while all selected interiors lie on
  -- active chains and there are at most `m` positions on each one.
  have hlocal (e : E) : (t e).card + (if e ∈ A then 1 else 0) ≤ (d e).card := by
    by_cases he : e ∈ A
    · rw [if_pos he]
      refine active_chain_count J m S e _ (fun j hj => ?_) ((memA e).mp he)
      exact mem_pairSlice.mpr (Finset.mem_toRight.mpr ((memI _).mpr hj))
    · simp [he, inactive e he]
  have hslots (e : E) : (t e).card ≤ if e ∈ A then m else 0 := by
    by_cases he : e ∈ A
    · simpa [he] using Finset.card_le_univ (t e)
    · simp [he, inactive e he]
  have hchains : S.toRight.card + A.card ≤ I.toRight.card := by
    simpa [t, d, Finset.sum_add_distrib, sum_card_pairSlice, Finset.sum_ite_mem] using
      (Finset.sum_le_sum (s := Finset.univ) fun e _ => hlocal e)
  have hcap : S.toRight.card ≤ m * A.card := by
    simpa [t, sum_card_pairSlice, Finset.sum_ite_mem, mul_comm] using
      (Finset.sum_le_sum (s := Finset.univ) fun e _ => hslots e)
  -- Each selected original internal vertex has its own incident tooth.
  have hteeth : S.toLeft ⊆ I.toLeft := by
    intro u hu
    exact Finset.mem_toLeft.mpr ((memI _).mpr ⟨true, .inl u, Finset.mem_toLeft.mp hu, rfl⟩)
  have hinc : S.card + A.card ≤ I.card := by
    rw [← Finset.card_toLeft_add_card_toRight (u := S), add_assoc,
        ← Finset.card_toLeft_add_card_toRight (u := I)]
    exact Nat.add_le_add (Finset.card_le_card hteeth) hchains
  have hsub : Finset.univ.filter (J.Incident S.toLeft) ⊆ A := by
    intro e he
    exact (memA e).mpr (.inl (Finset.mem_filter.mp he).2)
  have hp : Fintype.card E * S.toLeft.card ≤ Fintype.card U * A.card := by
    apply (hbal S.toLeft).trans
    apply Nat.mul_le_mul_left
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using Finset.card_le_card hsub
  have h := anchored_density_bound (Finset.card_toLeft_add_card_toRight (u := S)) hp hcap hinc
  simpa [I, Nat.card_eq_fintype_card, Fintype.card_subtype] using h

section Complement

variable (J : Pattern R U E) [Fintype U] [Fintype E]

/-- The incident and nonincident edge counts add up to `#E`, just as the selected and
retained vertex counts add up to `#U`. Thus both inequalities use the same total `#E * #U`. -/
private theorem incident_bound_iff [DecidableEq U] (S : Finset U) :
    (Fintype.card E * S.card ≤ Fintype.card U * Nat.card {e : E // J.Incident S e}) ↔
    Fintype.card U * Nat.card {e : E // ¬ J.Incident S e} ≤ Fintype.card E * Sᶜ.card := by
  classical
  have hparts : Nat.card {e : E // J.Incident S e} + Nat.card {e : E // ¬ J.Incident S e} =
      Fintype.card E := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
  have htotal : Fintype.card E * S.card + Fintype.card E * Sᶜ.card =
      Fintype.card U * Nat.card {e : E // J.Incident S e} +
        Fintype.card U * Nat.card {e : E // ¬ J.Incident S e} := by
    rw [← Nat.mul_add, ← Nat.mul_add, Finset.card_add_card_compl, hparts, Nat.mul_comm]
  omega

/-- The complement criterion for balance, in cross-multiplied form: labels not incident to
any removed internal vertex are bounded in terms of the number of retained internal vertices. -/
theorem balanced_iff_card_not_incident_compl_le [DecidableEq U] :
    J.Balanced ↔ ∀ B : Finset U,
      Fintype.card U * Nat.card {e : E // ¬ J.Incident Bᶜ e} ≤ Fintype.card E * B.card := by
  constructor
  · intro hb B
    simpa using (incident_bound_iff J Bᶜ).mp (hb Bᶜ)
  · intro h S
    apply (incident_bound_iff J S).mpr
    simpa using h Sᶜ

/-- Equivalent endpoint formulation. A retained label may have arbitrary root endpoints;
all of its internal endpoints must belong to `B`. -/
theorem balanced_iff_card_retained_le :
    J.Balanced ↔ ∀ B : Finset U,
      Fintype.card U * Nat.card {e : E // ∀ j u, J.endpt e j = .inr u → u ∈ B} ≤
        Fintype.card E * B.card := by
  classical
  rw [balanced_iff_card_not_incident_compl_le]
  apply forall_congr'
  intro B
  have h (e : E) : (¬ J.Incident Bᶜ e) ↔ ∀ j u, J.endpt e j = .inr u → u ∈ B := by
    constructor
    · intro hn j u he
      by_contra hu
      exact hn ⟨j, u, Finset.mem_compl.mpr hu, he⟩
    · rintro hall ⟨j, u, hu, he⟩
      exact (Finset.mem_compl.mp hu) (hall j u he)
  rw [Nat.card_congr (Equiv.subtypeEquivRight h)]

/-- In particular, all labels lying entirely in a finite vertex set are controlled by the
number of *internal* vertices there. This applies to the vertex set of any subtree. -/
theorem card_edges_within_le (hbal : J.Balanced) (B : Finset (R ⊕ U)) :
    Fintype.card U * Nat.card {e : E // ∀ j, J.endpt e j ∈ B} ≤
      Fintype.card E * B.toRight.card := by
  classical
  refine (Nat.mul_le_mul_left _ ?_).trans ((balanced_iff_card_retained_le J).mp hbal B.toRight)
  simp only [Nat.card_eq_fintype_card]
  apply Fintype.card_subtype_mono
  intro e he j u hju
  exact Finset.mem_toRight.mpr (hju ▸ he j)

end Complement

end Erdos571.Pattern
