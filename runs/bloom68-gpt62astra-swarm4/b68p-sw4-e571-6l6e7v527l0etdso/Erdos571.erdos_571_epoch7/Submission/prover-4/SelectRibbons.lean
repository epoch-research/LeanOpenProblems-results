import Submission.LightAPI
import Submission.HeavyPack

/-! # Selecting separated ribbons with common apices

We record conflicts only at *equal* internal positions: in a position-colored family,
any coincident vertices must have the same position. Each such position costs at most
`F ^ 2` paths, and coincidence of both ribbon endpoints costs at most `F` paths.
-/

namespace E571

variable {V : Type*}

private def ribbonConflict {k : ℕ} (p q : PFrame V (k+2)) : Prop :=
  (RBleft q = RBleft p ∧ RBright q = RBright p) ∨
    ∃ i : Fin (k+3), RBint i ∧ q i = p i

private theorem ribbonConflict_symm {k : ℕ} {p q : PFrame V (k+2)} :
    ribbonConflict p q → ribbonConflict q p := by
  rintro (⟨hl, hr⟩ | ⟨i, hi, he⟩)
  · exact Or.inl ⟨hl.symm, hr.symm⟩
  · exact Or.inr ⟨i, hi, he.symm⟩

open Classical in
/-- After fixing the apices, deleting them loses no information. -/
private theorem card_same_ribbon_ends_le {k F : ℕ} (hk : 0 < k)
    (T : Finset (PFrame V (k+2))) (h : FibBound k F T) {x y : V}
    (hT : ∀ p ∈ T, p 0 = x ∧ p (Fin.last (k+2)) = y) (p : PFrame V (k+2)) :
    (T.filter (fun q => RBleft q = RBleft p ∧ RBright q = RBright p)).card ≤ F := by
  classical
  let mid := @seg V (k+2) 1 k (by omega)
  calc
    _ ≤ (fib (T.image mid) (RBleft p) (RBright p)).card := by
      apply Finset.card_le_card_of_injOn mid
      · intro q hq
        obtain ⟨hqT, hl, hr⟩ := Finset.mem_filter.mp hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem mid hqT, hl, ?_⟩
        simpa [mid, seg, RBright, Nat.add_comm] using hr
      · intro q hq r hr he
        obtain ⟨hqx, hqy⟩ := hT q (Finset.mem_filter.mp hq).1
        obtain ⟨hrx, hry⟩ := hT r (Finset.mem_filter.mp hr).1
        funext i
        by_cases h0 : i.val = 0
        · have hi : i = 0 := Fin.ext h0
          rw [hi]
          exact hqx.trans hrx.symm
        by_cases hlast : i.val = k+2
        · have hi : i = Fin.last (k+2) := Fin.ext hlast
          rw [hi]
          exact hqy.trans hry.symm
        have hi : 1 + (i.val - 1) = i.val := by omega
        simpa [mid, seg, hi] using congrFun he ⟨i.val - 1, by omega⟩
    _ ≤ F := h 1 k hk le_rfl (by omega) _ _

open Classical in
/-- Union bound for the closed conflict neighborhood of one ribbon. -/
private theorem card_ribbonConflict_le {k F : ℕ} (hk : 0 < k)
    (T : Finset (PFrame V (k+2))) (h : FibBound k F T) {x y : V}
    (hT : ∀ p ∈ T, p 0 = x ∧ p (Fin.last (k+2)) = y) (p : PFrame V (k+2)) :
    (T.filter (ribbonConflict p)).card ≤ F + (k-1) * F^2 := by
  classical
  let E := T.filter (fun q => RBleft q = RBleft p ∧ RBright q = RBright p)
  let I := (Finset.univ : Finset (Fin (k+3))).filter RBint
  let U (i : Fin (k+3)) := T.filter (fun r => r i = p i)
  have hIcard : I.card ≤ k-1 := by
    calc
      _ ≤ (Finset.range (k-1)).card := by
        apply Finset.card_le_card_of_injOn (fun i : Fin (k+3) => i.val - 2)
        · intro i hi
          obtain ⟨hlo, hhi⟩ : RBint i := (Finset.mem_filter.mp hi).2
          apply Finset.mem_range.mpr
          change i.val - 2 < k - 1
          omega
        · intro i hi j hj he
          have hlo : 2 ≤ i.val := (Finset.mem_filter.mp hi).2.1
          have hlo' : 2 ≤ j.val := (Finset.mem_filter.mp hj).2.1
          change i.val - 2 = j.val - 2 at he
          apply Fin.ext
          omega
      _ = k-1 := Finset.card_range _
  have hU (i : Fin (k+3)) (hi : i ∈ I) : (U i).card ≤ F^2 := by
    obtain ⟨hlo, hhi⟩ : RBint i := (Finset.mem_filter.mp hi).2
    rw [pow_two]
    exact (card_paths_through_split_le T hT i.val (by omega) (p i)).trans
      (Nat.mul_le_mul (h 0 i.val (by omega) hhi (by omega) x (p i))
        (h i.val (k+2-i.val) (by omega) (by omega) (by omega) (p i) y))
  have hint : (I.biUnion U).card ≤ (k-1) * F^2 := calc
    _ ≤ ∑ i ∈ I, (U i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, F^2 := Finset.sum_le_sum hU
    _ = I.card * F^2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hIcard
  calc
    _ ≤ (E ∪ I.biUnion U).card := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hqT, he | ⟨i, hi, he⟩⟩ := Finset.mem_filter.mp hq
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqT, he⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, Finset.mem_filter.mpr ⟨hqT, he⟩⟩)
    _ ≤ E.card + (I.biUnion U).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (card_same_ribbon_ends_le hk T h hT p) hint

open Classical in
/-- If each closed neighborhood has size at most `K`, iteratively retaining a vertex
and removing its neighborhood yields a separated set paying a factor of at most `K`. -/
private theorem ribbon_greedy {α : Type*} (rel : α → α → Prop) (hrefl : ∀ a, rel a a)
    (hsym : ∀ {a b}, rel a b → rel b a) (K : ℕ) (A : Finset α)
    (hb : ∀ a ∈ A, (A.filter (rel a)).card ≤ K) :
    ∃ Q ⊆ A, (Q : Set α).Pairwise (fun a b => ¬rel a b) ∧ A.card ≤ K * Q.card := by
  classical
  induction A using Finset.strongInductionOn with | _ A ih
  rcases A.eq_empty_or_nonempty with hA | ⟨a, ha⟩
  · subst A
    exact ⟨∅, by simp, by simp, by simp⟩
  let B := A.filter (fun b => ¬rel a b)
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hclear {b : α} (hbB : b ∈ B) : ¬rel a b := (Finset.mem_filter.mp hbB).2
  have haB : a ∉ B := fun hbB => hclear hbB (hrefl a)
  have hproper := (Finset.ssubset_iff_of_subset hBA).mpr ⟨a, ha, haB⟩
  have hb' (b : α) (hbB : b ∈ B) : (B.filter (rel b)).card ≤ K :=
    (Finset.card_le_card (Finset.filter_subset_filter (rel b) hBA)).trans (hb b (hBA hbB))
  obtain ⟨Q, hQB, hpair, hsize⟩ := ih B hproper hb'
  refine ⟨insert a Q, Finset.insert_subset ha (hQB.trans hBA), ?_, ?_⟩
  · rw [Finset.coe_insert, Set.pairwise_insert]
    exact ⟨hpair, fun b hq _ => ⟨hclear (hQB hq), fun h => hclear (hQB hq) (hsym h)⟩⟩
  · have haQ : a ∉ Q := fun haQ => haB (hQB haQ)
    rw [Finset.card_insert_of_notMem haQ, Nat.mul_succ]
    have hsum : (A.filter (rel a)).card + B.card = A.card :=
      Finset.card_filter_add_card_filter_not (rel a)
    have := hb a ha
    omega

/-- One can retain a separating subfamily, at a loss of at most `(k+2)*(F+1)^2`.
This uses only the segment fiber bound, the prescribed position colors, and common apices. -/
theorem select_ribbons {V : Type*} [Fintype V] (k F : ℕ) (hk : 0 < k)
    (T : Finset (PFrame V (k+2))) (h : FibBound k F T) (c : V → Fin (k+3)) (x y : V)
    (ht : ∀ p ∈ T, PosColored c p ∧ p 0 = x ∧ p (Fin.last (k+2)) = y) :
    ∃ Q ⊆ T, Separating Q ∧ T.card ≤ ((k+2)*(F+1)^2)*Q.card := by
  classical
  obtain ⟨Q, hQT, hpair, hsize⟩ := ribbon_greedy ribbonConflict (fun _ => Or.inl ⟨rfl, rfl⟩)
    ribbonConflict_symm (F + (k-1)*F^2) T
    (fun p _ => card_ribbonConflict_le hk T h (fun r hr => (ht r hr).2) p)
  refine ⟨Q, hQT, ⟨?_, ?_⟩, hsize.trans (Nat.mul_le_mul_right _ ?_)⟩
  · intro p hp r hr hl hr'
    by_contra hne
    exact hpair hr hp (Ne.symm hne) (Or.inl ⟨hl, hr'⟩)
  · intro p hp r hr hne i j hi _ he
    have hij : i = j := ((ht p (hQT hp)).1 i).symm.trans
      ((congrArg c he).trans ((ht r (hQT hr)).1 j))
    subst j
    exact hpair hr hp (Ne.symm hne) (Or.inr ⟨i, hi, he⟩)
  · calc
      F + (k-1)*F^2 ≤ (F+1)^2 + (k+1)*(F+1)^2 := by
        apply Nat.add_le_add
        · nlinarith
        · exact Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (k+2)*(F+1)^2 := by ring

end E571
