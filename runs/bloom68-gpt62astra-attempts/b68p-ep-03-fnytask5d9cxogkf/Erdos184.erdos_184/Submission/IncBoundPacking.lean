import Submission.IncBoundBalance

/-! Greedy injection of a whole template when each key has a full list of row labels.
If none fits, each remaining template can be charged to a scarce key. The difference
between supply and demand at each key is invariant throughout. -/
namespace EG.IncTools
open Finset
variable {W A V : Type*} [DecidableEq W] [DecidableEq A] [DecidableEq V]

private theorem distinct_choices (dflt : W) (D : Finset A) (P : A → Finset W)
    (h : ∀ i ∈ D, D.card ≤ (P i).card) :
    ∃ f : A → W, (∀ i ∈ D, f i ∈ P i) ∧ Set.InjOn f D := by
  induction D using Finset.induction_on with
  | empty => exact ⟨fun _ => dflt,by simp,by simp⟩
  | @insert i D hi ih =>
    rw [card_insert_of_notMem hi] at h
    obtain ⟨f,hf,hinj⟩ := ih (fun j hj => Nat.le_succ_of_le (le_refl _) |>.trans (h j (mem_insert_of_mem hj)))
    obtain ⟨v,hv,hnew⟩ := exists_mem_notMem_of_card_lt_card (s := D.image f) (t := P i)
      (lt_of_le_of_lt card_image_le (lt_of_lt_of_le (Nat.lt_succ_self _) (h i (mem_insert_self ..))))
    let g := fun j => if j = i then v else f j
    have hg (j : A) (hj : j ∈ D) : g j = f j := by have hn : j ≠ i := fun he => hi (he ▸ hj); simp [g,hn]
    refine ⟨g,?_,?_⟩
    · rintro j hj; rcases mem_insert.mp hj with rfl | hD
      · simpa [g] using hv
      · rw [hg j hD]; exact hf j hD
    · intro j hj k hk he
      by_cases hji : j = i
      · subst j
        by_contra hn
        have hkD := (mem_insert.mp hk).resolve_left (Ne.symm hn)
        rw [hg _ hkD] at he; simp [g] at he
        exact hnew (mem_image.mpr ⟨_,hkD,he.symm⟩)
      have hjD := (mem_insert.mp hj).resolve_left hji
      by_cases hki : k = i
      · subst k; rw [hg _ hjD] at he; simp [g] at he
        exact (hnew (mem_image.mpr ⟨_,hjD,he⟩)).elim
      have hkD := (mem_insert.mp hk).resolve_left hki
      exact hinj hjD hkD (by simpa [hg _ hjD,hg _ hkD] using he)

/-- Physical edge set represented by the remaining labelled turns. -/
def turnPool (edges : A → W → Ed V) (Q : Finset A) (P : A → Finset W) : Ed V :=
  Q.biUnion (fun i => (P i).biUnion (edges i))

/-- Sum of the absolute discrepancies between the number of physical turns and
number of outstanding slots of the same type. -/
def errorSum (Q : Finset A) (P : A → Finset W) (T : Finset W) (D : W → Finset A) : ℕ :=
  ∑ i ∈ Q, ((↑(P i).card : ℤ) - occ T D i).natAbs

omit [DecidableEq W] [DecidableEq A] in
private theorem pool_card (edges : A → W → Ed V) (Q : Finset A) (P : A → Finset W)
    (he : ∀ i ∈ Q, ∀ v ∈ P i, (edges i v).card ≤ 2) :
    (turnPool edges Q P).card ≤ 2*∑ i ∈ Q, (P i).card := by
  apply card_biUnion_le.trans
  rw [mul_sum]; apply sum_le_sum; intro i hi
  exact card_biUnion_le.trans ((sum_le_sum (fun v hv => he i hi v hv)).trans_eq (by simp [Nat.mul_comm]))

private theorem scarce_card (Q : Finset A) (P : A → Finset W) (T : Finset W) (D : W → Finset A)
    (K : ℕ) (hQ : ∀ w ∈ T, D w ⊆ Q) (hD : ∀ w ∈ T, (D w).card ≤ K)
    (hbad : ∀ w ∈ T, ∃ i ∈ D w, (P i).card < K) :
    (∑ i ∈ Q, (P i).card) ≤ K*(K*Q.card) + (K+1)*errorSum Q P T D := by
  let d := fun i => ((↑(P i).card : ℤ) - occ T D i).natAbs
  have hab (i : A) : (P i).card ≤ occ T D i + d i ∧ occ T D i ≤ (P i).card + d i := by
    have h₁ := le_abs_self ((↑(P i).card : ℤ) - occ T D i)
    have h₂ := neg_le_abs ((↑(P i).card : ℤ) - occ T D i)
    simp only [← Int.natCast_natAbs] at h₁ h₂
    dsimp [d]; omega
  let B := Q.filter (fun i => (P i).card < K)
  have ht : T ⊆ B.biUnion (fun i => T.filter (fun w => i ∈ D w)) := by
    intro w hw; obtain ⟨i,hi,hpoor⟩ := hbad w hw
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hQ w hw hi,hpoor⟩,mem_filter.mpr ⟨hw,hi⟩⟩
  have hT : T.card ≤ K*Q.card + errorSum Q P T D := calc
    _ ≤ ∑ i ∈ B, occ T D i := (card_le_card ht).trans card_biUnion_le
    _ ≤ ∑ i ∈ B, (K+d i) := sum_le_sum (fun i hi => (hab i).2.trans (Nat.add_le_add_right (le_of_lt (mem_filter.mp hi).2) _))
    _ ≤ ∑ i ∈ Q, (K+d i) := sum_le_sum_of_subset (filter_subset ..)
    _ = _ := by simp [errorSum,d,sum_add_distrib,Nat.mul_comm]
  have hsum : ∑ i ∈ Q, occ T D i ≤ K*T.card := by
    simp only [occ,card_filter]; rw [sum_comm]
    calc
      _ ≤ ∑ _w ∈ T, K := sum_le_sum (fun w hw => by
        rw [← card_filter]; exact (card_le_card (show Q.filter (· ∈ D w) ⊆ D w from fun _ h => (mem_filter.mp h).2)).trans (hD w hw))
      _ = _ := by simp [Nat.mul_comm]
  calc
    _ ≤ ∑ i ∈ Q, (occ T D i+d i) := sum_le_sum (fun i _ => (hab i).1)
    _ = (∑ i ∈ Q, occ T D i) + errorSum Q P T D := sum_add_distrib
    _ ≤ K*(K*Q.card+errorSum Q P T D) + errorSum Q P T D := Nat.add_le_add_right (hsum.trans (Nat.mul_le_mul_left K hT)) _
    _ = _ := by ring

/-- A black-box physical turn packing statement: only the two-edge capacity, pairwise
edge disjointness, and a closing rule for injectively labelled lists are required. -/
theorem pack_templates (Q : Finset A) (D : W → Finset A) (edges : A → W → Ed V) (K : ℕ)
    (T : Finset W) (P : A → Finset W) (hQ : ∀ w ∈ T, D w ⊆ Q) (hK : ∀ w ∈ T, (D w).card ≤ K)
    (he : ∀ i ∈ Q, ∀ v ∈ P i, (edges i v).card ≤ 2)
    (hsep : ∀ i ∈ Q, ∀ v ∈ P i, ∀ j ∈ Q, ∀ u ∈ P j, i ≠ j ∨ v ≠ u → Disjoint (edges i v) (edges j u))
    (close : ∀ w ∈ T, ∀ f : A → W, (∀ i ∈ D w, f i ∈ P i) → Set.InjOn f (D w) →
      Pay ((D w).biUnion (fun i => edges i (f i))) 1) :
    Pay (turnPool edges Q P) (T.card + 2*(K*(K*Q.card) + (K+1)*errorSum Q P T D)) := by
  classical
  induction T using Finset.strongInductionOn generalizing P with
  | _ T ih =>
    by_cases hgood : ∃ w ∈ T, ∀ i ∈ D w, K ≤ (P i).card
    · obtain ⟨w,hw,hgood⟩ := hgood
      obtain ⟨f,hf,hinj⟩ := distinct_choices w (D w) P (fun i hi => (hK w hw).trans (hgood i hi))
      let P' := fun i => if i ∈ D w then (P i).erase (f i) else P i
      have hP' (i : A) : P' i ⊆ P i := by dsimp [P']; split; exact erase_subset ..; rfl
      have hneq (i : A) (hi : i ∈ D w) {u : W} (hu : u ∈ P' i) : u ≠ f i :=
        (mem_erase.mp (by simpa [P',hi] using hu : u ∈ (P i).erase (f i))).1
      have hop := ih (T.erase w) (erase_ssubset hw) P' (fun u hu => hQ u (mem_erase.mp hu).2)
        (fun u hu => hK u (mem_erase.mp hu).2) (fun i hi v hv => he i hi v (hP' i hv))
        (fun i hi v hv j hj u hu => hsep i hi v (hP' i hv) j hj u (hP' j hu))
        (fun u hu g hg hinj => close u (mem_erase.mp hu).2 g (fun i hi => hP' i (hg i hi)) hinj)
      let G := (D w).biUnion (fun i => edges i (f i))
      have hs : Disjoint G (turnPool edges Q P') := by
        rw [Finset.disjoint_left]; intro e he₁ he₂
        obtain ⟨i,hi,hei⟩ := mem_biUnion.mp he₁
        obtain ⟨j,hj,he₂⟩ := mem_biUnion.mp he₂
        obtain ⟨u,hu,heu⟩ := mem_biUnion.mp he₂
        have hd : i ≠ j ∨ f i ≠ u := by by_cases h : i = j; subst j; exact .inr (hneq _ hi hu).symm; exact .inl h
        exact Finset.disjoint_left.mp (hsep _ (hQ w hw hi) _ (hf i hi) _ hj _ (hP' _ hu) hd) hei heu
      have hun : G ∪ turnPool edges Q P' = turnPool edges Q P := by
        ext e; constructor
        · intro hm; rcases mem_union.mp hm with h | h
          · obtain ⟨i,hi,he⟩ := mem_biUnion.mp h
            exact mem_biUnion.mpr ⟨i,hQ w hw hi,mem_biUnion.mpr ⟨_,hf i hi,he⟩⟩
          · obtain ⟨i,hi,h⟩ := mem_biUnion.mp h; obtain ⟨u,hu,he⟩ := mem_biUnion.mp h
            exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨u,hP' i hu,he⟩⟩
        · intro hm; obtain ⟨i,hi,h⟩ := mem_biUnion.mp hm; obtain ⟨u,hu,he⟩ := mem_biUnion.mp h
          by_cases hh : i ∈ D w ∧ u = f i
          · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hh.1,hh.2 ▸ he⟩)
          · have hu' : u ∈ P' i := by by_cases hi : i ∈ D w <;> simp_all [P']
            exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨u,hu',he⟩⟩)
      have herr : errorSum Q P' (T.erase w) D = errorSum Q P T D := by
        apply sum_congr rfl; intro i hi
        have ha := occ_insert (notMem_erase w T) D i
        rw [insert_erase hw] at ha
        by_cases hiw : i ∈ D w
        · simp only [hiw,ite_true] at ha
          have hpa := card_erase_add_one (hf i hiw)
          simp only [P',hiw,ite_true]; congr 1; omega
        · simp only [hiw,ite_false,add_zero] at ha; simp [P',hiw,ha]
      have hcost := card_erase_add_one hw
      rw [herr] at hop
      exact hun ▸ ((close w hw f hf hinj).add hop hs).mono (by omega)
    · push Not at hgood
      exact (Pay.singles _).mono ((pool_card edges Q P he).trans
        ((Nat.mul_le_mul_left 2 (scarce_card Q P T D K hQ hK hgood)).trans (Nat.le_add_left ..)))

end EG.IncTools
