import FormalConjecturesUtil

/-!
# The classical Erdős–Rado sunflower bound

A family of distinct `n`-element sets with more than `(k - 1)^n * n!` members
contains a sunflower with exactly `k` members. This is the classical factorial
bound, not the open exponential sunflower conjecture.

The proof first works with finsets, using a maximal disjoint subfamily and a
small hitting set, and then passes to the standard set-family `IsSunflower`.
The set formulation explicitly assumes finiteness, including at rank zero.
-/

namespace SunflowerBound

variable {α : Type*}

/-- A maximal disjoint subfamily either contains `k` members, or its union is
a hitting set of size at most `(k - 1) * n`. -/
private theorem disjoint_or_small_cover [DecidableEq α]
    (F : Finset (Finset α)) {n k : ℕ} (hn : 0 < n)
    (hsize : ∀ A ∈ F, A.card = n) :
    (∃ D ⊆ F, D.card = k ∧ (D : Set (Finset α)).Pairwise Disjoint) ∨
      ∃ U : Finset α, U.card ≤ (k - 1) * n ∧
        ∀ A ∈ F, ∃ a ∈ U, a ∈ A := by
  classical
  let P : Finset (Finset (Finset α)) :=
    F.powerset.filter fun D => (D : Set (Finset α)).Pairwise Disjoint
  have hP : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨D, hD, hmax⟩ := P.exists_max_image Finset.card hP
  have hDF : D ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  have hdisj : (D : Set (Finset α)).Pairwise Disjoint := (Finset.mem_filter.mp hD).2
  by_cases hlarge : k ≤ D.card
  · obtain ⟨S, hSD, hScard⟩ := Finset.exists_subset_card_eq hlarge
    exact Or.inl ⟨S, hSD.trans hDF, hScard, Set.Pairwise.mono hSD hdisj⟩
  · refine Or.inr ⟨D.biUnion id, ?_, ?_⟩
    · calc
        (D.biUnion id).card ≤ D.card * n :=
          Finset.card_biUnion_le_card_mul D id n (fun A hA => (hsize A (hDF hA)).le)
        _ ≤ (k - 1) * n := Nat.mul_le_mul_right n (by omega)
    · intro A hAF
      by_contra hmiss
      push Not at hmiss
      have hAD : A ∉ D := by
        intro hAD
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by rw [hsize A hAF]; exact hn)
        exact hmiss a (Finset.mem_biUnion.mpr ⟨A, hAD, ha⟩) ha
      have hDA : ∀ B ∈ D, Disjoint A B := by
        intro B hBD
        apply Finset.disjoint_left.mpr
        intro a haA haB
        exact hmiss a (Finset.mem_biUnion.mpr ⟨B, hBD, haB⟩) haA
      have hIns : insert A D ∈ P := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · intro B hB
          rcases Finset.mem_insert.mp hB with rfl | hB
          · exact hAF
          · exact hDF hB
        · rw [Finset.coe_insert, Set.pairwise_insert]
          exact ⟨hdisj, fun B hB _ => ⟨hDA B hB, (hDA B hB).symm⟩⟩
      have hcontra := hmax (insert A D) hIns
      rw [Finset.card_insert_of_notMem hAD] at hcontra
      omega

/-- Pigeonhole counting for a hitting set; overlaps of the fibers are harmless. -/
private theorem exists_frequent_mem [DecidableEq α]
    (F : Finset (Finset α)) (U : Finset α) {m : ℕ}
    (hcover : ∀ A ∈ F, ∃ a ∈ U, a ∈ A)
    (hcard : U.card * m < F.card) :
    ∃ a ∈ U, m < (F.filter fun A => a ∈ A).card := by
  classical
  by_contra h
  push Not at h
  have hsub : F ⊆ U.biUnion (fun a => F.filter fun A => a ∈ A) := by
    intro A hA
    obtain ⟨a, haU, haA⟩ := hcover A hA
    exact Finset.mem_biUnion.mpr ⟨a, haU, Finset.mem_filter.mpr ⟨hA, haA⟩⟩
  have hle : F.card ≤ U.card * m :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul U _ m h)
  exact (Nat.not_le_of_lt hcard) hle

/-- The classical Erdős–Rado bound, in finset form. The kernel and all petals
are finsets, and the resulting subfamily has exactly `k` distinct members. -/
theorem exists_sunflower_finset [DecidableEq α] {n k : ℕ} (_hk : 2 ≤ k)
    (F : Finset (Finset α)) (hsize : ∀ A ∈ F, A.card = n)
    (hcard : (k - 1) ^ n * n.factorial < F.card) :
    ∃ S ⊆ F, S.card = k ∧
      ∃ K : Finset α, (S : Set (Finset α)).Pairwise (fun A B => A ∩ B = K) := by
  classical
  induction n generalizing F with
  | zero =>
      have hsub : F ⊆ {∅} := by
        intro A hA
        exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (hsize A hA))
      have hle : F.card ≤ 1 := by simpa using Finset.card_le_card hsub
      norm_num at hcard
      omega
  | succ n ih =>
      rcases disjoint_or_small_cover F (k := k) (Nat.succ_pos n) hsize with
        hdisj | ⟨U, hU, hcover⟩
      · obtain ⟨S, hSF, hScard, hpair⟩ := hdisj
        refine ⟨S, hSF, hScard, ∅, ?_⟩
        intro A hA B hB hne
        exact Finset.disjoint_iff_inter_eq_empty.mp (hpair hA hB hne)
      · have hbound : U.card * ((k - 1) ^ n * n.factorial) < F.card := by
          calc
            _ ≤ ((k - 1) * (n + 1)) * ((k - 1) ^ n * n.factorial) :=
              Nat.mul_le_mul_right _ hU
            _ = (k - 1) ^ (n + 1) * (n + 1).factorial := by
              rw [pow_succ, Nat.factorial_succ]
              ring
            _ < F.card := hcard
        obtain ⟨a, _haU, ha⟩ := exists_frequent_mem F U hcover hbound
        let G := F.filter fun A => a ∈ A
        let H := G.image fun A => A.erase a
        have hGmem : ∀ A ∈ G, a ∈ A := fun A hA => (Finset.mem_filter.mp hA).2
        have hHcard : H.card = G.card := by
          apply Finset.card_image_iff.mpr
          intro A hA B hB hAB
          exact Finset.erase_injOn' a (hGmem A hA) (hGmem B hB) hAB
        have hHsize : ∀ B ∈ H, B.card = n := by
          intro B hB
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
          rw [Finset.card_erase_of_mem (hGmem A hA), hsize A (Finset.mem_filter.mp hA).1]
          omega
        have hHnot : ∀ B ∈ H, a ∉ B := by
          intro B hB
          obtain ⟨A, _hA, rfl⟩ := Finset.mem_image.mp hB
          exact Finset.notMem_erase a A
        obtain ⟨T, hTH, hTcard, K, hK⟩ := ih H hHsize (by rw [hHcard]; exact ha)
        have hinj : Set.InjOn (fun B : Finset α => insert a B) (T : Set (Finset α)) := by
          intro B hB C hC hBC
          have he := congrArg (fun D : Finset α => D.erase a) hBC
          simpa only [Finset.erase_insert (hHnot B (hTH hB)),
            Finset.erase_insert (hHnot C (hTH hC))] using he
        refine ⟨T.image (fun B => insert a B), ?_, ?_, insert a K, ?_⟩
        · intro B hB
          obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (hTH hC)
          simpa only [Finset.insert_erase (hGmem A hA)] using (Finset.mem_filter.mp hA).1
        · rw [Finset.card_image_of_injOn hinj, hTcard]
        · intro B hB C hC hBC
          obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
          obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hC
          have hne : B' ≠ C' := fun h => hBC (congrArg (fun D : Finset α => insert a D) h)
          rw [← Finset.insert_inter_distrib, hK hB' hC' hne]

/-- The classical Erdős–Rado sunflower lemma for a finite family of finite sets.
The explicit finiteness of the members is essential when `n = 0`, because an
infinite set also has `Set.ncard = 0`. -/
theorem exists_sunflower {F : Set (Set α)} {n k : ℕ}
    (hF : F.Finite) (hfinite : ∀ A ∈ F, A.Finite)
    (hk : 2 ≤ k) (hsize : ∀ A ∈ F, A.ncard = n)
    (hcard : (k - 1) ^ n * n.factorial < F.ncard) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  classical
  let toFin : {A // A ∈ hF.toFinset} → Finset α :=
    fun A => (hfinite A.1 (hF.mem_toFinset.mp A.2)).toFinset
  have hcoe (A : {A // A ∈ hF.toFinset}) : (toFin A : Set α) = A.1 :=
    Set.Finite.coe_toFinset _
  have hinj : Function.Injective toFin := by
    intro A B h
    apply Subtype.ext
    exact (hcoe A).symm.trans
      ((congrArg (fun C : Finset α => (C : Set α)) h).trans (hcoe B))
  let G := hF.toFinset.attach.image toFin
  have hGcard : G.card = F.ncard := by
    change (hF.toFinset.attach.image toFin).card = F.ncard
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    exact (Set.ncard_eq_toFinset_card F hF).symm
  have hGF : ∀ A ∈ G, (A : Set α) ∈ F := by
    intro A hA
    obtain ⟨B, _hB, rfl⟩ := Finset.mem_image.mp hA
    rw [hcoe B]
    exact hF.mem_toFinset.mp B.2
  have hGsize : ∀ A ∈ G, A.card = n := by
    intro A hA
    simpa using hsize (A : Set α) (hGF A hA)
  obtain ⟨T, hTG, hTcard, K, hK⟩ :=
    exists_sunflower_finset hk G hGsize (by rw [hGcard]; exact hcard)
  refine ⟨(fun A : Finset α => (A : Set α)) '' (T : Set (Finset α)), ?_, ?_, ?_⟩
  · rintro A ⟨B, hB, rfl⟩
    exact hGF B (hTG hB)
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hTcard]
  · refine ⟨(K : Set α), ?_⟩
    rintro A ⟨A', hA', rfl⟩ B ⟨B', hB', rfl⟩ hne
    have hne' : A' ≠ B' := fun h => hne (congrArg (fun C : Finset α => (C : Set α)) h)
    simpa only [Finset.coe_inter] using
      congrArg (fun C : Finset α => (C : Set α)) (hK hA' hB' hne')

/-- For positive rank, all necessary finiteness hypotheses follow from the
`ncard` hypotheses. This is still the classical factorial bound. -/
theorem exists_sunflower_of_pos {F : Set (Set α)} {n k : ℕ}
    (hn : 0 < n) (hk : 2 ≤ k) (hsize : ∀ A ∈ F, A.ncard = n)
    (hcard : (k - 1) ^ n * n.factorial < F.ncard) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  apply exists_sunflower (Set.finite_of_ncard_pos ((Nat.zero_le _).trans_lt hcard))
    (fun A hA => Set.finite_of_ncard_pos (by rw [hsize A hA]; exact hn)) hk hsize hcard

end SunflowerBound
