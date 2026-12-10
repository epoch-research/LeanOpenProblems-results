import FormalConjecturesUtil

/-!
# The classical finite sunflower bound

A self-contained proof of the classical factorial bound, by induction on the
common cardinality of the members of a finite family. The induction uses a
maximum-cardinality pairwise-disjoint subfamily and a large point link.

This is only the classical factorial bound. It is not an exponential bound in
the uniformity and does not prove the exponential sunflower conjecture.
-/

namespace SunflowerBound

variable {α : Type*}

section Finsets

variable [DecidableEq α]

/-- A maximal disjoint subfamily meets every nonempty member of the family. -/
private theorem exists_maximal_disjoint (F : Finset (Finset α)) :
    ∃ G : Finset (Finset α), G ⊆ F ∧
      (G : Set (Finset α)).Pairwise Disjoint ∧
      ∀ A ∈ F, A.Nonempty → ∃ x ∈ A, x ∈ G.biUnion id := by
  classical
  let D : Finset (Finset (Finset α)) :=
    F.powerset.filter (fun G : Finset (Finset α) => (G : Set (Finset α)).Pairwise Disjoint)
  have hD : D.Nonempty := ⟨∅, by simp [D]⟩
  obtain ⟨G, hGD, hmax⟩ := D.exists_max_image Finset.card hD
  have hGF : G ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hGD).1
  have hdis : (G : Set (Finset α)).Pairwise Disjoint :=
    (Finset.mem_filter.mp hGD).2
  refine ⟨G, hGF, hdis, ?_⟩
  intro A hAF hA
  by_contra! hmiss
  have hAGdis : ∀ B ∈ G, Disjoint A B := by
    intro B hBG
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    exact hmiss x hxA (Finset.mem_biUnion.mpr ⟨B, hBG, hxB⟩)
  have hAG : A ∉ G := by
    intro hAG
    obtain ⟨x, hx⟩ := hA
    exact Finset.disjoint_left.mp (hAGdis A hAG) hx hx
  have hinD : insert A G ∈ D := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hAF hGF), ?_⟩
    rw [Finset.coe_insert]
    exact hdis.insert (fun B hBG _ => ⟨hAGdis B hBG, (hAGdis B hBG).symm⟩)
  have hc := hmax (insert A G) hinD
  rw [Finset.card_insert_of_notMem hAG] at hc
  omega

/-- The finset form of the classical sunflower lemma, including all `n, k : ℕ`.

The kernel is itself a finset; this is translated to `IsSunflower` below. -/
theorem finset_factorial_bound (n k : ℕ) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, A.card = n)
    (hlarge : Nat.factorial n * (k - 1) ^ n < F.card) :
    ∃ S : Finset (Finset α), S ⊆ F ∧ S.card = k ∧
      ∃ C : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = C := by
  classical
  induction n generalizing F with
  | zero =>
      have hsub : F ⊆ {∅} := by
        intro A hA
        simpa only [Finset.mem_singleton, Finset.card_eq_zero] using hF A hA
      have hcard : F.card ≤ 1 := by
        simpa only [Finset.card_singleton] using Finset.card_le_card hsub
      simp only [Nat.factorial_zero, pow_zero, mul_one] at hlarge
      omega
  | succ n ih =>
      obtain ⟨G, hGF, hdis, hhit⟩ := exists_maximal_disjoint F
      by_cases hk : k ≤ G.card
      · obtain ⟨S, hSG, hSk⟩ := Finset.exists_subset_card_eq hk
        refine ⟨S, hSG.trans hGF, hSk, ∅, ?_⟩
        intro A hA B hB hne
        exact Finset.disjoint_iff_inter_eq_empty.mp (hdis (hSG hA) (hSG hB) hne)
      · have hGcard : G.card ≤ k - 1 := by omega
        let U := G.biUnion id
        have hUcard : U.card ≤ (n + 1) * (k - 1) := by
          calc
            U.card ≤ G.card * (n + 1) :=
              Finset.card_biUnion_le_card_mul G id (n + 1)
                (fun A hA => (hF A (hGF hA)).le)
            _ ≤ (k - 1) * (n + 1) := Nat.mul_le_mul_right _ hGcard
            _ = (n + 1) * (k - 1) := Nat.mul_comm _ _
        have hcover : F ⊆ U.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
          intro A hA
          have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hF A hA]; omega)
          obtain ⟨x, hxA, hxU⟩ := hhit A hA hAne
          exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
        have hpoint : ∃ x ∈ U,
            Nat.factorial n * (k - 1) ^ n < (F.filter (fun A => x ∈ A)).card := by
          by_contra! hsmall
          have hbound : F.card ≤ Nat.factorial (n + 1) * (k - 1) ^ (n + 1) := by
            calc
              F.card ≤ (U.biUnion (fun x => F.filter (fun A => x ∈ A))).card :=
                Finset.card_le_card hcover
              _ ≤ U.card * (Nat.factorial n * (k - 1) ^ n) :=
                Finset.card_biUnion_le_card_mul U _ _ hsmall
              _ ≤ ((n + 1) * (k - 1)) * (Nat.factorial n * (k - 1) ^ n) :=
                Nat.mul_le_mul_right _ hUcard
              _ = Nat.factorial (n + 1) * (k - 1) ^ (n + 1) := by
                rw [Nat.factorial_succ, pow_succ]
                ring
          exact (not_le_of_gt hlarge) hbound
        obtain ⟨x, _hxU, hxlarge⟩ := hpoint
        let L := F.filter (fun A => x ∈ A)
        let E := L.image (fun A => A.erase x)
        have hxL : ∀ A ∈ L, x ∈ A := fun A hA => (Finset.mem_filter.mp hA).2
        have hEcard : E.card = L.card := by
          apply Finset.card_image_iff.mpr
          intro A hA B hB hAB
          calc
            A = insert x (A.erase x) := (Finset.insert_erase (hxL A hA)).symm
            _ = insert x (B.erase x) := congrArg (insert x) hAB
            _ = B := Finset.insert_erase (hxL B hB)
        have hEn : ∀ A ∈ E, A.card = n := by
          intro A hA
          obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
          rw [Finset.card_erase_of_mem (hxL B hB), hF B (Finset.mem_filter.mp hB).1]
          exact Nat.add_sub_cancel n 1
        have hElarge : Nat.factorial n * (k - 1) ^ n < E.card := by
          rw [hEcard]
          exact hxlarge
        obtain ⟨S, hSE, hSk, C, hSC⟩ := ih E hEn hElarge
        let T := S.image (insert x)
        have hxS : ∀ A ∈ S, x ∉ A := by
          intro A hA
          obtain ⟨B, _hB, rfl⟩ := Finset.mem_image.mp (hSE hA)
          exact Finset.notMem_erase x B
        have hTF : T ⊆ F := by
          intro A hA
          obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨D, hD, hDB⟩ := Finset.mem_image.mp (hSE hB)
          rw [← hDB, Finset.insert_erase (hxL D hD)]
          exact (Finset.mem_filter.mp hD).1
        have hTk : T.card = k := by
          calc
            T.card = S.card := by
              apply Finset.card_image_iff.mpr
              intro A hA B hB hAB
              have he := congrArg (fun D : Finset α => D.erase x) hAB
              simpa only [Finset.erase_insert (hxS A hA),
                Finset.erase_insert (hxS B hB)] using he
            _ = k := hSk
        refine ⟨T, hTF, hTk, insert x C, ?_⟩
        intro A hA B hB hne
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
        have hab : a ≠ b := fun hab => hne (congrArg (insert x) hab)
        rw [← Finset.insert_inter_distrib, hSC a ha b hb hab]

end Finsets

/-- **Classical finite sunflower lemma (factorial bound).**

No positivity assumptions on `n` or `k` are required. The family and all its
members are finite; the resulting sunflower has exactly `k` distinct members. -/
theorem factorial_bound {n k : ℕ} {F : Set (Set α)} (hF : F.Finite)
    (huniform : ∀ A ∈ F, A.Finite ∧ A.ncard = n)
    (hlarge : Nat.factorial n * (k - 1) ^ n < F.ncard) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  classical
  let : Fintype F := hF.fintype
  let e : F → Finset α := fun A => (huniform A A.property).1.toFinset
  have he : Function.Injective e := by
    intro A B hAB
    apply Subtype.ext
    have hcoe := congrArg (fun A : Finset α => (A : Set α)) hAB
    simpa only [e, Set.Finite.coe_toFinset] using hcoe
  let f := Finset.univ.image e
  have hfcard : f.card = F.ncard := by
    rw [Finset.card_image_of_injective _ he, Finset.card_univ, Set.fintypeCard_eq_ncard]
  have hfn : ∀ A ∈ f, A.card = n := by
    intro A hA
    obtain ⟨B, _hB, rfl⟩ := Finset.mem_image.mp hA
    change (huniform (B : Set α) B.property).1.toFinset.card = n
    rw [← Set.ncard_eq_toFinset_card (B : Set α) (huniform B B.property).1]
    exact (huniform B B.property).2
  obtain ⟨G, hGf, hGk, C, hC⟩ :=
    finset_factorial_bound n k f hfn (by rw [hfcard]; exact hlarge)
  let S : Set (Set α) := (fun A : Finset α => (A : Set α)) '' (G : Set (Finset α))
  refine ⟨S, ?_, ?_, ?_⟩
  · rintro A ⟨B, hBG, rfl⟩
    obtain ⟨D, _hD, rfl⟩ := Finset.mem_image.mp (hGf hBG)
    simpa only [e, Set.Finite.coe_toFinset] using D.property
  · change ((fun A : Finset α => (A : Set α)) '' (G : Set (Finset α))).ncard = k
    rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hGk]
  · refine ⟨(C : Set α), ?_⟩
    rintro A ⟨a, ha, rfl⟩ B ⟨b, hb, rfl⟩ hab
    have hab' : a ≠ b := fun h => hab (congrArg (fun A : Finset α => (A : Set α)) h)
    change (a : Set α) ∩ (b : Set α) = (C : Set α)
    rw [← Finset.coe_inter, hC a ha b hb hab']

/- ## Small numbers of petals -/

/-- The empty subfamily is a sunflower with zero petals. -/
theorem exists_sunflower_zero (F : Set (Set α)) :
    ∃ S ⊆ F, S.ncard = 0 ∧ IsSunflower S :=
  ⟨∅, Set.empty_subset F, Set.ncard_empty _, isSunflower_empty⟩

/-- Every nonempty family contains a one-petal sunflower. -/
theorem exists_sunflower_one {F : Set (Set α)} (hF : F.Nonempty) :
    ∃ S ⊆ F, S.ncard = 1 ∧ IsSunflower S := by
  obtain ⟨A, hA⟩ := hF
  exact ⟨{A}, Set.singleton_subset_iff.mpr hA, Set.ncard_singleton A,
    isSunflower_singleton A⟩

/-- Two sets always form a sunflower, with their intersection as kernel. -/
theorem isSunflower_pair (A B : Set α) : IsSunflower {A, B} := by
  refine ⟨A ∩ B, ?_⟩
  exact Set.pairwise_pair.mpr (fun _ => ⟨rfl, Set.inter_comm _ _⟩)

/-- A family of cardinality at least two contains a two-petal sunflower. -/
theorem exists_sunflower_two {F : Set (Set α)} (hF : 2 ≤ F.ncard) :
    ∃ S ⊆ F, S.ncard = 2 ∧ IsSunflower S := by
  obtain ⟨S, hSF, hS2⟩ := Set.exists_subset_card_eq hF
  refine ⟨S, hSF, hS2, ?_⟩
  obtain ⟨A, B, _hAB, rfl⟩ := Set.ncard_eq_two.mp hS2
  exact isSunflower_pair A B


end SunflowerBound
