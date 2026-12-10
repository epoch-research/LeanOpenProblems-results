import FormalConjecturesUtil

/-!
# A finite sunflower bound

The classical Erdős–Rado factorial bound for finite uniform set families.
This is a finite combinatorial bound, not an exponential bound in the rank.
-/

namespace SunflowerBound

variable {α : Type*}

private theorem exists_maximal_disjoint [DecidableEq α] (F : Finset (Finset α)) :
    ∃ G ⊆ F, (G : Set (Finset α)).Pairwise Disjoint ∧
      ∀ A ∈ F, A.Nonempty → ∃ x ∈ A, x ∈ G.biUnion id := by
  classical
  let P : Finset (Finset (Finset α)) := F.powerset.filter fun G => (G : Set (Finset α)).Pairwise Disjoint
  have hP : P.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [P]
  obtain ⟨G, hGP, hmax⟩ := P.exists_max_image Finset.card hP
  have hGF : G ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hGP).1
  have hpair : (G : Set (Finset α)).Pairwise Disjoint := (Finset.mem_filter.mp hGP).2
  refine ⟨G, hGF, hpair, ?_⟩
  intro A hAF hA
  by_contra hmiss
  have hd : ∀ B ∈ G, Disjoint A B := by
    intro B hB
    refine Finset.disjoint_left.mpr ?_
    intro x hxA hxB
    exact hmiss ⟨x, hxA, Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩⟩
  have hnot : A ∉ G := by
    intro hAG
    obtain ⟨x, hx⟩ := hA
    exact Finset.disjoint_left.mp (hd A hAG) hx hx
  have hpair' : (↑(insert A G) : Set (Finset α)).Pairwise Disjoint := by
    rw [Finset.coe_insert]
    exact hpair.insert fun B hB _ => ⟨hd B hB, (hd B hB).symm⟩
  have hGP' : insert A G ∈ P :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hAF, hGF⟩), hpair'⟩
  have hc := hmax (insert A G) hGP'
  simp [hnot] at hc

private theorem exists_large_degree [DecidableEq α]
    (F : Finset (Finset α)) (U : Finset α) (b : ℕ)
    (hcover : ∀ A ∈ F, ∃ x ∈ A, x ∈ U)
    (hcard : U.card * b < F.card) :
    ∃ x ∈ U, b < (F.filter fun A => x ∈ A).card := by
  classical
  by_contra h
  push Not at h
  have hsub : F ⊆ U.biUnion (fun x => F.filter fun A => x ∈ A) := by
    intro A hA
    obtain ⟨x, hxA, hxU⟩ := hcover A hA
    exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
  have hc : F.card ≤ U.card * b :=
    (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le_card_mul U (fun x => F.filter fun A => x ∈ A) b h)
  exact (Nat.not_lt_of_ge hc) hcard

/-- The factorial bound, expressed using finite sets and a finite kernel. -/
theorem exists_finset_sunflower [DecidableEq α] (n k : ℕ) (F : Finset (Finset α))
    (huniform : ∀ A ∈ F, A.card = n)
    (hcard : n.factorial * (k - 1) ^ n < F.card) :
    ∃ S ⊆ F, S.card = k ∧ ∃ K : Finset α,
      (S : Set (Finset α)).Pairwise (fun A B => A ∩ B = K) := by
  classical
  by_cases hk0 : k = 0
  · subst k
    refine ⟨∅, Finset.empty_subset F, by simp, ∅, ?_⟩
    simp
  by_cases hk1 : k = 1
  · subst k
    obtain ⟨A, hA⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
    refine ⟨{A}, Finset.singleton_subset_iff.mpr hA, by simp, ∅, ?_⟩
    simp
  induction n generalizing F with
  | zero =>
      have hsmall : F.card ≤ 1 := by
        calc
          F.card ≤ ({∅} : Finset (Finset α)).card := by
            apply Finset.card_le_card
            intro A hA
            simpa using huniform A hA
          _ = 1 := by simp
      simp only [Nat.factorial_zero, pow_zero, mul_one] at hcard
      omega
  | succ n ih =>
      obtain ⟨G, hGF, hGpair, hcover⟩ := exists_maximal_disjoint F
      by_cases hkG : k ≤ G.card
      · obtain ⟨S, hSG, hSk⟩ := Finset.exists_subset_card_eq hkG
        refine ⟨S, hSG.trans hGF, hSk, ∅, ?_⟩
        intro A hA B hB hne
        exact Finset.disjoint_iff_inter_eq_empty.mp (hGpair (hSG hA) (hSG hB) hne)
      have hGcard : G.card ≤ k - 1 := by omega
      let U := G.biUnion id
      have hUcard : U.card ≤ (k - 1) * (n + 1) := by
        calc
          U.card ≤ G.card * (n + 1) :=
            Finset.card_biUnion_le_card_mul G id (n + 1)
              (fun A hA => (huniform A (hGF hA)).le)
          _ ≤ (k - 1) * (n + 1) := Nat.mul_le_mul_right _ hGcard
      have hlarge : U.card * (n.factorial * (k - 1) ^ n) < F.card := by
        calc
          U.card * (n.factorial * (k - 1) ^ n) ≤
              ((k - 1) * (n + 1)) * (n.factorial * (k - 1) ^ n) :=
            Nat.mul_le_mul_right _ hUcard
          _ = (n + 1).factorial * (k - 1) ^ (n + 1) := by
            rw [Nat.factorial_succ, pow_succ]
            ring
          _ < F.card := hcard
      obtain ⟨x, _, hxcard⟩ := exists_large_degree F U (n.factorial * (k - 1) ^ n)
        (fun A hA => hcover A hA (Finset.card_pos.mp (by rw [huniform A hA]; omega)))
        hlarge
      let H := F.filter fun A => x ∈ A
      let L := H.image fun A => A.erase x
      have hxin : ∀ A ∈ H, x ∈ A := fun A hA => (Finset.mem_filter.mp hA).2
      have hLcard : L.card = H.card := by
        apply Finset.card_image_of_injOn
        intro A hA B hB h
        calc
          A = insert x (A.erase x) := (Finset.insert_erase (hxin A hA)).symm
          _ = insert x (B.erase x) := congrArg (insert x) h
          _ = B := Finset.insert_erase (hxin B hB)
      have hLuniform : ∀ A ∈ L, A.card = n := by
        intro A hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        rw [Finset.card_erase_of_mem (hxin B hB),
          huniform B (Finset.mem_filter.mp hB).1]
        omega
      have hnotin : ∀ A ∈ L, x ∉ A := by
        intro A hA
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA
        exact Finset.notMem_erase x B
      have hLlarge : n.factorial * (k - 1) ^ n < L.card := by
        rw [hLcard]
        exact hxcard
      obtain ⟨T, hTL, hTk, K, hTpair⟩ := ih L hLuniform hLlarge
      refine ⟨T.image (insert x), ?_, ?_, insert x K, ?_⟩
      · intro A hA
        obtain ⟨B, hBT, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨C, hCH, hCB⟩ := Finset.mem_image.mp (hTL hBT)
        rw [← hCB, Finset.insert_erase (hxin C hCH)]
        exact (Finset.mem_filter.mp hCH).1
      · rw [Finset.card_image_of_injOn, hTk]
        intro A hA B hB h
        have he := congrArg (fun C : Finset α => C.erase x) h
        simpa only [Finset.erase_insert (hnotin A (hTL hA)),
          Finset.erase_insert (hnotin B (hTL hB))] using he
      · intro A hA B hB hne
        obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
        have hne' : A' ≠ B' := fun h => hne (congrArg (insert x) h)
        calc
          insert x A' ∩ insert x B' = insert x (A' ∩ B') := by
            ext y
            simp only [Finset.mem_inter, Finset.mem_insert]
            tauto
          _ = insert x K := by rw [hTpair hA' hB' hne']

/-- A finset formulation using the existing set-family predicate `IsSunflower`. -/
theorem exists_sunflower_finset (n k : ℕ) (F : Finset (Finset α))
    (huniform : ∀ A ∈ F, A.card = n)
    (hcard : n.factorial * (k - 1) ^ n + 1 ≤ F.card) :
    ∃ S ⊆ F, S.card = k ∧
      IsSunflower ((fun A : Finset α => (A : Set α)) '' (S : Set (Finset α))) := by
  classical
  obtain ⟨S, hSF, hSk, K, hpair⟩ :=
    exists_finset_sunflower n k F huniform (by omega)
  refine ⟨S, hSF, hSk, (K : Set α), ?_⟩
  intro A hA B hB hne
  obtain ⟨A', hA', rfl⟩ := hA
  obtain ⟨B', hB', rfl⟩ := hB
  have hne' : A' ≠ B' := fun h => hne (congrArg (fun C : Finset α => (C : Set α)) h)
  rw [← Finset.coe_inter, hpair hA' hB' hne']

/-- **The finite sunflower lemma (Erdős–Rado bound).** A finite family of finite
`n`-element sets with at least `n! * (k - 1)^n + 1` members contains a
`k`-member sunflower. The ambient type is arbitrary, and `n` and `k` may be zero. -/
theorem exists_sunflower (n k : ℕ) (F : Set (Set α))
    (hF : F.Finite) (hfinite : ∀ A ∈ F, A.Finite)
    (huniform : ∀ A ∈ F, A.ncard = n)
    (hcard : n.factorial * (k - 1) ^ n + 1 ≤ F.ncard) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  classical
  let : Fintype F := hF.fintype
  let g : F → Finset α := fun A => (hfinite A.1 A.2).toFinset
  have hg : ∀ A : F, (g A : Set α) = A.1 := fun A => Set.Finite.coe_toFinset _
  have hginj : Function.Injective g := by
    intro A B h
    apply Subtype.ext
    rw [← hg A, ← hg B, h]
  let H : Finset (Finset α) := Finset.univ.image g
  have hHcard : H.card = F.ncard := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Set.fintypeCard_eq_ncard]
  have hHmem : ∀ A ∈ H, (A : Set α) ∈ F := by
    intro A hA
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA
    rw [hg B]
    exact B.2
  have hHuniform : ∀ A ∈ H, A.card = n := by
    intro A hA
    rw [← Set.ncard_coe_finset]
    exact huniform _ (hHmem A hA)
  obtain ⟨T, hTH, hTk, hTsun⟩ := exists_sunflower_finset n k H hHuniform
    (by rw [hHcard]; exact hcard)
  refine ⟨(fun A : Finset α => (A : Set α)) '' (T : Set (Finset α)), ?_, ?_, hTsun⟩
  · rintro A ⟨B, hB, rfl⟩
    exact hHmem B (hTH hB)
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hTk]

/-- At positive rank, the nonzero `ncard` assumptions force finiteness, so the
factorial-bound theorem applies without separate finiteness hypotheses. -/
theorem exists_sunflower_of_pos (n k : ℕ) (hn : 0 < n) (F : Set (Set α))
    (huniform : ∀ A ∈ F, A.ncard = n)
    (hcard : n.factorial * (k - 1) ^ n + 1 ≤ F.ncard) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  apply exists_sunflower n k F
  · exact Set.finite_of_ncard_ne_zero (by omega)
  · intro A hA
    apply Set.finite_of_ncard_ne_zero
    rw [huniform A hA]
    omega
  · exact huniform
  · exact hcard

/-- In particular, at every positive rank a uniform finite threshold exists,
independently of the ambient type. No exponential estimate is asserted. -/
theorem exists_uniform_bound_of_pos (n k : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, ∀ {β : Type*} (F : Set (Set β)),
      ((∀ A ∈ F, A.ncard = n) ∧ m ≤ F.ncard) →
        ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  refine ⟨n.factorial * (k - 1) ^ n + 1, ?_⟩
  intro β F h
  exact exists_sunflower_of_pos n k hn F h.1 h.2

end SunflowerBound
