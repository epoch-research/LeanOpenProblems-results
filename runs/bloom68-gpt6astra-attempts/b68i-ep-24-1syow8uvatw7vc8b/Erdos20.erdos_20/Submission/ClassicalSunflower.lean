import FormalConjecturesUtil

/-! The classical factorial sunflower bound, independent of either target theorem. -/

namespace SunflowerFoundation

variable {α : Type*} [DecidableEq α]

def Flower (F : Finset (Finset α)) : Prop :=
  ∃ K : Finset α, ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∩ B = K

def Free (k : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ S ⊆ F, S.card = k → ¬ Flower S

lemma Flower.mono {S F : Finset (Finset α)} (h : Flower F) (hs : S ⊆ F) : Flower S := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun A hA B hB hne => hK A (hs hA) B (hs hB) hne⟩

lemma Free.card_lt {k : ℕ} {F S : Finset (Finset α)}
    (hf : Free k F) (hs : S ⊆ F) (hflower : Flower S) : S.card < k := by
  by_contra h
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_gt h)
  exact hf T (hTS.trans hs) hT (hflower.mono hTS)

lemma flower_insert_image (x : α) {S : Finset (Finset α)} (h : Flower S) :
    Flower (S.image (insert x)) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨insert x K, ?_⟩
  intro A hA B hB hne
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
  have hab : a ≠ b := fun e => hne (congrArg (insert x) e)
  rw [← hK a ha b hb hab]
  ext y
  simp only [Finset.mem_inter, Finset.mem_insert]
  tauto

lemma free_link {k : ℕ} {F : Finset (Finset α)} (hf : Free k F) (x : α) :
    Free k ((F.filter (fun A => x ∈ A)).image (fun A => A.erase x)) := by
  intro S hS hcard hflower
  have hx : ∀ A ∈ S, x ∉ A := by
    intro A hA
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp (hS hA)
    exact Finset.notMem_erase x B
  apply hf (S.image (insert x))
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (hS hB)
    rw [Finset.insert_erase (Finset.mem_filter.mp hC).2]
    exact (Finset.mem_filter.mp hC).1
  · rw [Finset.card_image_of_injOn, hcard]
    intro A hA B hB heq
    have := congrArg (fun T : Finset α => T.erase x) heq
    simpa only [Finset.erase_insert (hx A hA), Finset.erase_insert (hx B hB)] using this
  · exact flower_insert_image x hflower

lemma erase_image_card (F : Finset (Finset α)) (x : α) :
    ((F.filter (fun A => x ∈ A)).image (fun A => A.erase x)).card =
      (F.filter (fun A => x ∈ A)).card := by
  apply Finset.card_image_of_injOn
  intro A hA B hB h
  have := congrArg (insert x) h
  simpa only [Finset.insert_erase (Finset.mem_filter.mp hA).2,
    Finset.insert_erase (Finset.mem_filter.mp hB).2] using this

lemma maximal_disjoint_cover (F : Finset (Finset α))
    (hnonempty : ∀ A ∈ F, A.Nonempty) :
    ∃ D ⊆ F, (∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B) ∧
      ∀ A ∈ F, ∃ x ∈ D.biUnion id, x ∈ A := by
  classical
  let P := F.powerset.filter
    (fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)
  have hP : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨D, hD, hmax⟩ := P.exists_max_image Finset.card hP
  obtain ⟨hDF, hdis⟩ := Finset.mem_filter.mp hD
  have hDF' := Finset.mem_powerset.mp hDF
  refine ⟨D, hDF', hdis, ?_⟩
  intro A hAF
  by_contra hnone
  have hAdis : ∀ B ∈ D, Disjoint A B := by
    intro B hB
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    exact hnone ⟨x, Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩, hxA⟩
  have hAnot : A ∉ D := by
    intro hAD
    obtain ⟨x, hx⟩ := hnonempty A hAF
    exact Finset.disjoint_left.mp (hAdis A hAD) hx hx
  have hnew : insert A D ∈ P := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hAF hDF'), ?_⟩
    intro B hB C hC hne
    rcases Finset.mem_insert.mp hB with rfl | hbD
    · rcases Finset.mem_insert.mp hC with rfl | hcD
      · exact (hne rfl).elim
      · exact hAdis C hcD
    · rcases Finset.mem_insert.mp hC with rfl | hcD
      · exact (hAdis B hbD).symm
      · exact hdis B hbD C hcD hne
  have hle := hmax (insert A D) hnew
  rw [Finset.card_insert_of_notMem hAnot] at hle
  omega

/-- The original Erdős–Rado factorial bound. -/
theorem free_card_le (n k : ℕ) (hk : 2 ≤ k) (F : Finset (Finset α))
    (hsize : ∀ A ∈ F, A.card = n) (hfree : Free k F) :
    F.card ≤ n.factorial * (k - 1) ^ n := by
  classical
  induction n generalizing F with
  | zero =>
    simp only [Nat.factorial_zero, pow_zero, mul_one]
    apply Finset.card_le_one.mpr
    intro A hA B hB
    have hAE : A = ∅ := Finset.card_eq_zero.mp (hsize A hA)
    have hBE : B = ∅ := Finset.card_eq_zero.mp (hsize B hB)
    exact hAE.trans hBE.symm
  | succ n ih =>
    have hnonempty : ∀ A ∈ F, A.Nonempty := by
      intro A hA
      apply Finset.card_pos.mp
      rw [hsize A hA]
      omega
    obtain ⟨D, hDF, hdis, hcover⟩ := maximal_disjoint_cover F hnonempty
    have hDflower : Flower D := by
      refine ⟨∅, fun A hA B hB hne => ?_⟩
      exact Finset.disjoint_iff_inter_eq_empty.mp (hdis A hA B hB hne)
    have hDcard : D.card ≤ k - 1 := by
      have := hfree.card_lt hDF hDflower
      omega
    let U := D.biUnion id
    have hUcard : U.card ≤ (k - 1) * (n + 1) := calc
      U.card ≤ ∑ A ∈ D, A.card := Finset.card_biUnion_le
      _ = D.card * (n + 1) := Finset.sum_const_nat (fun A hA => hsize A (hDF hA))
      _ ≤ (k - 1) * (n + 1) := Nat.mul_le_mul_right _ hDcard
    have hdegree : ∀ x, (F.filter (fun A => x ∈ A)).card ≤ n.factorial * (k - 1)^n := by
      intro x
      rw [← erase_image_card F x]
      apply ih
      · intro A hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hB).2,
          hsize B (Finset.mem_filter.mp hB).1]
        omega
      · exact free_link hfree x
    have hcovered : F ⊆ U.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
      intro A hA
      obtain ⟨x, hxU, hxA⟩ := hcover A hA
      exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
    calc
      F.card ≤ (U.biUnion (fun x => F.filter (fun A => x ∈ A))).card :=
        Finset.card_le_card hcovered
      _ ≤ ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ U, n.factorial * (k - 1)^n := Finset.sum_le_sum (fun x _ => hdegree x)
      _ = U.card * (n.factorial * (k - 1)^n) := by simp
      _ ≤ ((k - 1) * (n + 1)) * (n.factorial * (k - 1)^n) :=
        Nat.mul_le_mul_right _ hUcard
      _ = (n + 1).factorial * (k - 1)^(n + 1) := by
        rw [Nat.factorial_succ, pow_succ]
        ring

theorem finset_exists (n k : ℕ) (hk : 2 ≤ k) (F : Finset (Finset α))
    (hsize : ∀ A ∈ F, A.card = n)
    (hlarge : n.factorial * (k - 1)^n < F.card) :
    ∃ S ⊆ F, S.card = k ∧ Flower S := by
  by_contra! hno
  exact (not_le_of_gt hlarge) (free_card_le n k hk F hsize hno)

lemma flower_toSet (S : Finset (Finset α)) (h : Flower S) :
    IsSunflower (((↑) : Finset α → Set α) '' (S : Set (Finset α))) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨(K : Set α), ?_⟩
  intro A hA B hB hne
  obtain ⟨a, ha, rfl⟩ := hA
  obtain ⟨b, hb, rfl⟩ := hB
  have hab : a ≠ b := fun e => hne (congrArg ((↑) : Finset α → Set α) e)
  rw [← Finset.coe_inter, hK a ha b hb hab]

/-- The finite-set version, with all finiteness hypotheses explicit. -/
theorem set_exists (n k : ℕ) (hk : 2 ≤ k) (F : Set (Set α))
    (hF : F.Finite) (hfin : ∀ A ∈ F, A.Finite)
    (hsize : ∀ A ∈ F, A.ncard = n)
    (hlarge : n.factorial * (k - 1)^n < F.ncard) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  classical
  let : Fintype F := hF.fintype
  let g : F → Finset α := fun A => (hfin A A.property).toFinset
  have hg (A : F) : (g A : Set α) = A := Set.Finite.coe_toFinset _
  have hgi : Function.Injective g := by
    intro A B heq
    apply Subtype.ext
    rw [← hg A, ← hg B, heq]
  let G : Finset (Finset α) := Finset.univ.image g
  have hGcard : G.card = F.ncard := by
    rw [Finset.card_image_of_injective _ hgi, Finset.card_univ,
      Set.fintypeCard_eq_ncard]
  have hGsize : ∀ A ∈ G, A.card = n := by
    intro A hA
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA
    rw [← Set.ncard_coe_finset, hg B, hsize B B.property]
  obtain ⟨S, hSG, hScard, hSflower⟩ :=
    finset_exists n k hk G hGsize (by rwa [hGcard])
  refine ⟨((↑) : Finset α → Set α) '' (S : Set (Finset α)), ?_, ?_,
    flower_toSet S hSflower⟩
  · rintro A ⟨B, hBS, rfl⟩
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp (hSG hBS)
    rw [hg C]
    exact C.property
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective,
      Set.ncard_coe_finset, hScard]

/-- This is exactly the predicate occurring in the definition of `Erdos20.f`. -/
def Threshold (n k m : ℕ) : Prop :=
  ∀ {α : Type}, ∀ F : Set (Set α),
    ((∀ A ∈ F, A.ncard = n) ∧ m ≤ F.ncard) →
      ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S

/-- The defining threshold set is nonempty for every positive rank. -/
theorem factorial_threshold (n k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) :
    Threshold n k (n.factorial * (k - 1)^n + 1) := by
  classical
  intro α F h
  apply set_exists n k hk F
  · exact Set.finite_of_ncard_pos (by omega)
  · intro A hA
    exact Set.finite_of_ncard_pos (by rw [h.1 A hA]; exact hn)
  · exact h.1
  · omega

lemma threshold_mono {n k a b : ℕ} (hab : a ≤ b)
    (ha : Threshold n k a) : Threshold n k b := by
  intro α F h
  exact ha F ⟨h.1, hab.trans h.2⟩

lemma threshold_zero (n : ℕ) : Threshold n 0 0 := by
  intro α F _
  exact ⟨∅, Set.empty_subset _, Set.ncard_empty _, isSunflower_empty⟩

lemma threshold_one (n : ℕ) : Threshold n 1 1 := by
  intro α F h
  obtain ⟨A, hA⟩ := Set.nonempty_of_ncard_ne_zero (by omega : F.ncard ≠ 0)
  exact ⟨{A}, Set.singleton_subset_iff.mpr hA, Set.ncard_singleton _,
    isSunflower_singleton _⟩

lemma threshold_zero_iff (n k : ℕ) : Threshold n k 0 ↔ k = 0 := by
  constructor
  · intro h
    obtain ⟨S, hS, hcard, _⟩ := h (∅ : Set (Set PEmpty)) (by simp)
    have hSE : S = ∅ := Set.subset_empty_iff.mp hS
    simpa [hSE] using hcard.symm
  · rintro rfl
    exact threshold_zero n

theorem threshold_exists (n k : ℕ) (hn : 0 < n) : ∃ m, Threshold n k m := by
  by_cases hk0 : k = 0
  · subst k
    exact ⟨0, threshold_zero n⟩
  by_cases hk1 : k = 1
  · subst k
    exact ⟨1, threshold_one n⟩
  exact ⟨_, factorial_threshold n k hn (by omega)⟩

omit [DecidableEq α] in
lemma sunflower_pair (A B : Set α) : IsSunflower {A, B} := by
  refine ⟨A ∩ B, ?_⟩
  simp [IsSunflowerWithKernel, Set.pairwise_pair, Set.inter_comm]

lemma threshold_two (n : ℕ) : Threshold n 2 2 := by
  intro α F h
  obtain ⟨S, hSF, hcard⟩ := Set.exists_subset_card_eq h.2
  refine ⟨S, hSF, hcard, ?_⟩
  obtain ⟨A, B, _, rfl⟩ := Set.ncard_eq_two.mp hcard
  exact sunflower_pair A B

omit [DecidableEq α] in
lemma sunflower_of_singletons {F : Set (Set α)}
    (hF : ∀ A ∈ F, A.ncard = 1) : IsSunflower F := by
  refine ⟨∅, ?_⟩
  intro A hA B hB hne
  obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp (hF A hA)
  obtain ⟨b, rfl⟩ := Set.ncard_eq_one.mp (hF B hB)
  have hab : a ≠ b := fun h => hne (by rw [h])
  exact Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr hab)

lemma threshold_rank_one (k : ℕ) : Threshold 1 k k := by
  intro α F hF
  obtain ⟨S, hS, hcard⟩ := Set.exists_subset_card_eq hF.2
  exact ⟨S, hS, hcard, sunflower_of_singletons (fun A hA => hF.1 A (hS hA))⟩

lemma rank_one_threshold_lower {k m : ℕ} (h : Threshold 1 k m) : k ≤ m := by
  let F : Set (Set (Fin m)) := Set.range (fun i : Fin m => ({i} : Set (Fin m)))
  have hcardF : F.ncard = m := by
    dsimp [F]
    rw [Set.ncard_range_of_injective Set.singleton_injective]
    simp
  have hF : ∀ A ∈ F, A.ncard = 1 := by
    rintro A ⟨i, rfl⟩
    simp
  obtain ⟨S, hS, hcard, _⟩ := h F ⟨hF, hcardF.ge⟩
  have hc := Set.ncard_le_ncard hS (Set.finite_range _)
  rwa [hcard, hcardF] at hc

end SunflowerFoundation
