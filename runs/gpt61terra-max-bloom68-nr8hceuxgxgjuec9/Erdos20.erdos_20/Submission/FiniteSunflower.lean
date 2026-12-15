import Submission.FiniteReduction

/-!
# The Erdős–Rado factorial bound

This file proves the elementary finite sunflower lemma and, at positive rank,
the upper bound `n.factorial * (k - 1) ^ n + 1` for `Erdos20.f`.  It uses
that bound to show that the defining infimum is attained and to discharge the
threshold-existence condition in the exact finite-ground reformulation.

The factorial bound is not the conjectured constant-base exponential bound;
the Erdős 20 statement remains unproved.
-/

namespace Erdos20FiniteLemma

open Finset Set

/-- A finset family is a sunflower if all intersections of distinct petals
    coincide. -/
def FinSunflower {α : Type} [DecidableEq α] (S : Finset (Finset α)) : Prop :=
  ∃ K : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

def DisjointPacking {α : Type} (P : Finset (Finset α)) : Prop :=
  (P : Set (Finset α)).Pairwise (fun A B => Disjoint A B)

/-- A maximal disjoint subfamily has a union meeting every nonempty member. -/
theorem exists_packing {α : Type} [DecidableEq α] (F : Finset (Finset α)) :
    ∃ P : Finset (Finset α), P ⊆ F ∧ DisjointPacking P ∧
      ∀ A ∈ F, A.Nonempty → ∃ x ∈ A, x ∈ P.biUnion id := by
  classical
  let candidates : Finset (Finset (Finset α)) :=
    F.powerset.filter DisjointPacking
  have hcandidates : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [candidates, DisjointPacking]
  obtain ⟨P, hPmax⟩ := Finset.exists_maximal hcandidates
  have hP : P ⊆ F ∧ DisjointPacking P := by
    simpa [candidates] using hPmax.1
  refine ⟨P, hP.1, hP.2, ?_⟩
  intro A hAF hAne
  by_contra hcover
  have hdisj : ∀ B ∈ P, Disjoint A B := by
    intro B hBP
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    exact hcover ⟨x, hxA, Finset.mem_biUnion.mpr ⟨B, hBP, hxB⟩⟩
  have hAnot : A ∉ P := by
    intro hAP
    obtain ⟨x, hxA⟩ := hAne
    exact (Finset.disjoint_left.mp (hdisj A hAP)) hxA hxA
  have hpnew : DisjointPacking (insert A P) := by
    dsimp [DisjointPacking] at hP ⊢
    rw [Finset.coe_insert, Set.pairwise_insert]
    refine ⟨hP.2, ?_⟩
    intro B hBP hne
    exact ⟨hdisj B hBP, (hdisj B hBP).symm⟩
  have hnew : insert A P ∈ candidates := by
    simp [candidates, Finset.insert_subset, hAF, hP.1, hpnew]
  have hinsub : insert A P ⊆ P := hPmax.2 hnew (Finset.subset_insert _ _)
  exact hAnot (hinsub (Finset.mem_insert_self _ _))

/-- A cover whose size times B is less than |F| contains an element lying
    in more than B members of F. -/
theorem exists_frequent_in_cover {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (C : Finset α) (B : ℕ)
    (hcover : ∀ A ∈ F, ∃ x ∈ C, x ∈ A)
    (hlarge : C.card * B < F.card) :
    ∃ x ∈ C, B < (F.filter (fun A => x ∈ A)).card := by
  classical
  by_contra h
  push Not at h
  let groups : α → Finset (Finset α) := fun x => F.filter (fun A => x ∈ A)
  have hsub : F ⊆ C.biUnion groups := by
    intro A hA
    obtain ⟨x, hxC, hxA⟩ := hcover A hA
    exact Finset.mem_biUnion.mpr ⟨x, hxC, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
  have hbound : (C.biUnion groups).card ≤ C.card * B := by
    apply Finset.card_biUnion_le_card_mul
    intro x hx
    exact h x hx
  have hle := (Finset.card_le_card hsub).trans hbound
  omega

/-- Erasing a fixed element from sets known to contain it is injective. -/
theorem card_erase_family {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (x : α) :
    ((F.filter (fun A => x ∈ A)).image (fun A => A.erase x)).card =
      (F.filter (fun A => x ∈ A)).card := by
  classical
  apply Finset.card_image_iff.mpr
  intro A hA B hB heq
  have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
  have hxB : x ∈ B := (Finset.mem_filter.mp hB).2
  have h := congrArg (insert x) heq
  simpa only [Finset.insert_erase hxA, Finset.insert_erase hxB] using h

/-- Reinserting a common element lifts a sunflower of erased sets. -/
theorem lift_erased_sunflower {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (x : α) (k : ℕ)
    (h : ∃ S ⊆ (F.filter (fun A => x ∈ A)).image (fun A => A.erase x),
      S.card = k ∧ FinSunflower S) :
    ∃ S ⊆ F, S.card = k ∧ FinSunflower S := by
  classical
  obtain ⟨T, hTsub, hTcard, K, hK⟩ := h
  have hx_not : ∀ A ∈ T, x ∉ A := by
    intro A hAT
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp (hTsub hAT)
    exact Finset.notMem_erase _ _
  have hinj : Set.InjOn (fun A : Finset α => insert x A) T := by
    intro A hA B hB heq
    have h := congrArg (fun Z : Finset α => Z.erase x) heq
    simpa only [Finset.erase_insert (hx_not A hA), Finset.erase_insert (hx_not B hB)] using h
  refine ⟨T.image (fun A => insert x A), ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨B, hBT, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨C, hC, hBC⟩ := Finset.mem_image.mp (hTsub hBT)
    have hCx : x ∈ C := (Finset.mem_filter.mp hC).2
    rw [← hBC, Finset.insert_erase hCx]
    exact (Finset.mem_filter.mp hC).1
  · rw [Finset.card_image_iff.mpr hinj, hTcard]
  · refine ⟨insert x K, ?_⟩
    intro A hA B hB hAB
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
    have hne : A' ≠ B' := fun h => hAB (congrArg (insert x) h)
    rw [← Finset.insert_inter_distrib]
    exact congrArg (insert x) (hK A' hA' B' hB' hne)

/-- The classical Erdős–Rado factorial bound, in recursive form. -/
def erdosRadoBound (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * (k - 1) * erdosRadoBound k n

/-- Standard Erdős–Rado argument with bound n! * (k - 1)^n. -/
theorem finite_sunflower (n : ℕ) : ∀ {α : Type} [DecidableEq α]
    (k : ℕ) (F : Finset (Finset α)),
    (∀ A ∈ F, A.card = n) → erdosRadoBound k n < F.card →
      ∃ S ⊆ F, S.card = k ∧ FinSunflower S := by
  induction n with
  | zero =>
    intro α inst k F hunif hlarge
    have hle : F.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro A hA B hB
      have hA0 : A = ∅ := Finset.card_eq_zero.mp (hunif A hA)
      have hB0 : B = ∅ := Finset.card_eq_zero.mp (hunif B hB)
      simp [hA0, hB0]
    simp [erdosRadoBound] at hlarge
    omega
  | succ n ih =>
    intro α inst k F hunif hlarge
    classical
    obtain ⟨P, hPF, hPdisj, hcover⟩ := exists_packing F
    by_cases hpack : k ≤ P.card
    · obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq hpack
      refine ⟨S, hSP.trans hPF, hScard, ∅, ?_⟩
      intro A hA B hB hAB
      exact Finset.disjoint_iff_inter_eq_empty.mp (hPdisj (hSP hA) (hSP hB) hAB)
    · have hPcard : P.card ≤ k - 1 := by omega
      let C := P.biUnion id
      have hC : C.card ≤ (n + 1) * (k - 1) := by
        have h' : C.card ≤ P.card * (n + 1) := by
          apply Finset.card_biUnion_le_card_mul
          intro A hA
          exact (hunif A (hPF hA)).le
        calc
          C.card ≤ P.card * (n + 1) := h'
          _ ≤ (k - 1) * (n + 1) := Nat.mul_le_mul_right _ hPcard
          _ = (n + 1) * (k - 1) := Nat.mul_comm _ _
      have hcover' : ∀ A ∈ F, ∃ x ∈ C, x ∈ A := by
        intro A hA
        have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hunif A hA]; omega)
        obtain ⟨x, hxA, hxC⟩ := hcover A hA hAne
        exact ⟨x, hxC, hxA⟩
      have hlarge' : C.card * erdosRadoBound k n < F.card := by
        have hmul := Nat.mul_le_mul_right (erdosRadoBound k n) hC
        exact hmul.trans_lt (by simpa [erdosRadoBound] using hlarge)
      obtain ⟨x, hxC, hxlarge⟩ := exists_frequent_in_cover F C (erdosRadoBound k n) hcover' hlarge'
      let G := F.filter (fun A => x ∈ A)
      let H := G.image (fun A => A.erase x)
      have hHcard : H.card = G.card := card_erase_family F x
      have hHunif : ∀ A ∈ H, A.card = n := by
        intro A hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        have hxB : x ∈ B := (Finset.mem_filter.mp hB).2
        have hBcard : B.card = n + 1 := hunif B (Finset.mem_filter.mp hB).1
        rw [Finset.card_erase_of_mem hxB, hBcard]
        omega
      have hHlarge : erdosRadoBound k n < H.card := by
        rw [hHcard]
        exact hxlarge
      exact lift_erased_sunflower F x k (ih k H hHunif hHlarge)

theorem erdosRadoBound_eq_factorial (k n : ℕ) : erdosRadoBound k n = n.factorial * (k - 1) ^ n := by
  induction n with
  | zero => simp [erdosRadoBound]
  | succ n ih =>
    rw [erdosRadoBound, ih, Nat.factorial_succ, pow_succ]
    ring

/-- Translate the finset theorem to the finite-ground predicate of the target. -/
theorem finite_threshold_bound (n k : ℕ) :
    Erdos20Analysis.FiniteThreshold n k (erdosRadoBound k n + 1) := by
  classical
  intro α inst F hF
  have hFfin : F.Finite := Set.toFinite F
  let toFin : Set α → Finset α := fun A => (Set.toFinite A).toFinset
  have toFin_coe (A : Set α) : ((toFin A : Finset α) : Set α) = A :=
    (Set.toFinite A).coe_toFinset
  have htoFin : Function.Injective toFin := by
    intro A B heq
    calc
      A = (toFin A : Set α) := (toFin_coe A).symm
      _ = (toFin B : Set α) := congrArg (fun Z : Finset α => (Z : Set α)) heq
      _ = B := toFin_coe B
  let G : Finset (Finset α) := hFfin.toFinset.image toFin
  have hGcard : G.card = F.ncard := by
    change (hFfin.toFinset.image toFin).card = F.ncard
    rw [Finset.card_image_iff.mpr htoFin.injOn, Set.ncard_eq_toFinset_card F hFfin]
  have hGunif : ∀ A ∈ G, A.card = n := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    have hBF : B ∈ F := hFfin.mem_toFinset.mp hB
    have hBcard := hF.1 B hBF
    rw [Set.ncard_eq_toFinset_card B (Set.toFinite B)] at hBcard
    exact hBcard
  have hGlarge : erdosRadoBound k n < G.card := by rw [hGcard]; omega
  obtain ⟨T, hTG, hTcard, K, hK⟩ := finite_sunflower n k G hGunif hGlarge
  let S : Set (Set α) := ((↑) : Finset α → Set α) '' (T : Set (Finset α))
  have hSsub : S ⊆ F := by
    rintro A ⟨B, hBT, rfl⟩
    obtain ⟨C, hCF, hBC⟩ := Finset.mem_image.mp (hTG hBT)
    rw [← hBC, toFin_coe C]
    exact hFfin.mem_toFinset.mp hCF
  have hSsize : S.ncard = k := by
    change (((↑) : Finset α → Set α) '' (T : Set (Finset α))).ncard = k
    rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hTcard]
  have hSsun : IsSunflower S := by
    refine ⟨(K : Set α), ?_⟩
    intro A hA B hB hAB
    obtain ⟨A', hA', rfl⟩ := hA
    obtain ⟨B', hB', rfl⟩ := hB
    have hne : A' ≠ B' := fun h => hAB (congrArg (fun Z : Finset α => (Z : Set α)) h)
    rw [← Finset.coe_inter]
    exact congrArg (fun Z : Finset α => (Z : Set α)) (hK A' hA' B' hB' hne)
  exact ⟨S, hSsub, hSsize, hSsun⟩

/-- All target threshold sets are nonempty for positive rank. -/
theorem positive_rank_threshold (n k : ℕ) (hn : 0 < n) :
    Erdos20Analysis.Threshold n k (erdosRadoBound k n + 1) :=
  (Erdos20Analysis.finite_threshold_iff hn (Nat.zero_lt_succ _)).2
    (finite_threshold_bound n k)

theorem positive_rank_nonempty (n k : ℕ) (hn : 0 < n) :
    {m | Erdos20Analysis.Threshold n k m}.Nonempty :=
  ⟨erdosRadoBound k n + 1, positive_rank_threshold n k hn⟩

/-- At positive rank the infimum is attained and really is a valid threshold. -/
theorem f_is_threshold (n k : ℕ) (hn : 0 < n) :
    Erdos20Analysis.Threshold n k (Erdos20.f n k) := by
  rw [Erdos20Analysis.f_def]
  change sInf {m | Erdos20Analysis.Threshold n k m} ∈
    {m | Erdos20Analysis.Threshold n k m}
  exact Nat.sInf_mem (positive_rank_nonempty n k hn)

/-- Validity of a threshold is exactly the expected inequality at positive rank. -/
theorem threshold_iff_ge_f (n k m : ℕ) (hn : 0 < n) :
    Erdos20Analysis.Threshold n k m ↔ Erdos20.f n k ≤ m := by
  constructor
  · intro ht
    rw [Erdos20Analysis.f_def]
    exact Nat.sInf_le (s := {m | Erdos20Analysis.Threshold n k m}) ht
  · intro hm
    exact Erdos20Analysis.threshold_mono (f_is_threshold n k hn) hm

/-- This is a factorial, not exponential, upper bound. -/
theorem f_le_factorial_mul_pow (n k : ℕ) (hn : 0 < n) :
    Erdos20.f n k ≤ n.factorial * (k - 1) ^ n + 1 := by
  rw [Erdos20Analysis.f_def]
  have ht : erdosRadoBound k n + 1 ∈ {m | Erdos20Analysis.Threshold n k m} :=
    positive_rank_threshold n k hn
  have hle : sInf {m | Erdos20Analysis.Threshold n k m} ≤ erdosRadoBound k n + 1 :=
    Nat.sInf_le (s := {m | Erdos20Analysis.Threshold n k m}) ht
  rw [erdosRadoBound_eq_factorial] at hle
  exact hle

/-- The factorial factor in the standard bound cannot be absorbed into a
    constant base raised to n. -/
theorem factorial_outgrows_fixed_exponential (c : ℕ) :
    ∃ n : ℕ, 0 < n ∧ c ^ n < n.factorial := by
  have hpow : ∀ᶠ n : ℕ in Filter.atTop, c ^ n < n.factorial := by
    simpa using Nat.eventually_pow_lt_factorial_sub c 0
  exact ((Filter.eventually_gt_atTop (0 : ℕ)).and hpow).exists

/-- An unconditional equivalence to the finite-ground exponential statement,
    independent of the unfinished conjecture declarations in the input. -/
theorem target_iff_finite_sunflower_conjecture :
    (∃ c : ℕ → ℕ, ∀ n k, 0 < n → Erdos20.f n k < (c k) ^ n) ↔
    (∃ b : ℕ → ℕ, (∀ k, 0 < b k) ∧
      ∀ n k, 0 < n → Erdos20Analysis.FiniteThreshold n k ((b k) ^ n)) :=
  Erdos20Analysis.exponential_equivalence positive_rank_nonempty

end Erdos20FiniteLemma
