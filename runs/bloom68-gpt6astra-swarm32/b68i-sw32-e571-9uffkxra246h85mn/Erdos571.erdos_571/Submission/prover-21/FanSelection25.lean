import FormalConjecturesUtil

/-!
# Finite selection of vertex-disjoint stars

All results in this file concern finite indexed set systems.  A star consists
of indices with a common center and pairwise disjoint supports after removing
that center.  Bounded incidence gives a quantitative selection theorem for
vertex-disjoint stars.  No graph-theoretic extremal assertion is assumed.
-/

namespace Erdos571.FanSelection25

open Finset

/-- A bounded-rank indexed family with no packing of size `m` has a hitting
set of size at most `r * (m - 1)`. -/
theorem exists_small_hitting_set_indexed
    {I V : Type*} [DecidableEq I] [DecidableEq V]
    (F : Finset I) (s : I → Finset V) (r m : ℕ)
    (hne : ∀ i ∈ F, (s i).Nonempty)
    (hrank : ∀ i ∈ F, (s i).card ≤ r)
    (hpack : ∀ A : Finset I, A ⊆ F →
      (A : Set I).PairwiseDisjoint s → A.card < m) :
    ∃ U : Finset V, U ⊆ F.biUnion s ∧ U.card ≤ r * (m - 1) ∧
      ∀ i ∈ F, (s i ∩ U).Nonempty := by
  classical
  let packings : Finset (Finset I) :=
    F.powerset.filter (fun A => (A : Set I).PairwiseDisjoint s)
  have hpacks : packings.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [packings]
  obtain ⟨A, hA, hmax⟩ := packings.exists_max_image Finset.card hpacks
  have hsub : A ⊆ F := Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1
  have hpair : (A : Set I).PairwiseDisjoint s := (Finset.mem_filter.1 hA).2
  refine ⟨A.biUnion s, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.1 hv
    exact Finset.mem_biUnion.2 ⟨i, hsub hi, hv⟩
  · calc
      (A.biUnion s).card ≤ A.card * r :=
        Finset.card_biUnion_le_card_mul A s r (fun i hi => hrank i (hsub hi))
      _ ≤ (m - 1) * r := Nat.mul_le_mul_right r (by have := hpack A hsub hpair; omega)
      _ = r * (m - 1) := Nat.mul_comm _ _
  · intro i hi
    by_contra hhit
    have hdis : Disjoint (s i) (A.biUnion s) := by
      by_contra hn
      exact hhit (Finset.not_disjoint_iff_nonempty_inter.mp hn)
    have hnotmem : i ∉ A := by
      intro him
      obtain ⟨v, hvs⟩ := hne i hi
      have hvA : v ∈ A.biUnion s := Finset.mem_biUnion.2 ⟨i, him, hvs⟩
      exact Finset.disjoint_left.1 hdis hvs hvA
    have hinsub : insert i A ⊆ F := Finset.insert_subset hi hsub
    have hinpair : ((insert i A : Finset I) : Set I).PairwiseDisjoint s := by
      rw [Finset.coe_insert]
      apply hpair.insert_of_notMem hnotmem
      intro j hj
      exact hdis.mono_right (Finset.subset_biUnion_of_mem s hj)
    have hin : insert i A ∈ packings :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hinsub, hinpair⟩
    have hh := hmax (insert i A) hin
    rw [Finset.card_insert_of_notMem hnotmem] at hh
    omega

/-- Counting incidences with a hitting set bounds the number of indices. -/
theorem card_le_of_hitting_set
    {I V : Type*} [DecidableEq I] [DecidableEq V]
    (F : Finset I) (s : I → Finset V) (U : Finset V) (B : ℕ)
    (hinc : ∀ v, (F.filter (fun i => v ∈ s i)).card ≤ B)
    (hhit : ∀ i ∈ F, (s i ∩ U).Nonempty) :
    F.card ≤ U.card * B := by
  classical
  have hcover : F ⊆ U.biUnion (fun v => F.filter (fun i => v ∈ s i)) := by
    intro i hi
    obtain ⟨v, hv⟩ := hhit i hi
    exact Finset.mem_biUnion.2
      ⟨v, (Finset.mem_inter.1 hv).2,
        Finset.mem_filter.2 ⟨hi, (Finset.mem_inter.1 hv).1⟩⟩
  exact (Finset.card_le_card hcover).trans
    (Finset.card_biUnion_le_card_mul U _ B (fun v _ => hinc v))

/-- At most `U.card * B` members of a system of incidence at most `B`
can have support meeting `U`. -/
theorem card_intersecting_le
    {I V : Type*} [DecidableEq I] [DecidableEq V]
    (F : Finset I) (s : I → Finset V) (U : Finset V) (B : ℕ)
    (hinc : ∀ v, (F.filter (fun i => v ∈ s i)).card ≤ B) :
    (F.filter (fun i => ¬ Disjoint (s i) U)).card ≤ U.card * B := by
  classical
  apply card_le_of_hitting_set _ s U B
  · intro v
    apply le_trans (Finset.card_le_card ?_) (hinc v)
    intro i hi
    exact Finset.mem_filter.2
      ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).1, (Finset.mem_filter.1 hi).2⟩
  · intro i hi
    exact Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.1 hi).2

/-- A bounded-rank, bounded-incidence system with enough members contains
an exactly prescribed number of pairwise disjoint members. -/
theorem exists_disjoint_subfamily
    {I V : Type*} [DecidableEq I] [DecidableEq V]
    (F : Finset I) (s : I → Finset V) (r C m : ℕ)
    (hne : ∀ i ∈ F, (s i).Nonempty)
    (hrank : ∀ i ∈ F, (s i).card ≤ r)
    (hinc : ∀ v, (F.filter (fun i => v ∈ s i)).card ≤ C)
    (hlarge : r * (m - 1) * C < F.card) :
    ∃ A : Finset I, A ⊆ F ∧ A.card = m ∧ (A : Set I).PairwiseDisjoint s := by
  classical
  by_contra hno
  have hpack : ∀ A : Finset I, A ⊆ F →
      (A : Set I).PairwiseDisjoint s → A.card < m := by
    intro A hAF hpair
    by_contra hlt
    obtain ⟨T, hTA, hTcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_gt hlt)
    apply hno
    exact ⟨T, hTA.trans hAF, hTcard, hpair.subset (Finset.coe_subset.mpr hTA)⟩
  obtain ⟨U, _, hUcard, hhit⟩ :=
    exists_small_hitting_set_indexed F s r m hne hrank hpack
  have hbound := card_le_of_hitting_set F s U C hinc hhit
  have hmul := Nat.mul_le_mul_right C hUcard
  omega

/-- An `M`-star of indices from `P`: a common center and pairwise disjoint
supports after deleting the respective centers. -/
def IsStar {I V : Type*} [DecidableEq I] [DecidableEq V]
    (P : Finset I) (center : I → V) (support : I → Finset V)
    (M : ℕ) (s : Finset I) : Prop :=
  s ⊆ P ∧ s.card = M ∧ (∃ b, ∀ p ∈ s, center p = b) ∧
    (s : Set I).PairwiseDisjoint (fun p => (support p).erase (center p))

/-- The fiber-incidence hypothesis suffices to produce one star. -/
theorem exists_star
    {I V : Type*} [DecidableEq I] [DecidableEq V]
    (P : Finset I) (center : I → V) (support : I → Finset V)
    (r D C M : ℕ)
    (hrank : ∀ p ∈ P, (support p).card ≤ r)
    (hne : ∀ p ∈ P, ((support p).erase (center p)).Nonempty)
    (hcenters : (P.image center).card ≤ D)
    (hcond : ∀ b v, v ≠ b →
      (P.filter (fun p => center p = b ∧ v ∈ support p)).card ≤ C)
    (hlarge : D * (r * (M - 1) * C) < P.card) :
    ∃ s : Finset I, IsStar P center support M s := by
  classical
  by_contra hno
  have hfiber (b : V) :
      (P.filter (fun p => center p = b)).card ≤ r * (M - 1) * C := by
    by_contra hsmall
    let F := P.filter (fun p => center p = b)
    have hFsub : F ⊆ P := Finset.filter_subset _ _
    have hinc : ∀ v,
        (F.filter (fun p => v ∈ (support p).erase (center p))).card ≤ C := by
      intro v
      by_cases hv : v = b
      · subst v
        have hempty : F.filter (fun p => b ∈ (support p).erase (center p)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨hpF, hmem⟩ := Finset.mem_filter.1 hp
          have hcenter : center p = b := (Finset.mem_filter.1 hpF).2
          simp [hcenter] at hmem
        rw [hempty]
        exact Nat.zero_le _
      · apply le_trans (Finset.card_le_card ?_) (hcond b v hv)
        intro p hp
        obtain ⟨hpF, hmem⟩ := Finset.mem_filter.1 hp
        obtain ⟨hpP, hcenter⟩ := Finset.mem_filter.1 hpF
        exact Finset.mem_filter.2
          ⟨hpP, hcenter, Finset.mem_of_mem_erase hmem⟩
    obtain ⟨s, hsF, hcard, hpair⟩ := exists_disjoint_subfamily F
      (fun p => (support p).erase (center p)) r C M
      (fun p hp => hne p (hFsub hp))
      (fun p hp => Finset.card_erase_le.trans (hrank p (hFsub hp)))
      hinc (Nat.lt_of_not_ge hsmall)
    apply hno
    exact ⟨s, hsF.trans hFsub, hcard,
      ⟨b, fun p hp => (Finset.mem_filter.1 (hsF hp)).2⟩, hpair⟩
  have hcover : P ⊆ (P.image center).biUnion
      (fun b => P.filter (fun p => center p = b)) := by
    intro p hp
    exact Finset.mem_biUnion.2
      ⟨center p, Finset.mem_image_of_mem center hp, Finset.mem_filter.2 ⟨hp, rfl⟩⟩
  have hbound : P.card ≤ D * (r * (M - 1) * C) := calc
    P.card ≤ ((P.image center).biUnion
        (fun b => P.filter (fun p => center p = b))).card := Finset.card_le_card hcover
    _ ≤ (P.image center).card * (r * (M - 1) * C) :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun b _ => hfiber b)
    _ ≤ D * (r * (M - 1) * C) := Nat.mul_le_mul_right _ hcenters
  omega

/-- Select exactly `L` stars, each with exactly `M` members, whose full
supports are pairwise disjoint.  The first summand pays for discarding the
members meeting already selected supports; the second is the fiber-packing
obstruction.  No positivity assumption on `L` is needed. -/
theorem exists_disjoint_stars
    {I V : Type*} [DecidableEq I] [DecidableEq V]
    (P : Finset I) (center : I → V) (support : I → Finset V)
    (r D B C L M : ℕ) (hM : 0 < M)
    (hcenter : ∀ p ∈ P, center p ∈ support p)
    (hrank : ∀ p ∈ P, (support p).card ≤ r)
    (hne : ∀ p ∈ P, ((support p).erase (center p)).Nonempty)
    (hcenters : (P.image center).card ≤ D)
    (hinc : ∀ v, (P.filter (fun p => v ∈ support p)).card ≤ B)
    (hcond : ∀ b v, v ≠ b →
      (P.filter (fun p => center p = b ∧ v ∈ support p)).card ≤ C)
    (hlarge : L * (M * r * B) + D * (r * (M - 1) * C) < P.card) :
    ∃ S : Finset (Finset I), S.card = L ∧
      (∀ s ∈ S, IsStar P center support M s) ∧
      (S : Set (Finset I)).PairwiseDisjoint (fun s => s.biUnion support) := by
  classical
  induction L generalizing P with
  | zero =>
      refine ⟨∅, by simp, ?_, ?_⟩
      · simp
      · simp
  | succ L ih =>
      have hfirst : D * (r * (M - 1) * C) < P.card := by omega
      obtain ⟨s, hs⟩ := exists_star P center support r D C M
        hrank hne hcenters hcond hfirst
      let U := s.biUnion support
      let Q := P.filter (fun p => Disjoint (support p) U)
      have hQsub : Q ⊆ P := Finset.filter_subset _ _
      have hUcard : U.card ≤ M * r := by
        calc
          U.card ≤ s.card * r :=
            Finset.card_biUnion_le_card_mul s support r (fun p hp => hrank p (hs.1 hp))
          _ = M * r := by rw [hs.2.1]
      have hdiscard : (P.filter (fun p => ¬ Disjoint (support p) U)).card ≤ M * r * B :=
        (card_intersecting_le P support U B hinc).trans (Nat.mul_le_mul_right B hUcard)
      have hsplit := Finset.card_filter_add_card_filter_not (s := P)
        (fun p => Disjoint (support p) U)
      have hQlarge : L * (M * r * B) + D * (r * (M - 1) * C) < Q.card := by
        change Q.card + (P.filter (fun p => ¬ Disjoint (support p) U)).card = P.card at hsplit
        rw [Nat.succ_mul] at hlarge
        omega
      have hQcenters : (Q.image center).card ≤ D :=
        (Finset.card_le_card (Finset.image_subset_image hQsub)).trans hcenters
      have hQinc : ∀ v, (Q.filter (fun p => v ∈ support p)).card ≤ B := by
        intro v
        apply le_trans (Finset.card_le_card ?_) (hinc v)
        intro p hp
        exact Finset.mem_filter.2 ⟨hQsub (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2⟩
      have hQcond : ∀ b v, v ≠ b →
          (Q.filter (fun p => center p = b ∧ v ∈ support p)).card ≤ C := by
        intro b v hv
        apply le_trans (Finset.card_le_card ?_) (hcond b v hv)
        intro p hp
        exact Finset.mem_filter.2 ⟨hQsub (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2⟩
      obtain ⟨S, hScard, hSstar, hSpair⟩ := ih Q
        (fun p hp => hcenter p (hQsub hp))
        (fun p hp => hrank p (hQsub hp))
        (fun p hp => hne p (hQsub hp))
        hQcenters hQinc hQcond hQlarge
      have hdis (t : Finset I) (ht : t ∈ S) : Disjoint (s.biUnion support) (t.biUnion support) := by
        apply (Finset.disjoint_biUnion_right _ _ _).mpr
        intro p hp
        have hpQ := (hSstar t ht).1 hp
        exact (Finset.mem_filter.1 hpQ).2.symm
      have hsnot : s ∉ S := by
        intro hsS
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.2.1]; exact hM)
        have hvU : center p ∈ s.biUnion support :=
          Finset.mem_biUnion.2 ⟨p, hp, hcenter p (hs.1 hp)⟩
        exact Finset.disjoint_left.1 (hdis s hsS) hvU hvU
      refine ⟨insert s S, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hsnot, hScard]
      · intro t ht
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact hs
        · exact ⟨(hSstar t ht).1.trans hQsub, (hSstar t ht).2⟩
      · rw [Finset.coe_insert]
        exact hSpair.insert_of_notMem hsnot hdis

/-- A convenient, slightly weaker version with no subtraction in its
largeness condition.  This is the explicit `L*M*r*B + D*M*r*C` bound. -/
theorem exists_disjoint_stars_of_large
    {I V : Type*} [DecidableEq I] [DecidableEq V]
    (P : Finset I) (center : I → V) (support : I → Finset V)
    (r D B C L M : ℕ) (hM : 0 < M)
    (hcenter : ∀ p ∈ P, center p ∈ support p)
    (hrank : ∀ p ∈ P, (support p).card ≤ r)
    (hne : ∀ p ∈ P, ((support p).erase (center p)).Nonempty)
    (hcenters : (P.image center).card ≤ D)
    (hinc : ∀ v, (P.filter (fun p => v ∈ support p)).card ≤ B)
    (hcond : ∀ b v, v ≠ b →
      (P.filter (fun p => center p = b ∧ v ∈ support p)).card ≤ C)
    (hlarge : L * M * r * B + D * M * r * C < P.card) :
    ∃ S : Finset (Finset I), S.card = L ∧
      (∀ s ∈ S, s ⊆ P ∧ s.card = M ∧
        (∃ b, ∀ p ∈ s, center p = b) ∧
        (s : Set I).PairwiseDisjoint (fun p => (support p).erase (center p))) ∧
      (S : Set (Finset I)).PairwiseDisjoint (fun s => s.biUnion support) := by
  apply exists_disjoint_stars P center support r D B C L M hM
    hcenter hrank hne hcenters hinc hcond
  have hsmall : D * (r * (M - 1) * C) ≤ D * M * r * C := by
    calc
      D * (r * (M - 1) * C) ≤ D * (r * M * C) := by gcongr; exact Nat.sub_le _ _
      _ = D * M * r * C := by ring
  have heq : L * (M * r * B) = L * M * r * B := by ring
  omega

end Erdos571.FanSelection25
