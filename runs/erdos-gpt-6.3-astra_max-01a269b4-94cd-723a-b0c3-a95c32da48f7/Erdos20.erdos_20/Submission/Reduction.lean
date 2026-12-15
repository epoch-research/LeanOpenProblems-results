import FormalConjecturesUtil

/-!
# Link reductions for the sunflower problem

All cardinality estimates in this file are for finite families of finite sets. In
particular, the rank-zero statements do not require any conventions for infinite sets.
-/

namespace Erdos20
open Set

variable {α : Type} {F : Set (Set α)} {n k : ℕ}

/-- A finite family of finite sets of rank `n` containing no `k`-sunflower. -/
structure Avoids (F : Set (Set α)) (n k : ℕ) : Prop where
  finite : F.Finite
  small : ∀ A ∈ F, A.Finite
  rank_eq : ∀ A ∈ F, A.ncard = n
  free : ¬ ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S

/-- Members of `F` containing `B`. -/
def above (F : Set (Set α)) (B : Set α) := {A ∈ F | B ⊆ A}

/-- Delete a fixed set `B` from all the members containing it. -/
def petals (F : Set (Set α)) (B : Set α) := (fun A => A \ B) '' above F B

theorem petals_ncard (F : Set (Set α)) (B : Set α) :
    (petals F B).ncard = (above F B).ncard := by
  apply InjOn.ncard_image
  intro A hA D hD he
  exact (sdiff_union_of_subset hA.2).symm.trans
    ((congrArg (· ∪ B) he).trans (sdiff_union_of_subset hD.2))

theorem Avoids.petals {B : Set α} (h : Avoids F n k) :
    Avoids (petals F B) (n - B.ncard) k := by
  have hf : (above F B).Finite := h.finite.subset (fun _ hA => hA.1)
  refine ⟨hf.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (h.small _ hA.1).sdiff
  · rintro _ ⟨A, hA, rfl⟩
    rw [ncard_sdiff' hA.2 (h.small _ hA.1), h.rank_eq _ hA.1]
  · rintro ⟨S, hS, hc, K, hK⟩
    have hd (A : Set α) (hA : A ∈ S) : (A ∪ B) \ B = A ∧ A ∪ B ∈ F := by
      obtain ⟨D, hD, rfl⟩ := hS hA
      rw [sdiff_union_of_subset hD.2]
      exact ⟨rfl, hD.1⟩
    have hi : InjOn (fun A => A ∪ B) S := by
      intro A hA D hD e
      exact (hd A hA).1.symm.trans ((congrArg (· \ B) e).trans (hd D hD).1)
    apply h.free
    refine ⟨(fun A => A ∪ B) '' S, ?_, hi.ncard_image.trans hc, K ∪ B, ?_⟩
    · rintro _ ⟨A, hA, rfl⟩
      exact (hd A hA).2
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨D, hD, rfl⟩ hne
      have e := hK hA hD (fun eq => hne (congrArg (· ∪ B) eq))
      change (A ∪ B) ∩ (D ∪ B) = K ∪ B
      rw [← e]
      ext x
      simp only [mem_union, mem_inter_iff]
      tauto

theorem Avoids.zero_rank (h : Avoids F 0 k) : F.ncard ≤ 1 := by
  apply (ncard_le_one h.finite).2
  intro A hA B hB
  exact ((Set.ncard_eq_zero (h.small A hA)).1 (h.rank_eq A hA)).trans
    ((Set.ncard_eq_zero (h.small B hB)).1 (h.rank_eq B hB)).symm

private theorem union_bound {ι β : Type} {t : Set ι} (ht : t.Finite) (u : ι → Set β)
    {b : ℕ} (h : ∀ i ∈ t, (u i).ncard ≤ b) :
    (⋃ i ∈ t, u i).ncard ≤ t.ncard * b := by
  refine (ht.ncard_biUnion_le u).trans ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ ht, ncard_eq_toFinset_card t ht]
  simpa using (Finset.sum_le_sum (s := ht.toFinset) (f := fun i => (u i).ncard)
    (g := fun _ => b) (fun i hi => h i (ht.mem_toFinset.1 hi)))

/-- If all vertex links are bounded, a greedy disjoint packing gives a cardinality bound. -/
theorem Avoids.of_link_bound (h : Avoids F n k) (hn : 0 < n) {b : ℕ}
    (hb : ∀ v, (above F {v}).ncard ≤ b) : F.ncard ≤ (k - 1) * n * b := by
  by_contra! hbig
  have aux (i : ℕ) (hi : i ≤ k) : ∃ S ⊆ F, S.ncard = i ∧
      IsSunflowerWithKernel S ∅ := by
    induction i with
    | zero => exact ⟨∅, empty_subset _, ncard_empty _, isSunflowerWithKernel_empty _⟩
    | succ i ih =>
      obtain ⟨S, hS, hsize, hp⟩ := ih (by omega)
      have hs := h.finite.subset hS
      let U := ⋃ A ∈ S, A
      have hu : U.Finite := hs.biUnion (fun A ha => h.small A (hS ha))
      have huc : U.ncard ≤ i * n := by
        rw [← hsize]
        exact union_bound hs (fun A => A) (fun A ha => (h.rank_eq A (hS ha)).le)
      have hnc : ¬ F ⊆ ⋃ v ∈ U, above F {v} := by
        intro he
        have hf : (⋃ v ∈ U, above F {v}).Finite := hu.biUnion
          (fun _ _ => h.finite.subset fun _ ha => ha.1)
        exact hbig.not_ge ((ncard_le_ncard he hf).trans
          ((union_bound hu (fun v => above F {v}) (fun v _ => hb v)).trans
            (Nat.mul_le_mul_right b (huc.trans (Nat.mul_le_mul_right n (by omega))))))
      obtain ⟨A, ha, he⟩ := not_subset.1 hnc
      have hd (D : Set α) (hD : D ∈ S) : A ∩ D = ∅ := by
        apply eq_empty_of_forall_notMem
        intro v hv
        exact he (mem_biUnion (show v ∈ U from mem_biUnion hD hv.2)
          (show A ∈ above F {v} from ⟨ha, singleton_subset_iff.2 hv.1⟩))
      have hnot : A ∉ S := by
        intro hA
        have e : A = ∅ := by simpa using hd A hA
        have hpos := h.rank_eq _ ha
        rw [e, ncard_empty] at hpos
        omega
      refine ⟨insert A S, insert_subset ha hS, ?_, ?_⟩
      · rw [ncard_insert_of_notMem hnot hs, hsize]
      · intro D hD E hE hne
        rcases hD with rfl | hD <;> rcases hE with rfl | hE
        · exact (hne rfl).elim
        · exact hd _ hE
        · rw [inter_comm]; exact hd _ hD
        · exact hp hD hE hne
  obtain ⟨S, hs, hc, hp⟩ := aux k le_rfl
  exact h.free ⟨S, hs, hc, ∅, hp⟩

/-- The Erdős–Rado factorial bound. -/
theorem Avoids.factorial (h : Avoids F n k) : F.ncard ≤ (k - 1) ^ n * n.factorial := by
  induction n generalizing F with
  | zero => simpa using h.zero_rank
  | succ n ih =>
    have hb (v : α) : (above F {v}).ncard ≤ (k - 1) ^ n * n.factorial := by
      rw [← petals_ncard]
      apply ih
      simpa only [ncard_singleton, Nat.succ_sub_one] using (h.petals (B := {v}))
    refine (h.of_link_bound (by omega) hb).trans ?_
    rw [Nat.factorial_succ, pow_succ]
    exact le_of_eq (by ring)

/-- Even after specifying any nonempty set, the fraction of surviving members is small. -/
def Spread (r : ℕ) (F : Set (Set α)) : Prop :=
  ∀ B : Set α, B.Finite → B.Nonempty → (above F B).ncard * r ^ B.ncard ≤ F.ncard

/-- The bounded-spread formulation, with no growth functions or thresholds. -/
def SpreadBound (k r : ℕ) : Prop := ∀ {α : Type} {n : ℕ} {F : Set (Set α)},
  0 < n → 0 < F.ncard → Avoids F n k → ¬ Spread r F

/-- Spread reduction for any condition on families inherited by passing to links. -/
theorem Avoids.pow_of_hereditary {r : ℕ} (P : Set (Set α) → Prop)
    (inherit : ∀ {G : Set (Set α)} {B : Set α}, P G → P (Erdos20.petals G B))
    (bound : ∀ {m : ℕ} {G : Set (Set α)}, 0 < m → 0 < G.ncard → Avoids G m k →
      P G → ¬ Spread r G)
    (h : Avoids F n k) (hp : P F) : F.ncard ≤ r ^ n := by
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    by_contra! hn
    have hposF : 0 < F.ncard := Nat.zero_lt_of_lt hn
    have hn0 : 0 < n := by
      by_contra! hn0
      obtain rfl : n = 0 := by omega
      simpa using (not_le_of_gt hn h.zero_rank)
    have hh := bound hn0 hposF h hp
    unfold Spread at hh
    push Not at hh
    obtain ⟨B, hb, hne, hlarge⟩ := hh
    have hbpos := (ncard_pos hb).2 hne
    have hpos : 0 < (above F B).ncard := Nat.pos_of_mul_pos_right
      (Nat.zero_lt_of_lt hlarge)
    obtain ⟨A, ha, hba⟩ := (ncard_pos (finite_of_ncard_pos hpos)).1 hpos
    have hle : B.ncard ≤ n := (ncard_le_ncard hba (h.small _ ha)).trans_eq (h.rank_eq _ ha)
    have hi := ih (n - B.ncard) (by omega) (h.petals (B := B)) (inherit hp)
    rw [petals_ncard] at hi
    apply hlarge.not_ge
    exact (Nat.mul_le_mul_right _ hi).trans ((pow_add r _ _).symm.le.trans
      ((congrArg (r ^ ·) (Nat.sub_add_cancel hle)).le.trans hn.le))

/-- A sufficient bound on spread converts to a bound on the size of *all* families. -/
theorem Avoids.pow {r : ℕ} (hs : SpreadBound k r) (h : Avoids F n k) :
    F.ncard ≤ r ^ n :=
  h.pow_of_hereditary (fun _ => True) (fun _ => trivial)
    (fun hn hf ha _ => hs hn hf ha) trivial

end Erdos20
