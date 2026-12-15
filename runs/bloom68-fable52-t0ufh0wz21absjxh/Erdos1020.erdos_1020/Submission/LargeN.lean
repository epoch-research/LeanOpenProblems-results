import Submission.Kleitman

/-!
# Erdős 1020 for large `n` (Erdős 1965 / Bollobás–Daykin–Erdős style argument)

If `n ≥ (k-1)^2 * r^3 + 1`, an `r`-uniform family on `n` points without `k` pairwise disjoint
members has at most `n.choose r - (n-k+1).choose r` members.
Proof: induction on the matching number, splitting on whether a vertex of large degree exists.
-/

namespace Erdos1020

open Finset

section LargeN

variable {α : Type*} [DecidableEq α]

/-- `F` has no `t` pairwise disjoint members. -/
def NoMatching (F : Finset (Finset α)) (t : ℕ) : Prop :=
  ∀ ℳ ⊆ F, ℳ.card = t → ¬ (ℳ : Set (Finset α)).PairwiseDisjoint id

lemma card_filter_superset_le (X T : Finset α) (k : ℕ) (hT : T ⊆ X) :
    ((X.powersetCard k).filter (fun A => T ⊆ A)).card ≤
      (X.card - T.card).choose (k - T.card) := by
  have h : ((X.powersetCard k).filter (fun A => T ⊆ A)).card ≤
      ((X \ T).powersetCard (k - T.card)).card := by
    apply Finset.card_le_card_of_injOn (fun A => A \ T)
    · intro A hA
      have hA' := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
      obtain ⟨hAX, hAk⟩ := Finset.mem_powersetCard.mp hA'.1
      apply Finset.mem_coe.mpr
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff hAX (Finset.Subset.refl T), ?_⟩
      rw [Finset.card_sdiff_of_subset hA'.2, hAk]
    · intro A hA B hB hAB
      have hA' := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
      have hB' := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
      have h1 : (A \ T) ∪ T = (B \ T) ∪ T := by
        have hAB' : A \ T = B \ T := hAB
        rw [hAB']
      rwa [Finset.sdiff_union_of_subset hA', Finset.sdiff_union_of_subset hB'] at h1
  rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hT] at h
  exact h

/-- degree bound -/
lemma card_filter_mem_le {X : Finset α} {F : Finset (Finset α)} {k : ℕ}
    (hF : F ⊆ X.powersetCard k) {v : α} (hv : v ∈ X) :
    (F.filter (fun A => v ∈ A)).card ≤ (X.card - 1).choose (k - 1) := by
  have h := card_filter_superset_le X {v} k (Finset.singleton_subset_iff.mpr hv)
  rw [Finset.card_singleton] at h
  refine le_trans (Finset.card_le_card ?_) h
  intro A hA
  obtain ⟨hAF, hvA⟩ := Finset.mem_filter.mp hA
  exact Finset.mem_filter.mpr ⟨hF hAF, Finset.singleton_subset_iff.mpr hvA⟩

/-- codegree bound -/
lemma card_filter_mem_mem_le {X : Finset α} {F : Finset (Finset α)} {k : ℕ}
    (hF : F ⊆ X.powersetCard k) {v u : α} (hv : v ∈ X) (hu : u ∈ X) (huv : u ≠ v) :
    (F.filter (fun A => v ∈ A ∧ u ∈ A)).card ≤ (X.card - 2).choose (k - 2) := by
  have hsub : ({v, u} : Finset α) ⊆ X := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv
    · rw [Finset.mem_singleton.mp hx]; exact hu
  have h := card_filter_superset_le X {v, u} k hsub
  rw [Finset.card_pair (Ne.symm huv)] at h
  refine le_trans (Finset.card_le_card ?_) h
  intro A hA
  obtain ⟨hAF, hvA, huA⟩ := Finset.mem_filter.mp hA
  refine Finset.mem_filter.mpr ⟨hF hAF, ?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hvA
  · rw [Finset.mem_singleton.mp hx]; exact huA

/-- vertex set of a family of `k`-sets has at most `card * k` elements -/
lemma card_biUnion_id_le {X : Finset α} {ℳ : Finset (Finset α)} {k : ℕ}
    (hℳ : ℳ ⊆ X.powersetCard k) : (ℳ.biUnion id).card ≤ ℳ.card * k := by
  refine le_trans Finset.card_biUnion_le ?_
  have hall : ∀ A ∈ ℳ, (id A).card = k := fun A hA => (Finset.mem_powersetCard.mp (hℳ hA)).2
  rw [Finset.sum_congr rfl hall]
  simp

/-- adding a set disjoint from the vertex set of a matching gives a bigger matching -/
lemma insert_matching {ℳ : Finset (Finset α)} {A : Finset α}
    (hℳ : (ℳ : Set (Finset α)).PairwiseDisjoint id)
    (hA : Disjoint A (ℳ.biUnion id)) (hne : A.Nonempty) :
    A ∉ ℳ ∧ ((insert A ℳ : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id := by
  have hdis : ∀ B ∈ ℳ, Disjoint A B := by
    intro B hB
    exact Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem id hB) hA
  have hnot : A ∉ ℳ := by
    intro hAℳ
    have := hdis A hAℳ
    rw [disjoint_self] at this
    exact hne.ne_empty this
  refine ⟨hnot, ?_⟩
  rw [Finset.coe_insert]
  rw [Set.pairwiseDisjoint_insert]
  refine ⟨hℳ, ?_⟩
  intro B hB _
  exact hdis B (Finset.mem_coe.mp hB)

omit [DecidableEq α] in
theorem large_aux (k : ℕ) (hk : 2 ≤ k) : ∀ (s : ℕ) (X : Finset α) (F : Finset (Finset α)),
    F ⊆ X.powersetCard k → NoMatching F (s + 1) → s ^ 2 * k ^ 3 + 1 ≤ X.card →
    F.card ≤ X.card.choose k - (X.card - s).choose k := by
  intro s
  induction s with
  | zero =>
    intro X F hF hM _
    have hFe : F = ∅ := by
      by_contra hne
      obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact hM {A} (by simpa using hA) (by simp) (by simp)
    simp [hFe]
  | succ s ih =>
    intro X F hF hM hX
    classical
    -- every member is nonempty
    have hne : ∀ A ∈ F, A.Nonempty := by
      intro A hA
      rw [← Finset.card_pos, (Finset.mem_powersetCard.mp (hF hA)).2]
      omega
    have hn1 : 1 ≤ X.card := by omega
    -- binomial facts
    have hpascal : X.card.choose k = (X.card - 1).choose (k - 1) + (X.card - 1).choose k := by
      obtain ⟨m, hm⟩ : ∃ m, X.card = m + 1 := ⟨X.card - 1, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
      rw [hm, hq]
      simp [Nat.choose_succ_succ']
    have hmono : (X.card - (s + 1)).choose k ≤ (X.card - 1).choose k :=
      Nat.choose_le_choose k (by omega)
    by_cases hbig : ∃ v ∈ X, (s + 1) * k * (X.card - 2).choose (k - 2)
        < (F.filter (fun A => v ∈ A)).card
    · -- Case 1: a vertex of large degree
      obtain ⟨v, hvX, hdeg⟩ := hbig
      have hF' : F.filter (fun A => v ∉ A) ⊆ (X.erase v).powersetCard k := by
        intro A hA
        obtain ⟨hAF, hvA⟩ := Finset.mem_filter.mp hA
        obtain ⟨hAX, hAk⟩ := Finset.mem_powersetCard.mp (hF hAF)
        rw [Finset.mem_powersetCard]
        refine ⟨?_, hAk⟩
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hvA (h ▸ hx), hAX hx⟩
      have hM' : NoMatching (F.filter (fun A => v ∉ A)) (s + 1) := by
        intro ℳ' hℳ' hcard hdisj
        have hℳF : ℳ' ⊆ F := fun A hA => (Finset.mem_filter.mp (hℳ' hA)).1
        have hvU : v ∉ ℳ'.biUnion id := by
          intro hv
          obtain ⟨B, hB, hvB⟩ := Finset.mem_biUnion.mp hv
          exact (Finset.mem_filter.mp (hℳ' hB)).2 hvB
        have hUX : ℳ'.biUnion id ⊆ X := by
          intro x hx
          obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
          exact (Finset.mem_powersetCard.mp (hF (hℳF hB))).1 hxB
        have hUcard : (ℳ'.biUnion id).card ≤ (s + 1) * k := by
          have := card_biUnion_id_le (X := X) (ℳ := ℳ') (k := k) (fun A hA => hF (hℳF hA))
          rwa [hcard] at this
        -- every edge at v meets U'
        have hcover : F.filter (fun A => v ∈ A) ⊆
            (ℳ'.biUnion id).biUnion (fun u => F.filter (fun A => v ∈ A ∧ u ∈ A)) := by
          intro A hA
          obtain ⟨hAF, hvA⟩ := Finset.mem_filter.mp hA
          by_contra hnot
          have hAdis : Disjoint A (ℳ'.biUnion id) := by
            rw [Finset.disjoint_left]
            intro u huA huU
            exact hnot (Finset.mem_biUnion.mpr ⟨u, huU, Finset.mem_filter.mpr ⟨hAF, hvA, huA⟩⟩)
          obtain ⟨hAnot, hins⟩ := insert_matching hdisj hAdis (hne A hAF)
          refine hM (insert A ℳ') ?_ ?_ hins
          · intro B hB
            rcases Finset.mem_insert.mp hB with rfl | hB
            · exact hAF
            · exact hℳF hB
          · rw [Finset.card_insert_of_notMem hAnot, hcard]
        have hle : (F.filter (fun A => v ∈ A)).card ≤
            (s + 1) * k * (X.card - 2).choose (k - 2) := by
          calc (F.filter (fun A => v ∈ A)).card
              ≤ ((ℳ'.biUnion id).biUnion (fun u => F.filter (fun A => v ∈ A ∧ u ∈ A))).card :=
                Finset.card_le_card hcover
            _ ≤ ∑ u ∈ ℳ'.biUnion id, (F.filter (fun A => v ∈ A ∧ u ∈ A)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _u ∈ ℳ'.biUnion id, (X.card - 2).choose (k - 2) := by
                apply Finset.sum_le_sum
                intro u hu
                exact card_filter_mem_mem_le hF hvX (hUX hu) (fun h => hvU (h ▸ hu))
            _ = (ℳ'.biUnion id).card * (X.card - 2).choose (k - 2) := by simp
            _ ≤ (s + 1) * k * (X.card - 2).choose (k - 2) := Nat.mul_le_mul_right _ hUcard
        omega
      have hXe : (X.erase v).card = X.card - 1 := Finset.card_erase_of_mem hvX
      have hsize : s ^ 2 * k ^ 3 + 1 ≤ (X.erase v).card := by
        rw [hXe]
        have h1 : s ^ 2 * k ^ 3 + 1 ≤ (s + 1) ^ 2 * k ^ 3 := by
          have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ (by omega)
          nlinarith
        omega
      have hrec := ih (X.erase v) (F.filter (fun A => v ∉ A)) hF' hM' hsize
      rw [hXe] at hrec
      have hdegle := card_filter_mem_le hF hvX
      have hsplit := Finset.card_filter_add_card_filter_not (s := F) (p := fun A => v ∈ A)
      have hsub : X.card - 1 - s = X.card - (s + 1) := by omega
      rw [hsub] at hrec
      omega
    · -- Case 2: all degrees are small
      push Not at hbig
      -- a maximum matching
      let Pm : Finset (Finset (Finset α)) :=
        F.powerset.filter (fun ℳ => (ℳ : Set (Finset α)).PairwiseDisjoint id)
      have hPmne : Pm.Nonempty := ⟨∅, by simp [Pm]⟩
      obtain ⟨ℳ₀, hℳ₀, hmax⟩ := Finset.exists_max_image Pm Finset.card hPmne
      have hℳ₀F : ℳ₀ ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hℳ₀).1
      have hℳ₀d : (ℳ₀ : Set (Finset α)).PairwiseDisjoint id := (Finset.mem_filter.mp hℳ₀).2
      have hcard₀ : ℳ₀.card ≤ s + 1 := by
        by_contra hgt
        obtain ⟨ℳ₁, hℳ₁, hc₁⟩ := Finset.exists_subset_card_eq (s := ℳ₀) (n := s + 1 + 1)
          (by omega)
        exact hM ℳ₁ (hℳ₁.trans hℳ₀F) hc₁ (hℳ₀d.subset (Finset.coe_subset.mpr hℳ₁))
      have hUX : ℳ₀.biUnion id ⊆ X := by
        intro x hx
        obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_powersetCard.mp (hF (hℳ₀F hB))).1 hxB
      have hUcard : (ℳ₀.biUnion id).card ≤ (s + 1) * k := by
        have h1 := card_biUnion_id_le (X := X) (ℳ := ℳ₀) (k := k) (fun A hA => hF (hℳ₀F hA))
        exact le_trans h1 (Nat.mul_le_mul_right k hcard₀)
      have hcover : F ⊆ (ℳ₀.biUnion id).biUnion (fun u => F.filter (fun A => u ∈ A)) := by
        intro A hAF
        by_contra hnot
        have hAdis : Disjoint A (ℳ₀.biUnion id) := by
          rw [Finset.disjoint_left]
          intro u huA huU
          exact hnot (Finset.mem_biUnion.mpr ⟨u, huU, Finset.mem_filter.mpr ⟨hAF, huA⟩⟩)
        obtain ⟨hAnot, hins⟩ := insert_matching hℳ₀d hAdis (hne A hAF)
        have hin : insert A ℳ₀ ∈ Pm := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hins⟩
          intro B hB
          rcases Finset.mem_insert.mp hB with rfl | hB
          · exact hAF
          · exact hℳ₀F hB
        have := hmax _ hin
        rw [Finset.card_insert_of_notMem hAnot] at this
        omega
      have hFle : F.card ≤ (s + 1) * k * ((s + 1) * k * (X.card - 2).choose (k - 2)) := by
        calc F.card
            ≤ ((ℳ₀.biUnion id).biUnion (fun u => F.filter (fun A => u ∈ A))).card :=
              Finset.card_le_card hcover
          _ ≤ ∑ u ∈ ℳ₀.biUnion id, (F.filter (fun A => u ∈ A)).card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ ℳ₀.biUnion id, (s + 1) * k * (X.card - 2).choose (k - 2) := by
              apply Finset.sum_le_sum
              intro u hu
              exact hbig u (hUX hu)
          _ = (ℳ₀.biUnion id).card * ((s + 1) * k * (X.card - 2).choose (k - 2)) := by simp
          _ ≤ (s + 1) * k * ((s + 1) * k * (X.card - 2).choose (k - 2)) :=
              Nat.mul_le_mul_right _ hUcard
      -- (k-1) * C(n-1,k-1) = (n-1) * C(n-2,k-2)
      have hB1 : (X.card - 1) * (X.card - 2).choose (k - 2)
          = (X.card - 1).choose (k - 1) * (k - 1) := by
        have hX2 : 2 ≤ X.card := by
          have h1 : 1 ≤ (s + 1) ^ 2 * k ^ 3 := Nat.mul_pos (by positivity) (by positivity)
          omega
        have h := Nat.add_one_mul_choose_eq (X.card - 2) (k - 2)
        have e1 : X.card - 2 + 1 = X.card - 1 := by omega
        have e2 : k - 2 + 1 = k - 1 := by omega
        rw [e1, e2] at h
        exact h
      have hB2 : ((s + 1) * k) * ((s + 1) * k) * (k - 1) ≤ X.card - 1 := by
        have h1 : ((s + 1) * k) * ((s + 1) * k) * (k - 1) ≤ ((s + 1) * k) * ((s + 1) * k) * k :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : ((s + 1) * k) * ((s + 1) * k) * k = (s + 1) ^ 2 * k ^ 3 := by ring
        omega
      have hkey : F.card * (k - 1) ≤ (X.card - 1).choose (k - 1) * (k - 1) := by
        calc F.card * (k - 1)
            ≤ ((s + 1) * k * ((s + 1) * k * (X.card - 2).choose (k - 2))) * (k - 1) :=
              Nat.mul_le_mul_right _ hFle
          _ = (((s + 1) * k) * ((s + 1) * k) * (k - 1)) * (X.card - 2).choose (k - 2) := by ring
          _ ≤ (X.card - 1) * (X.card - 2).choose (k - 2) := Nat.mul_le_mul_right _ hB2
          _ = (X.card - 1).choose (k - 1) * (k - 1) := hB1
      have hFfinal : F.card ≤ (X.card - 1).choose (k - 1) :=
        Nat.le_of_mul_le_mul_right hkey (by omega)
      omega

end LargeN

/-- Erdős 1020 for all sufficiently large `n`: `n ≥ (k-1)^2 * r^3 + 1`. -/
theorem erdos_1020_large (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hrk : r * k - 1 ≤ n)
    (hn : (k - 1) ^ 2 * r ^ 3 + 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  apply le_antisymm
  · refine le_trans ?_ (le_max_right _ _)
    apply f_le
    intro 𝒜 hsz hM
    obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
    have hsub : 𝒜 ⊆ (Finset.univ : Finset (Fin n)).powersetCard r := by
      intro A hA
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsz A hA⟩
    have h := large_aux r (by omega) s (Finset.univ : Finset (Fin n)) 𝒜 hsub hM
      (by simpa using hn)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have h3 : 3 * (s + 1) ≤ r * (s + 1) := Nat.mul_le_mul_right _ hr
    have e : n - (s + 1) + 1 = n - s := by omega
    rw [e]
    exact h
  · exact lower_bound r hr n k hk hrk

end Erdos1020
