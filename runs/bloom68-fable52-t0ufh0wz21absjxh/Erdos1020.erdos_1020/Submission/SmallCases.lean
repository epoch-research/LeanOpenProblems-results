import Submission.LowerBound

/-!
# Erdős 1020: the cases that are known and easy

* `f_le` : transfer principle from finset families to `f`.
* `erdos_1020_of_eq` : the case `n = r*k - 1`.
* `erdos_1020_k1` : the case `k = 1`.
* `erdos_1020_k2` : the case `k = 2` (Erdős–Ko–Rado, from Mathlib).

The general upper bound (the Erdős Matching Conjecture) is NOT proved here.
-/

namespace Erdos1020

open Finset

/-- Transfer: an upper bound valid for all `r`-uniform finset families without a `k`-matching
bounds `f n r k`. -/
lemma f_le {n r k B : ℕ}
    (h : ∀ 𝒜 : Finset (Finset (Fin n)), (∀ s ∈ 𝒜, s.card = r) →
      (∀ ℳ ⊆ 𝒜, ℳ.card = k → ¬ (ℳ : Set (Finset (Fin n))).PairwiseDisjoint id) →
      𝒜.card ≤ B) :
    f n r k ≤ B := by
  classical
  unfold f
  apply csSup_le'
  rintro m ⟨H, -, hE, hM, rfl⟩
  let 𝒜 : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun s => (s : Set (Fin n)) ∈ H.edgeSet)
  have hmem : ∀ s : Finset (Fin n), s ∈ 𝒜 ↔ (s : Set (Fin n)) ∈ H.edgeSet := by
    intro s
    simp [𝒜]
  have hinj : Function.Injective (fun s : Finset (Fin n) => (s : Set (Fin n))) :=
    Finset.coe_injective
  have himg : (fun s : Finset (Fin n) => (s : Set (Fin n))) '' (𝒜 : Set (Finset (Fin n)))
      = H.edgeSet := by
    ext e
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (hmem s).mp (Finset.mem_coe.mp hs)
    · intro he
      refine ⟨(Set.toFinite e).toFinset, ?_, Set.Finite.coe_toFinset _⟩
      rw [Finset.mem_coe, hmem, Set.Finite.coe_toFinset]
      exact he
  have hcard : H.edgeSet.ncard = 𝒜.card := by
    rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  rw [hcard]
  apply h
  · intro s hs
    have h1 := hE _ ((hmem s).mp hs)
    rwa [Set.ncard_coe_finset] at h1
  · intro ℳ hℳ hk hdisj
    apply hM
    refine ⟨(fun s : Finset (Fin n) => (s : Set (Fin n))) '' (ℳ : Set (Finset (Fin n))),
      ?_, ?_, ?_⟩
    · rw [← himg]
      exact Set.image_mono (Finset.coe_subset.mpr hℳ)
    · rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hk]
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      have hab' : a ≠ b := fun h => hab (by rw [h])
      have h2 := hdisj ha hb hab'
      simp only [Function.onFun, id] at h2 ⊢
      exact Finset.disjoint_coe.mpr h2

/-- Trivial bound: at most `n.choose r` edges. -/
lemma f_le_choose (n r k : ℕ) : f n r k ≤ n.choose r := by
  apply f_le
  intro 𝒜 hr _
  have hsub : 𝒜 ⊆ (Finset.univ : Finset (Fin n)).powersetCard r := by
    intro s hs
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hr s hs⟩
  have h := Finset.card_le_card hsub
  simpa [Finset.card_powersetCard] using h

/-- Erdős 1020 in the boundary case `n = r*k - 1`. -/
theorem erdos_1020_of_eq (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hn : n = r * k - 1) :
    f n r k = max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  apply le_antisymm
  · calc f n r k ≤ n.choose r := f_le_choose n r k
      _ = (r * k - 1).choose r := by rw [hn]
      _ ≤ _ := le_max_left _ _
  · exact lower_bound r hr n k hk (by omega)

/-- Erdős 1020 for `k = 1` (no edges at all). -/
theorem erdos_1020_k1 (r : ℕ) (hr : 3 ≤ r) (n : ℕ) (hrk : r * 1 - 1 ≤ n) :
    f n r 1 = max ((r * 1 - 1).choose r) (n.choose r - (n - 1 + 1).choose r) := by
  apply le_antisymm
  · have h0 : f n r 1 ≤ 0 := by
      apply f_le
      intro 𝒜 _ hM
      by_contra hne
      have hpos : 0 < 𝒜.card := by omega
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
      refine hM {s} (by simpa using hs) (by simp) ?_
      simp
    omega
  · exact lower_bound r hr n 1 (by norm_num) hrk

/-- Erdős 1020 for `k = 2`: this is the Erdős–Ko–Rado theorem. -/
theorem erdos_1020_k2 (r : ℕ) (hr : 3 ≤ r) (n : ℕ) (hrk : r * 2 - 1 ≤ n) :
    f n r 2 = max ((r * 2 - 1).choose r) (n.choose r - (n - 2 + 1).choose r) := by
  rcases Nat.eq_or_lt_of_le hrk with h | h
  · exact erdos_1020_of_eq r hr n 2 (by norm_num) h.symm
  · apply le_antisymm
    · have hEKR : f n r 2 ≤ (n - 1).choose (r - 1) := by
        apply f_le
        intro 𝒜 hsz hM
        apply Finset.erdos_ko_rado (𝒜 := 𝒜) (r := r)
        · intro a ha b hb hdis
          have ha' : a ∈ 𝒜 := Finset.mem_coe.mp ha
          have hb' : b ∈ 𝒜 := Finset.mem_coe.mp hb
          by_cases hab : a = b
          · subst hab
            have hae : a = ∅ := by simpa using hdis
            have hc := hsz a ha'
            rw [hae] at hc
            simp at hc
            omega
          · apply hM {a, b}
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact ha'
              · rw [Finset.mem_singleton.mp hx]; exact hb'
            · exact Finset.card_pair hab
            · intro x hx y hy hxy
              have hx' : x = a ∨ x = b := by simpa using hx
              have hy' : y = a ∨ y = b := by simpa using hy
              rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
              · exact absurd rfl hxy
              · exact hdis
              · exact hdis.symm
              · exact absurd rfl hxy
        · intro s hs
          exact hsz s (Finset.mem_coe.mp hs)
        · omega
      have hpascal : n.choose r - (n - 2 + 1).choose r = (n - 1).choose (r - 1) := by
        have hn : n - 2 + 1 = n - 1 := by omega
        rw [hn]
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
        simp [Nat.choose_succ_succ]
      rw [hpascal]
      exact le_trans hEKR (le_max_right _ _)
    · exact lower_bound r hr n 2 (by norm_num) hrk

end Erdos1020
