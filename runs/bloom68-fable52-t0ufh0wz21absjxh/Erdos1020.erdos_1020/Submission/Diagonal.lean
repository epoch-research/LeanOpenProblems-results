import Submission.Universal

/-!
# Erdős 1020: Pascal-type recursion for `f` and reduction to the diagonal `n = r*k+1`

* `f_pascal`: `f (n+1) r k ≤ f n r k + f n (r-1) k` whenever `r*k ≤ n+1` (shifting).
* `star_step`: the "star" bound `n.choose r - (n-k+1).choose r` propagates from `n` to `n+1`.
* `erdos_1020_of_diagonal`: for a fixed `k`, the conjecture follows from the star bound on the
  diagonal `n = r*k+1` (all `r ≥ 3`).  This hypothesis is exactly the conjecture on the diagonal
  for `k = 3, 4` (it is provable for `k ≤ 2`, and false for `k ≥ 5`, where the clique wins at
  `n = r*k+1` for small `r`).  It is a CONDITIONAL statement and does not settle the conjecture.
-/

namespace Erdos1020

open Finset

/-- a uniform family on `range n ⊆ ℕ` without a `t`-matching has at most `f n k t` members -/
lemma nat_card_le_f {n k t : ℕ} (F : Finset (Finset ℕ))
    (hsz : ∀ A ∈ F, A.card = k ∧ A ⊆ range n) (hM : NoMatching F t) : F.card ≤ f n k t := by
  classical
  let e : Fin n ↪ ℕ := Fin.valEmbedding
  have hcard := card_pull e F (fun A hA x hx => ⟨⟨x, mem_range.mp ((hsz A hA).2 hx)⟩, rfl⟩)
  rw [← hcard]
  apply card_le_f
  · intro B hB
    have h2 := (hsz _ (mem_filter.mp hB).2).1
    rwa [card_map] at h2
  · intro ℳ hℳ hc hpd
    apply hM (ℳ.image (fun B => B.map e))
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
      exact (mem_filter.mp (hℳ hB)).2
    · rw [card_image_of_injective _ (Finset.map_injective e), hc]
    · intro A hA A' hA' hne
      obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hA)
      obtain ⟨B', hB', rfl⟩ := mem_image.mp (mem_coe.mp hA')
      have hBB : B ≠ B' := fun h => hne (by rw [h])
      exact (disjoint_map e).mpr (hpd (mem_coe.mpr hB) (mem_coe.mpr hB') hBB)

/-- Pascal-type recursion for `f`. -/
theorem f_pascal (r n k : ℕ) (hr : 2 ≤ r) (hk : 0 < k) (hn : r * k ≤ n + 1) :
    f (n + 1) r k ≤ f n r k + f n (r - 1) k := by
  apply f_le
  intro 𝒜 hsz hM
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  obtain ⟨F, hc, hszF, hMF⟩ := fin_to_nat 𝒜 hsz hM
  obtain ⟨G, hszG, hMG, hcG, -, hS⟩ := exists_shifted F r (n + 1) (s + 1) hszF hMF
  have hsh := hS.isShifted
  rw [← hc, ← hcG]
  have h0 : (G.filter (fun A => n ∉ A)).card ≤ f n r (s + 1) := by
    apply nat_card_le_f
    · intro A hA
      obtain ⟨hAG, hnA⟩ := mem_filter.mp hA
      refine ⟨(hszG A hAG).1, ?_⟩
      intro x hx
      have := mem_range.mp ((hszG A hAG).2 hx)
      have hne : x ≠ n := fun h => hnA (h ▸ hx)
      exact mem_range.mpr (by omega)
    · intro ℳ hℳ hc' hpd
      exact hMG ℳ (hℳ.trans (filter_subset _ _)) hc' hpd
  have h1 : ((G.filter (fun A => n ∈ A)).image (fun A => A.erase n)).card ≤
      f n (r - 1) (s + 1) := by
    apply nat_card_le_f
    · intro B hB
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
      obtain ⟨hAG, hnA⟩ := mem_filter.mp hA
      refine ⟨by rw [card_erase_of_mem hnA, (hszG A hAG).1], ?_⟩
      intro x hx
      have hx' := mem_erase.mp hx
      have := mem_range.mp ((hszG A hAG).2 hx'.2)
      have := hx'.1
      exact mem_range.mpr (by omega)
    · exact noMatching_link hsh hszG (by rw [Nat.mul_comm]; exact hn) (by omega) hMG
  have hcard : G.card = (G.filter (fun A => n ∉ A)).card +
      ((G.filter (fun A => n ∈ A)).image (fun A => A.erase n)).card := by
    rw [card_image_of_injOn]
    · have h := card_filter_add_card_filter_not (s := G) (p := fun A => n ∈ A)
      rw [add_comm]
      exact h.symm
    · intro A hA A' hA' h
      have hA := (mem_filter.mp (mem_coe.mp hA)).2
      have hA' := (mem_filter.mp (mem_coe.mp hA')).2
      have h : A.erase n = A'.erase n := h
      rw [← insert_erase hA, ← insert_erase hA', h]
  omega

/-- the star bound propagates from `n` to `n+1` -/
theorem star_step (r n k : ℕ) (hr : 2 ≤ r) (hk : 0 < k) (hn : r * k ≤ n + 1)
    (h1 : f n r k ≤ n.choose r - (n - k + 1).choose r)
    (h2 : f n (r - 1) k ≤ n.choose (r - 1) - (n - k + 1).choose (r - 1)) :
    f (n + 1) r k ≤ (n + 1).choose r - (n + 1 - k + 1).choose r := by
  have hp := f_pascal r n k hr hk hn
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h2 hp
  have hkn : k ≤ n := by
    have h3 : 2 * k ≤ (r' + 1) * k := Nat.mul_le_mul_right k hr
    omega
  have e1 : n + 1 - k + 1 = (n - k + 1) + 1 := by omega
  rw [e1, Nat.choose_succ_succ', Nat.choose_succ_succ']
  have m1 : (n - k + 1).choose r' ≤ n.choose r' := Nat.choose_le_choose r' (by omega)
  have m2 : (n - k + 1).choose (r' + 1) ≤ n.choose (r' + 1) :=
    Nat.choose_le_choose (r' + 1) (by omega)
  omega

/-- upper bound in Frankl's range, for every uniformity `r ≥ 2` -/
theorem f_le_frankl (r n k : ℕ) (hr : 2 ≤ r) (hk : 0 < k)
    (hn : (2 * k - 1) * r ≤ n + (k - 1)) :
    f n r k ≤ n.choose r - (n - k + 1).choose r := by
  apply f_le
  intro 𝒜 hsz hM
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  have hn' : (2 * s + 1) * r ≤ n + s := by
    have h1 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
    rw [h1] at hn
    simpa using hn
  have h := frankl_fin s r n hr hn' 𝒜 hsz hM
  have h3 : (2 * s + 1) * 2 ≤ (2 * s + 1) * r := Nat.mul_le_mul_left _ hr
  have e : n - (s + 1) + 1 = n - s := by omega
  rw [e]
  exact h

theorem star_of_diagonal (k : ℕ) (hk : 0 < k)
    (hdiag : ∀ r, 3 ≤ r →
      f (r * k + 1) r k ≤ (r * k + 1).choose r - (r * k + 1 - k + 1).choose r) :
    ∀ r, 2 ≤ r → ∀ n, r * k + 1 ≤ n → 3 * k - 1 ≤ n →
      f n r k ≤ n.choose r - (n - k + 1).choose r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro n hn1 hn2
    apply f_le_frankl 2 n k le_rfl hk
    omega
  | succ r hr ih =>
    intro n hn1 hn2
    induction n, hn1 using Nat.le_induction with
    | base => exact hdiag (r + 1) (by omega)
    | succ n hn ihn =>
      have h3k : 3 * k ≤ (r + 1) * k := Nat.mul_le_mul_right k (by omega)
      have hrk : r * k ≤ (r + 1) * k := Nat.mul_le_mul_right k (by omega)
      apply star_step (r + 1) n k (by omega) hk (by omega)
      · exact ihn (by omega)
      · rw [Nat.add_sub_cancel]
        exact ih n (by omega) (by omega)

/-- For a fixed `k`, the conjecture follows from the star bound on the diagonal `n = r*k+1`.
(Non-vacuous for `k ≤ 4`; for `k = 3, 4` the hypothesis is the conjecture on the diagonal.) -/
theorem erdos_1020_of_diagonal (k : ℕ) (hk : 0 < k)
    (hdiag : ∀ r, 3 ≤ r →
      f (r * k + 1) r k ≤ (r * k + 1).choose r - (r * k + 1 - k + 1).choose r)
    (r : ℕ) (hr : 3 ≤ r) (n : ℕ) (hrk : r * k - 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  have h3k : 3 * k ≤ r * k := Nat.mul_le_mul_right k hr
  rcases Nat.lt_or_ge n (r * k + 1) with hlt | hge
  · have hcase : n = r * k - 1 ∨ n = r * k := by omega
    rcases hcase with h' | h'
    · exact erdos_1020_of_eq r hr n k hk h'
    · exact erdos_1020_kleitman r hr n k hk h'
  · apply le_antisymm
    · exact le_trans (star_of_diagonal k hk hdiag r (by omega) n hge (by omega))
        (le_max_right _ _)
    · exact lower_bound r hr n k hk hrk

end Erdos1020
