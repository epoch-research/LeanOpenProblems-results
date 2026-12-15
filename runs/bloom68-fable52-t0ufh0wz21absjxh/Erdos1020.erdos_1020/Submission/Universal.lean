import Submission.Frankl

/-!
# Erdős 1020: Frankl's universal upper bound

For every `n ≥ r*k` (in particular in the whole range that is still open) we prove
`f n r k ≤ (k-1) * (n-1).choose (r-1)`  (P. Frankl, 1987).  Together with `lower_bound`
this gives machine-checked two-sided bounds for `f` everywhere.  The bound is exact only for
`n = r*k`; it does NOT settle the conjecture.
-/

namespace Erdos1020

open Finset

/-- transfer of a family on `Fin n` to a family on `ℕ` -/
lemma fin_to_nat {n k t : ℕ} (𝒜 : Finset (Finset (Fin n))) (hsz : ∀ A ∈ 𝒜, A.card = k)
    (hM : ∀ ℳ ⊆ 𝒜, ℳ.card = t → ¬ (ℳ : Set (Finset (Fin n))).PairwiseDisjoint id) :
    ∃ F : Finset (Finset ℕ), F.card = 𝒜.card ∧ (∀ A ∈ F, A.card = k ∧ A ⊆ range n) ∧
      NoMatching F t := by
  classical
  let e : Fin n ↪ ℕ := Fin.valEmbedding
  have hinj : Function.Injective (fun A : Finset (Fin n) => A.map e) := Finset.map_injective e
  refine ⟨𝒜.image (fun A => A.map e), card_image_of_injective _ hinj, ?_, ?_⟩
  · intro A hA
    obtain ⟨A', hA', rfl⟩ := mem_image.mp hA
    refine ⟨by rw [card_map]; exact hsz A' hA', ?_⟩
    intro x hx
    obtain ⟨y, -, rfl⟩ := mem_map.mp hx
    exact mem_range.mpr y.isLt
  · intro ℳ hℳ hc hpd
    apply hM (𝒜.filter (fun A => A.map e ∈ ℳ))
    · exact filter_subset _ _
    · rw [← hc]
      apply Finset.card_bij (fun A _ => A.map e)
      · intro A hA; exact (mem_filter.mp hA).2
      · intro A _ A' _ h; exact hinj h
      · intro B hB
        obtain ⟨A, hA, rfl⟩ := mem_image.mp (hℳ hB)
        exact ⟨A, mem_filter.mpr ⟨hA, hB⟩, rfl⟩
    · intro A hA A' hA' hne
      have hA1 := (mem_filter.mp (mem_coe.mp hA)).2
      have hA1' := (mem_filter.mp (mem_coe.mp hA')).2
      have hd := hpd (mem_coe.mpr hA1) (mem_coe.mpr hA1') (fun h => hne (hinj h))
      exact (disjoint_map e).mp hd

/-- Kleitman's bound for families on `ℕ` -/
lemma kleitman_nat (s k : ℕ) (hk : 1 ≤ k) (F : Finset (Finset ℕ))
    (hsz : ∀ A ∈ F, A.card = k ∧ A ⊆ range ((s + 1) * k)) (hM : NoMatching F (s + 1)) :
    F.card * (s + 1) ≤ s * ((s + 1) * k).choose k := by
  classical
  let e : Fin ((s + 1) * k) ↪ ℕ := Fin.valEmbedding
  have hcard := card_pull e F (fun A hA x hx => ⟨⟨x, mem_range.mp ((hsz A hA).2 hx)⟩, rfl⟩)
  have eq : Fin (s + 1) × Fin k ≃ Fin ((s + 1) * k) := finProdFinEquiv
  have h1 := kleitman_aux eq (by omega) (by omega)
    (univ.filter (fun B : Finset (Fin ((s + 1) * k)) => B.map e ∈ F))
    (fun B hB => by
      have h2 := (hsz _ (mem_filter.mp hB).2).1
      rwa [card_map] at h2)
    (fun ℳ hℳ hc hpd => by
      apply hM (ℳ.image (fun B => B.map e))
      · intro A hA
        obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
        exact (mem_filter.mp (hℳ hB)).2
      · rw [card_image_of_injective _ (Finset.map_injective e), hc]
      · intro A hA A' hA' hne
        obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hA)
        obtain ⟨B', hB', rfl⟩ := mem_image.mp (mem_coe.mp hA')
        have hBB : B ≠ B' := fun h => hne (by rw [h])
        exact (disjoint_map e).mpr (hpd (mem_coe.mpr hB) (mem_coe.mpr hB') hBB))
  rw [hcard] at h1
  simpa using h1

lemma pascal' (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (n - 1).choose (k - 1) + (n - 1).choose (k - 1 - 1) = n.choose (k - 1) := by
  obtain ⟨n'', rfl⟩ : ∃ n'', n = n'' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 2 := ⟨k - 2, by omega⟩
  have e1 : k'' + 2 - 1 = k'' + 1 := by omega
  have e2 : k'' + 1 - 1 = k'' := by omega
  have e3 : n'' + 1 - 1 = n'' := by omega
  rw [e1, e2, e3, Nat.choose_succ_succ]
  ring

theorem universal_aux (s : ℕ) : ∀ (n k : ℕ) (F : Finset (Finset ℕ)), 1 ≤ k →
    (s + 1) * k ≤ n → (∀ A ∈ F, A.card = k ∧ A ⊆ range n) → IsShifted F →
    NoMatching F (s + 1) → F.card ≤ s * (n - 1).choose (k - 1) := by
  intro n
  induction n with
  | zero =>
    intro k F hk hn _ _ _
    have h1 : 1 ≤ (s + 1) * k := Nat.mul_pos (by omega) (by omega)
    omega
  | succ n' ih =>
    intro k F hk hn hsz hsh hM
    rw [Nat.add_sub_cancel]
    by_cases hk1 : k = 1
    · subst hk1
      have h2 : F.card ≤ s := by
        by_contra hcon
        obtain ⟨ℳ, hℳ, hc⟩ := exists_subset_card_eq (show s + 1 ≤ F.card by omega)
        apply hM ℳ hℳ hc
        intro X hX Y hY hne
        have hd : Disjoint X Y := by
          obtain ⟨x, rfl⟩ := card_eq_one.mp (hsz X (hℳ hX)).1
          obtain ⟨y, rfl⟩ := card_eq_one.mp (hsz Y (hℳ hY)).1
          rw [disjoint_singleton]
          intro h; exact hne (by rw [h])
        exact hd
      simpa using h2
    by_cases hbase : n' + 1 = (s + 1) * k
    · have hK := kleitman_nat s k hk F (by rw [← hbase]; exact hsz) hM
      rw [← hbase] at hK
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hid := Nat.add_one_mul_choose_eq n' k'
      rw [Nat.add_sub_cancel]
      have h3 : F.card * ((s + 1) * (k' + 1)) ≤ (s * n'.choose k') * ((s + 1) * (k' + 1)) := by
        calc F.card * ((s + 1) * (k' + 1)) = (F.card * (s + 1)) * (k' + 1) := by ring
          _ ≤ (s * (n' + 1).choose (k' + 1)) * (k' + 1) := Nat.mul_le_mul_right _ hK
          _ = s * ((n' + 1).choose (k' + 1) * (k' + 1)) := by ring
          _ = s * ((n' + 1) * n'.choose k') := by rw [hid]
          _ = (s * n'.choose k') * ((s + 1) * (k' + 1)) := by rw [hbase]; ring
      exact Nat.le_of_mul_le_mul_right h3 (Nat.mul_pos (by omega) (by omega))
    · have hn' : (s + 1) * k ≤ n' := by omega
      have hn1 : 1 ≤ n' := by
        have h1 : 1 ≤ (s + 1) * k := Nat.mul_pos (by omega) (by omega)
        omega
      have h0 : (F.filter (fun A => n' ∉ A)).card ≤ s * (n' - 1).choose (k - 1) := by
        apply ih k _ hk hn'
        · intro A hA
          obtain ⟨hAG, hnA⟩ := mem_filter.mp hA
          refine ⟨(hsz A hAG).1, ?_⟩
          intro x hx
          have := mem_range.mp ((hsz A hAG).2 hx)
          have hne : x ≠ n' := fun h => hnA (h ▸ hx)
          exact mem_range.mpr (by omega)
        · intro A hA i j hij hj hi
          obtain ⟨hAG, hnA⟩ := mem_filter.mp hA
          refine mem_filter.mpr ⟨hsh A hAG i j hij hj hi, ?_⟩
          intro h
          rcases mem_insert.mp h with h | h
          · have := mem_range.mp ((hsz A hAG).2 hj)
            omega
          · exact hnA (mem_of_mem_erase h)
        · intro ℳ hℳ hc hpd
          exact hM ℳ (hℳ.trans (filter_subset _ _)) hc hpd
      have h1 : ((F.filter (fun A => n' ∈ A)).image (fun A => A.erase n')).card ≤
          s * (n' - 1).choose (k - 1 - 1) := by
        apply ih (k - 1) _ (by omega) (le_trans (Nat.mul_le_mul_left _ (Nat.sub_le k 1)) hn')
        · intro B hB
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
          obtain ⟨hAG, hnA⟩ := mem_filter.mp hA
          refine ⟨by rw [card_erase_of_mem hnA, (hsz A hAG).1], ?_⟩
          intro x hx
          have hx' := mem_erase.mp hx
          have := mem_range.mp ((hsz A hAG).2 hx'.2)
          have := hx'.1
          exact mem_range.mpr (by omega)
        · intro B hB i j hij hj hi
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
          obtain ⟨hAG, hnA⟩ := mem_filter.mp hA
          have hj' := mem_erase.mp hj
          have hjlt := mem_range.mp ((hsz A hAG).2 hj'.2)
          have hi' : i ∉ A := fun h => hi (mem_erase.mpr ⟨by omega, h⟩)
          have hnew := hsh A hAG i j hij hj'.2 hi'
          have hjn := hj'.1
          refine mem_image.mpr ⟨insert i (A.erase j), mem_filter.mpr ⟨hnew, ?_⟩, ?_⟩
          · exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => hjn h.symm, hnA⟩)
          · ext x
            simp only [mem_erase, mem_insert]
            constructor
            · rintro ⟨hxn, h | ⟨hxj, hxA⟩⟩
              · exact Or.inl h
              · exact Or.inr ⟨hxj, hxn, hxA⟩
            · rintro (h | ⟨hxj, hxn, hxA⟩)
              · exact ⟨by omega, Or.inl h⟩
              · exact ⟨hxn, Or.inr ⟨hxj, hxA⟩⟩
        · exact noMatching_link hsh hsz hn hk hM
      have hcard : F.card = (F.filter (fun A => n' ∉ A)).card +
          ((F.filter (fun A => n' ∈ A)).image (fun A => A.erase n')).card := by
        rw [card_image_of_injOn]
        · have h := card_filter_add_card_filter_not (s := F) (p := fun A => n' ∈ A)
          rw [add_comm]
          exact h.symm
        · intro A hA A' hA' h
          have hA := (mem_filter.mp (mem_coe.mp hA)).2
          have hA' := (mem_filter.mp (mem_coe.mp hA')).2
          have h : A.erase n' = A'.erase n' := h
          rw [← insert_erase hA, ← insert_erase hA', h]
      have hpas := pascal' n' k hn1 (by omega)
      calc F.card = _ := hcard
        _ ≤ s * (n' - 1).choose (k - 1) + s * (n' - 1).choose (k - 1 - 1) :=
          Nat.add_le_add h0 h1
        _ = s * ((n' - 1).choose (k - 1) + (n' - 1).choose (k - 1 - 1)) := by ring
        _ = s * n'.choose (k - 1) := by rw [hpas]

/-- Frankl's universal bound on `ℕ`. -/
theorem universal_nat (s k n : ℕ) (hk : 1 ≤ k) (hn : (s + 1) * k ≤ n)
    (F : Finset (Finset ℕ)) (hsz : ∀ A ∈ F, A.card = k ∧ A ⊆ range n)
    (hM : NoMatching F (s + 1)) : F.card ≤ s * (n - 1).choose (k - 1) := by
  obtain ⟨G, hszG, hMG, hc, -, hS⟩ := exists_shifted F k n (s + 1) hsz hM
  rw [← hc]
  exact universal_aux s n k G hk hn hszG hS.isShifted hMG

/-- **Frankl's universal bound** for `f`: valid for every `n ≥ r*k`. -/
theorem f_le_universal (r n k : ℕ) (hr : 1 ≤ r) (hk : 0 < k) (hn : r * k ≤ n) :
    f n r k ≤ (k - 1) * (n - 1).choose (r - 1) := by
  apply f_le
  intro 𝒜 hsz hM
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  obtain ⟨F, hc, hszF, hMF⟩ := fin_to_nat 𝒜 hsz hM
  rw [← hc]
  have h := universal_nat s r n hr (by rw [Nat.mul_comm]; exact hn) F hszF hMF
  simpa using h

/-- Two-sided bounds for `f`, valid for all parameters of the conjecture with `n ≥ r*k`. -/
theorem erdos_1020_bounds (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hn : r * k ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k ∧
      f n r k ≤ (k - 1) * (n - 1).choose (r - 1) :=
  ⟨lower_bound r hr n k hk (by omega), f_le_universal r n k (by omega) hk hn⟩

end Erdos1020
