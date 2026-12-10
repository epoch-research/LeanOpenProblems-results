import FormalConjecturesUtil

/-! Deterministic degree-capped proxy pools for sparse intercluster boundaries. -/

namespace Erdos184Prep
open Finset
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I]

lemma capped_pool_single (A : Finset (Sym2 V)) (L M : ℕ) :
    ∃ P : Finset (Sym2 V), P ⊆ A ∧ P.card ≤ M ∧
      (∀ v : V, (P.filter (fun e => v ∈ e)).card ≤ L) ∧
      (P.card < M → ∀ e ∈ A, e ∉ P → ∃ v ∈ e, (P.filter (fun f => v ∈ f)).card = L) := by
  classical
  let Q := A.powerset.filter (fun P => P.card ≤ M ∧ ∀ v : V, (P.filter (fun e => v ∈ e)).card ≤ L)
  have qspec (P : Finset (Sym2 V)) : P ∈ Q ↔ P ⊆ A ∧ P.card ≤ M ∧ ∀ v : V, (P.filter (fun e => v ∈ e)).card ≤ L := by simp [Q]
  have qne : Q.Nonempty := ⟨∅, (qspec _).mpr (by simp)⟩
  obtain ⟨P, hp, hmax⟩ := Q.exists_max_image card qne
  obtain ⟨hPA,hPM,hPL⟩ := (qspec P).mp hp
  refine ⟨P,hPA,hPM,hPL,?_⟩
  intro hm e he hnew
  by_contra! hn
  have hins : insert e P ∈ Q := (qspec _).mpr ⟨insert_subset he hPA, by simpa [hnew] using hm, by
    intro v
    by_cases hv : v ∈ e
    · have ht := hn v hv
      have hb := hPL v
      simp only [Finset.filter_insert, hv, if_true, card_insert_of_notMem (fun h => hnew (mem_filter.mp h).1)]
      omega
    · simpa [filter_insert, hv] using hPL v⟩
  have h := hmax _ hins
  simp [hnew] at h

lemma sum_incidence_card_le_two (P : Finset (Sym2 V)) :
    ∑ v : V, (P.filter (fun e => v ∈ e)).card ≤ 2 * P.card := by
  classical
  have hsum : ∑ v : V, (P.filter (fun e => v ∈ e)).card = ∑ e ∈ P, e.toFinset.card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro e he
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, Sym2.mem_toFinset]
  rw [hsum]
  calc
    _ ≤ ∑ _e ∈ P, 2 := by
      apply sum_le_sum
      intro e he
      rw [Sym2.card_toFinset]
      split <;> decide
    _ = _ := by simp [Nat.mul_comm]

/-- Cut off the number and the maximum degree of each of the candidate edge sets.
Outside one small set `Z`, the untruncated pools lose no edges. -/
lemma capped_proxy_pools (A : I → Finset (Sym2 V)) (L M : ℕ) :
    ∃ (P : I → Finset (Sym2 V)) (Z : Finset V),
      (∀ i, P i ⊆ A i) ∧ (∀ i, (P i).card ≤ M) ∧
      (∀ i (v : V), ((P i).filter (fun e => v ∈ e)).card ≤ L) ∧
      Z.card * L ≤ 2 * Fintype.card I * M ∧
      ∀ i, (P i).card < M → ∀ e ∈ A i, e ∉ P i → ∃ v ∈ e, v ∈ Z := by
  classical
  choose P hPA hPM hPL hp using (fun i => capped_pool_single (A i) L M)
  let T (i : I) := univ.filter (fun v : V => ((P i).filter (fun e => v ∈ e)).card = L)
  let Z := univ.biUnion T
  refine ⟨P, Z, hPA, hPM, hPL, ?_, ?_⟩
  · calc
      Z.card * L ≤ (∑ i, (T i).card) * L := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ i, (T i).card * L  := Finset.sum_mul _ _ _
      _ ≤ ∑ _ : I, 2 * M := by
        apply sum_le_sum
        intro i _
        calc
          (T i).card * L = ∑ _ ∈ T i, L := by simp
          _ = ∑ v ∈ T i, ((P i).filter (fun e => v ∈ e)).card := by
            exact sum_congr rfl (fun _ h => (mem_filter.mp h).2.symm)
          _ ≤ ∑ v : V, ((P i).filter (fun e => v ∈ e)).card := by
            exact sum_le_sum_of_subset (subset_univ _)
          _ ≤ 2 * (P i).card := sum_incidence_card_le_two _
          _ ≤ 2 * M := Nat.mul_le_mul_left _ (hPM i)
      _ = 2 * Fintype.card I * M := by simp [mul_left_comm, mul_assoc]
  · intro i hi e he hem
    obtain ⟨v, hve, hv⟩ := hp i hi e he hem
    exact ⟨v, hve, mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hv⟩⟩⟩

end Erdos184Prep
