import FormalConjecturesUtil
import Submission.Partite
import Submission.Anchor

/-!
# Erdős Problem 20

*References:*
* [erdosproblems.com/20](https://www.erdosproblems.com/20)
* [Wikipedia](https://en.wikipedia.org/wiki/Sunflower_(mathematics))
* [ErRa60] Erdős, Paul and Rado, Richard. Intersection theorems for systems of sets.
  J. London Math. Soc. 35 (1960), 85--90.

-/
namespace Erdos20

/--
Let $f(n,k)$ be minimal such that every $F$ family of $n$-uniform sets with $|F| \ge f(n,k)$
contains a $k$-sunflower.
-/
noncomputable def f (n k : ℕ) : ℕ :=
  sInf {m | ∀ {α : Type}, ∀ (F : Set (Set α)),
    ((∀ f ∈ F, f.ncard = n) ∧ m ≤ F.ncard) → ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S}

/-- A bound on all finite counterexamples bounds the threshold in `f`. -/
theorem f_le_succ {n k b : ℕ} (hn : 0 < n)
    (hb : ∀ {α : Type} {F : Set (Set α)}, Avoids F n k → F.ncard ≤ b) :
    f n k ≤ b + 1 := by
  apply Nat.sInf_le
  intro α F h
  by_contra he
  have hf : F.Finite := Set.finite_of_ncard_pos (lt_of_lt_of_le (Nat.succ_pos b) h.2)
  have hsmall : ∀ A ∈ F, A.Finite := fun A ha =>
    Set.finite_of_ncard_pos ((h.1 A ha).symm ▸ hn : 0 < A.ncard)
  exact Nat.not_succ_le_self b (h.2.trans (hb ⟨hf, hsmall, h.1, he⟩))

/-- The classical factorial estimate in terms of the threshold used here. -/
theorem f_le_factorial {n k : ℕ} (hn : 0 < n) :
    f n k ≤ (k - 1) ^ n * n.factorial + 1 :=
  f_le_succ hn (fun h => h.factorial)

/-- The family of thresholds in the infimum defining `f` is nonempty at positive rank. -/
theorem Avoids.lt_f {α : Type} {F : Set (Set α)} {n k : ℕ} (h : Avoids F n k)
    (hn : 0 < n) : F.ncard < f n k := by
  let good : Set ℕ := {m | ∀ {β : Type}, ∀ (G : Set (Set β)),
      ((∀ A ∈ G, A.ncard = n) ∧ m ≤ G.ncard) → ∃ S ⊆ G, S.ncard = k ∧ IsSunflower S}
  have hg : good.Nonempty := by
    refine ⟨(k - 1) ^ n * n.factorial + 1, ?_⟩
    intro β G hg
    by_contra he
    have hf : G.Finite := Set.finite_of_ncard_pos (lt_of_lt_of_le (Nat.succ_pos _) hg.2)
    have hs : ∀ A ∈ G, A.Finite := fun A ha =>
      Set.finite_of_ncard_pos ((hg.1 A ha).symm ▸ hn : 0 < A.ncard)
    have ha : Avoids G n k := ⟨hf, hs, hg.1, he⟩
    exact Nat.not_succ_le_self _ (hg.2.trans ha.factorial)
  have hm : f n k ∈ good := Nat.sInf_mem hg
  exact lt_of_not_ge fun he => h.free (hm F ⟨h.rank_eq, he⟩)

/-- It suffices, and is necessary, to rule out arbitrarily spread sunflower-free families. -/
theorem iff_bounded_spread : (∃ c : ℕ → ℕ, ∀ n k, n > 0 → f n k < (c k) ^ n) ↔
    ∀ k, ∃ r, SpreadBound k r := by
  constructor
  · rintro ⟨c, hc⟩ k
    refine ⟨c k, ?_⟩
    intro α n F hn hf h hs
    obtain ⟨A, ha⟩ := (Set.ncard_pos h.finite).1 hf
    have he := hs A (h.small A ha) ((Set.ncard_pos (h.small A ha)).1
      ((h.rank_eq A ha).symm ▸ hn : 0 < A.ncard))
    have h1 : 1 ≤ (above F A).ncard := (Set.ncard_pos
      (h.finite.subset fun _ hb => hb.1)).2 ⟨A, ha, Set.Subset.rfl⟩
    rw [h.rank_eq A ha] at he
    exact (lt_trans (h.lt_f hn) (hc n k hn)).not_ge
      (le_trans (Nat.le_mul_of_pos_left _ h1) he)
  · intro he
    choose r hr using he
    refine ⟨fun k => r k + 2, fun n k hn => ?_⟩
    have hle := f_le_succ (k := k) (b := r k ^ n) hn (fun h => h.pow (hr k))
    have h₁ := Nat.pow_lt_pow_left (Nat.lt_succ_self (r k)) hn.ne'
    have h₂ := Nat.pow_lt_pow_left (Nat.lt_succ_self (r k + 1)) hn.ne'
    exact lt_of_le_of_lt (hle.trans h₁) h₂

/-- It even suffices to exclude spread counterexamples in which every member
is a transversal of a fixed partition. -/
theorem iff_partite_spread : (∃ c : ℕ → ℕ, ∀ n k, n > 0 → f n k < (c k) ^ n) ↔
    ∀ k, ∃ r, PartiteSpreadBound k r := by
  constructor
  · intro H k
    obtain ⟨r, hr⟩ := iff_bounded_spread.mp H k
    exact ⟨r, fun hn hf h _ => hr hn hf h⟩
  · intro H
    choose r hr using H
    refine ⟨fun k => r k * 4 + 2, fun n k hn => ?_⟩
    have hle : f n k ≤ (r k * 4) ^ n + 1 := by
      apply f_le_succ hn
      intro α F h
      rw [mul_pow]
      exact h.partite_transfer hn (fun _ hav hp => hav.partite_pow (hr k) hp)
    have h₁ := Nat.pow_lt_pow_left (Nat.lt_succ_self (r k * 4)) hn.ne'
    have h₂ := Nat.pow_lt_pow_left (Nat.lt_succ_self (r k * 4 + 1)) hn.ne'
    exact lt_of_le_of_lt (hle.trans h₁) h₂

/-- The uniform estimate with base three for the first three values of `k`. -/
theorem small_k {n k : ℕ} (hn : 0 < n) (hk : k ≤ 2) : f n k < 3 ^ n := by
  have h : f n k ≤ 2 := by
    apply f_le_succ (b := 1) hn
    intro α F hf
    by_contra! he
    obtain ⟨S, hs, hc⟩ := Set.exists_subset_card_eq (show k ≤ F.ncard by omega)
    refine hf.free ⟨S, hs, hc, ?_⟩
    have hsfin := hf.finite.subset hs
    interval_cases k
    · rw [(Set.ncard_eq_zero hsfin).1 hc]
      exact isSunflower_empty
    · obtain ⟨x, rfl⟩ := Set.ncard_eq_one.1 hc
      exact isSunflower_singleton _
    · obtain ⟨A, B, _, rfl⟩ := Set.ncard_eq_two.1 hc
      refine ⟨A ∩ B, ?_⟩
      intro D hd E he' hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd he'
      rcases hd with rfl | rfl <;> rcases he' with rfl | rfl
      · exact (hne rfl).elim
      · rfl
      · exact Set.inter_comm _ _
      · exact (hne rfl).elim
  exact lt_of_le_of_lt h (show 2 < 3 ^ n from (show 2 < 3 ^ 1 by decide).trans_le
    (Nat.pow_le_pow_right (by decide) hn))

/-- One may test spread on intersecting families alone. -/
theorem iff_intersecting_spread : (∃ c : ℕ → ℕ, ∀ n k, n > 0 → f n k < (c k) ^ n) ↔
    ∀ k, 2 ≤ k → ∃ r : ℕ, ∀ {α : Type} {n : ℕ} {F : Set (Set α)},
      0 < n → 0 < F.ncard → Avoids F n k → Meets F → ¬ Spread r F := by
  rw [iff_bounded_spread]
  constructor
  · intro H k _
    obtain ⟨r,hr⟩ := H k
    exact ⟨r, fun hn hf h _ => hr hn hf h⟩
  · intro H k
    by_cases hk : 2 ≤ k
    · obtain ⟨r,hr⟩ := H k hk
      refine ⟨2 * k * r, ?_⟩
      intro α n F hn hf h hs
      obtain ⟨β,G,m,hm,hg,ha,hi,hs'⟩ := anchor_product h hn hf hk hs
      exact hr hm hg ha hi hs'
    · refine ⟨1, ?_⟩
      intro α n F hn hf h _
      obtain ⟨A,ha⟩ := (Set.ncard_pos h.finite).1 hf
      apply h.free
      have hkle : k ≤ 1 := by omega
      interval_cases k
      · exact ⟨∅, Set.empty_subset _, Set.ncard_empty _, isSunflower_empty⟩
      · exact ⟨{A}, Set.singleton_subset_iff.2 ha, Set.ncard_singleton _, isSunflower_singleton _⟩

/--
Is it true that $f(n,k) < c_k^n$ for some constant $c_k>0$ and for all $n > 0$?
-/
theorem erdos_20 : ∃ (c : ℕ → ℕ), ∀ n k, n > 0 → f n k < (c k) ^ n := by
  sorry

-- TODO(firsching): add the various known bounds as variants.

end Erdos20

theorem Erdos20.erdos_20.disproof : ¬ (type_of% @Erdos20.erdos_20) := sorry
