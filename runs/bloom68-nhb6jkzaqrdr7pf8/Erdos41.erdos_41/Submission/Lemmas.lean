import FormalConjecturesUtil

/-!
# Helper Lemmas for Erdős Problem 41
-/

open Filter Set Finset BigOperators

namespace Erdos41

/-- `IsB3 A` states that the sum of any 3 elements of `A` determines the 3-element multiset. -/
def IsB3 (A : Set ℕ) : Prop :=
  ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ,
    a₁ ∈ A → b₁ ∈ A → c₁ ∈ A →
    a₂ ∈ A → b₂ ∈ A → c₂ ∈ A →
    a₁ + b₁ + c₁ = a₂ + b₂ + c₂ →
    ({a₁, b₁, c₁} : Multiset ℕ) = {a₂, b₂, c₂}

lemma mem_multiset_three {x a b c : ℕ} (h : x ∈ ({a, b, c} : Multiset ℕ)) :
    x = a ∨ x = b ∨ x = c := by
  simpa using h

/-- If two 3-element multisets are equal, their minimum elements are equal. -/
lemma multiset_three_min_eq {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₁ ≤ c₁) (h₃ : a₂ ≤ b₂) (h₄ : a₂ ≤ c₂)
    (heq : ({a₁, b₁, c₁} : Multiset ℕ) = {a₂, b₂, c₂}) :
    a₁ = a₂ := by
  have ha₁ : a₁ ∈ ({a₂, b₂, c₂} : Multiset ℕ) := by rw [← heq]; simp
  have ha₂ : a₂ ∈ ({a₁, b₁, c₁} : Multiset ℕ) := by rw [heq]; simp
  rcases mem_multiset_three ha₁ with rfl | rfl | rfl <;>
    rcases mem_multiset_three ha₂ with h | h | h <;> omega

/-- Multi-shell injectivity of `(k, a, b, c) ↦ (c : ℤ) - b - a`:
if `a₁ < 2^k₁ ≤ b₁ < c₁ < 2^(k₁+1)` and `a₂ < 2^k₂ ≤ b₂ < c₂ < 2^(k₂+1)`
with all six elements in `A` and `(c₁ : ℤ) - b₁ - a₁ = (c₂ : ℤ) - b₂ - a₂`,
then `k₁ = k₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂`. -/
lemma multi_shell_injective_sub {A : Set ℕ} (h_triple : IsB3 A)
    {k₁ k₂ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha₁A : a₁ ∈ A) (hb₁A : b₁ ∈ A) (hc₁A : c₁ ∈ A)
    (ha₂A : a₂ ∈ A) (hb₂A : b₂ ∈ A) (hc₂A : c₂ ∈ A)
    (ha₁ : a₁ < 2 ^ k₁) (hb₁ : 2 ^ k₁ ≤ b₁) (hbc₁ : b₁ < c₁) (hc₁ : c₁ < 2 ^ (k₁ + 1))
    (ha₂ : a₂ < 2 ^ k₂) (hb₂ : 2 ^ k₂ ≤ b₂) (hbc₂ : b₂ < c₂) (hc₂ : c₂ < 2 ^ (k₂ + 1))
    (hdiff : (c₁ : ℤ) - b₁ - a₁ = (c₂ : ℤ) - b₂ - a₂) :
    k₁ = k₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hsum : a₂ + b₂ + c₁ = a₁ + b₁ + c₂ := by omega
  have hmult := h_triple a₂ b₂ c₁ a₁ b₁ c₂ ha₂A hb₂A hc₁A ha₁A hb₁A hc₂A hsum
  have hk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hkpow : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by omega) hlt
      have hc₂_mem : c₂ ∈ ({a₂, b₂, c₁} : Multiset ℕ) := by rw [hmult]; simp
      rcases mem_multiset_three hc₂_mem with h | h | h <;> omega
    · rfl
    · have hkpow : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by omega) hgt
      have hc₁_mem : c₁ ∈ ({a₁, b₁, c₂} : Multiset ℕ) := by rw [← hmult]; simp
      rcases mem_multiset_three hc₁_mem with h | h | h <;> omega
  subst hk
  have ha : a₂ = a₁ := multiset_three_min_eq (by omega) (by omega) (by omega) (by omega) hmult
  subst ha
  have hc₁_mem : c₁ ∈ ({a₂, b₁, c₂} : Multiset ℕ) := by rw [← hmult]; simp
  rcases mem_multiset_three hc₁_mem with h | h | h <;> omega

/-- Multi-shell injectivity of `(k, a, b, c) ↦ (c : ℤ) - b + a`:
if `a₁ < 2^k₁ ≤ b₁ < c₁ < 2^(k₁+1)` and `a₂ < 2^k₂ ≤ b₂ < c₂ < 2^(k₂+1)`
with all six elements in `A` and `(c₁ : ℤ) - b₁ + a₁ = (c₂ : ℤ) - b₂ + a₂`,
then `k₁ = k₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂`. -/
lemma multi_shell_injective_add {A : Set ℕ} (h_triple : IsB3 A)
    {k₁ k₂ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha₁A : a₁ ∈ A) (hb₁A : b₁ ∈ A) (hc₁A : c₁ ∈ A)
    (ha₂A : a₂ ∈ A) (hb₂A : b₂ ∈ A) (hc₂A : c₂ ∈ A)
    (ha₁ : a₁ < 2 ^ k₁) (hb₁ : 2 ^ k₁ ≤ b₁) (hbc₁ : b₁ < c₁) (hc₁ : c₁ < 2 ^ (k₁ + 1))
    (ha₂ : a₂ < 2 ^ k₂) (hb₂ : 2 ^ k₂ ≤ b₂) (hbc₂ : b₂ < c₂) (hc₂ : c₂ < 2 ^ (k₂ + 1))
    (hdiff : (c₁ : ℤ) - b₁ + a₁ = (c₂ : ℤ) - b₂ + a₂) :
    k₁ = k₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hsum : a₁ + b₂ + c₁ = a₂ + b₁ + c₂ := by omega
  have hmult := h_triple a₁ b₂ c₁ a₂ b₁ c₂ ha₁A hb₂A hc₁A ha₂A hb₁A hc₂A hsum
  have hk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hkpow : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by omega) hlt
      have hc₂_mem : c₂ ∈ ({a₁, b₂, c₁} : Multiset ℕ) := by rw [hmult]; simp
      rcases mem_multiset_three hc₂_mem with h | h | h <;> omega
    · rfl
    · have hkpow : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by omega) hgt
      have hc₁_mem : c₁ ∈ ({a₂, b₁, c₂} : Multiset ℕ) := by rw [← hmult]; simp
      rcases mem_multiset_three hc₁_mem with h | h | h <;> omega
  subst hk
  have ha : a₁ = a₂ := multiset_three_min_eq (by omega) (by omega) (by omega) (by omega) hmult
  subst ha
  have hc₁_mem : c₁ ∈ ({a₁, b₁, c₂} : Multiset ℕ) := by rw [← hmult]; simp
  rcases mem_multiset_three hc₁_mem with h | h | h <;> omega


/-- Every fiber of `(x, y, z) ↦ x + y + z` on `A³` has cardinality at most 9. -/
lemma card_triple_sum_fiber_le_nine {A : Set ℕ} (h_triple : IsB3 A)
    (B : Finset ℕ) (hBA : ∀ x ∈ B, x ∈ A) (s : ℕ) :
    ((B ×ˢ (B ×ˢ B)).filter (fun t => t.1 + t.2.1 + t.2.2 = s)).card ≤ 9 := by
   classical
  set F := (B ×ˢ (B ×ˢ B)).filter (fun t => t.1 + t.2.1 + t.2.2 = s)
  rcases F.eq_empty_or_nonempty with hF | ⟨⟨x₀, y₀, z₀⟩, h₀⟩
  · simp [hF]
  · simp only [F, Finset.mem_filter, Finset.mem_product] at h₀
    rcases h₀ with ⟨⟨hx₀, hy₀, hz₀⟩, hsum₀⟩
    let S₀ : Finset ℕ := {x₀, y₀, z₀}
    have hS₀_card : S₀.card ≤ 3 := by
      calc S₀.card ≤ ({y₀, z₀} : Finset ℕ).card + 1 := Finset.card_insert_le x₀ {y₀, z₀}
        _ ≤ ({z₀} : Finset ℕ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le y₀ {z₀}
        _ = 3 := by simp
    have hinj : ∀ t ∈ F, (t.1, t.2.1) ∈ S₀ ×ˢ S₀ := by
      intro ⟨x, y, z⟩ ht
      simp only [F, Finset.mem_filter, Finset.mem_product] at ht
      rcases ht with ⟨⟨hx, hy, hz⟩, hsum⟩
      have hmult := h_triple x y z x₀ y₀ z₀
        (hBA x hx) (hBA y hy) (hBA z hz)
        (hBA x₀ hx₀) (hBA y₀ hy₀) (hBA z₀ hz₀) (hsum.trans hsum₀.symm)
      have hx_mem : x ∈ ({x₀, y₀, z₀} : Multiset ℕ) := by rw [← hmult]; simp
      have hy_mem : y ∈ ({x₀, y₀, z₀} : Multiset ℕ) := by rw [← hmult]; simp
      simp only [S₀, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by simpa using hx_mem, by simpa using hy_mem⟩
    have hmap : Set.InjOn (fun t : ℕ × ℕ × ℕ => (t.1, t.2.1)) F := by
      intro ⟨x₁, y₁, z₁⟩ h₁ ⟨x₂, y₂, z₂⟩ h₂ heq
      simp only [Prod.mk.injEq] at heq
      simp only [F, Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      ext <;> dsimp <;> omega
    calc F.card
      _ ≤ (S₀ ×ˢ S₀).card := Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1)) hinj hmap
      _ = S₀.card * S₀.card := Finset.card_product S₀ S₀
      _ ≤ 3 * 3 := Nat.mul_le_mul hS₀_card hS₀_card
      _ = 9 := rfl

/-- Universal interval bound for `B₃` sets: for any interval `[Y, Y + L)`,
`|A ∩ [Y, Y + L)|^3 ≤ 27 * L`. -/
lemma card_interval_cubed_le {A : Set ℕ} [DecidablePred (· ∈ A)] (h_triple : IsB3 A)
    (Y L : ℕ) :
    ((Finset.Ico Y (Y + L)).filter (· ∈ A)).card ^ 3 ≤ 27 * L := by
  classical
  set B := (Finset.Ico Y (Y + L)).filter (· ∈ A)
  have hBA : ∀ x ∈ B, x ∈ A := fun x hx => (Finset.mem_filter.mp hx).2
  have hmaps : ∀ t ∈ B ×ˢ (B ×ˢ B), t.1 + t.2.1 + t.2.2 ∈ Finset.Ico (3 * Y) (3 * Y + 3 * L) := by
    intro ⟨x, y, z⟩ ht
    simp only [B, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at ht ⊢
    omega
  calc B.card ^ 3
    _ = (B ×ˢ (B ×ˢ B)).card := by
      simp [Finset.card_product, pow_three]
    _ ≤ 9 * (Finset.Ico (3 * Y) (3 * Y + 3 * L)).card := by
      apply Finset.card_le_mul_card_image_of_maps_to hmaps
      intro s _
      exact card_triple_sum_fiber_le_nine h_triple B hBA s
    _ = 27 * L := by
      rw [Nat.card_Ico]
      omega

/-- The prefix `U_k = A ∩ [0, 2^k)` as a `Finset ℕ`. -/
def prefixFinset (A : Set ℕ) [DecidablePred (· ∈ A)] (k : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ k)).filter (· ∈ A)

/-- The dyadic shell `I_k = A ∩ [2^k, 2^(k+1))` as a `Finset ℕ`. -/
def shellFinset (A : Set ℕ) [DecidablePred (· ∈ A)] (k : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)

/-- The dyadic block `B_v(2^m) = A ∩ [v * 2^m, (v + 1) * 2^m)` as a `Finset ℕ`. -/
def blockFinset (A : Set ℕ) [DecidablePred (· ∈ A)] (m v : ℕ) : Finset ℕ :=
  (Finset.Ico (v * 2 ^ m) ((v + 1) * 2 ^ m)).filter (· ∈ A)

/-- Every dyadic block `B_v(2^m)` of length `2^m` satisfies `|B_v(2^m)|^3 ≤ 27 * 2^m`. -/
lemma card_blockFinset_cubed_le {A : Set ℕ} [DecidablePred (· ∈ A)] (h_triple : IsB3 A)
    (m v : ℕ) :
    (blockFinset A m v).card ^ 3 ≤ 27 * 2 ^ m := by
  have h : (v + 1) * 2 ^ m = v * 2 ^ m + 2 ^ m := by ring
  unfold blockFinset
  rw [h]
  exact card_interval_cubed_le h_triple (v * 2 ^ m) (2 ^ m)

/-- Multi-shell sum bound for `(c : ℤ) - b - a` landing in an integer interval `[L₀, L₀ + W)`:
for any finite set `K` of shells `k`, the total number of quadruples `(k, a, b, c)` with
`k ∈ K`, `a ∈ prefixFinset A k`, `b, c ∈ shellFinset A k`, `b < c`, and
`L₀ ≤ (c : ℤ) - b - a < L₀ + W` is at most `W`. -/
lemma sum_multi_shell_sub_le {A : Set ℕ} [DecidablePred (· ∈ A)] (h_triple : IsB3 A)
    (K : Finset ℕ) (L₀ : ℤ) (W : ℕ) :
    (∑ k ∈ K,
      ((prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun t => t.2.1 < t.2.2 ∧ L₀ ≤ (t.2.2 : ℤ) - t.2.1 - t.1 ∧
          (t.2.2 : ℤ) - t.2.1 - t.1 < L₀ + W)).card) ≤ W := by
  classical
  let F (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    (prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
      (fun t => t.2.1 < t.2.2 ∧ L₀ ≤ (t.2.2 : ℤ) - t.2.1 - t.1 ∧
        (t.2.2 : ℤ) - t.2.1 - t.1 < L₀ + W)
  let S := K.sigma F
  have hcard : (∑ k ∈ K, (F k).card) = S.card := (Finset.card_sigma K F).symm
  rw [hcard]
  have hmaps : ∀ x ∈ S, ((x.2.2.2 : ℤ) - x.2.2.1 - x.2.1) ∈ Finset.Ico L₀ (L₀ + W) := by
    intro ⟨k, a, b, c⟩ hx
    simp only [S, F, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    exact ⟨hx.2.2.2.1, hx.2.2.2.2⟩
  have hinj : Set.InjOn (fun x : (_ : ℕ) × ℕ × ℕ × ℕ =>
      (x.2.2.2 : ℤ) - x.2.2.1 - x.2.1) S := by
    intro ⟨k₁, a₁, b₁, c₁⟩ h₁ ⟨k₂, a₂, b₂, c₂⟩ h₂ heq
    simp only [S, F, prefixFinset, shellFinset, Finset.mem_coe, Finset.mem_sigma,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at h₁ h₂
    obtain ⟨hk, ha, hb, hc⟩ := multi_shell_injective_sub h_triple
      h₁.2.1.1.2 h₁.2.1.2.1.2 h₁.2.1.2.2.2
      h₂.2.1.1.2 h₂.2.1.2.1.2 h₂.2.1.2.2.2
      h₁.2.1.1.1 h₁.2.1.2.1.1.1 h₁.2.2.1 h₁.2.1.2.2.1.2
      h₂.2.1.1.1 h₂.2.1.2.1.1.1 h₂.2.2.1 h₂.2.1.2.2.1.2
      heq
    subst hk ha hb hc
    rfl
  calc S.card
    _ ≤ (Finset.Ico L₀ (L₀ + W)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = W := by simp

/-- Multi-shell sum bound for `(c : ℤ) - b + a` landing in an integer interval `[L₀, L₀ + W)`:
for any finite set `K` of shells `k`, the total number of quadruples `(k, a, b, c)` with
`k ∈ K`, `a ∈ prefixFinset A k`, `b, c ∈ shellFinset A k`, `b < c`, and
`L₀ ≤ (c : ℤ) - b + a < L₀ + W` is at most `W`. -/
lemma sum_multi_shell_add_le {A : Set ℕ} [DecidablePred (· ∈ A)] (h_triple : IsB3 A)
    (K : Finset ℕ) (L₀ : ℤ) (W : ℕ) :
    (∑ k ∈ K,
      ((prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun t => t.2.1 < t.2.2 ∧ L₀ ≤ (t.2.2 : ℤ) - t.2.1 + t.1 ∧
          (t.2.2 : ℤ) - t.2.1 + t.1 < L₀ + W)).card) ≤ W := by
  classical
  let F (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    (prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
      (fun t => t.2.1 < t.2.2 ∧ L₀ ≤ (t.2.2 : ℤ) - t.2.1 + t.1 ∧
        (t.2.2 : ℤ) - t.2.1 + t.1 < L₀ + W)
  let S := K.sigma F
  have hcard : (∑ k ∈ K, (F k).card) = S.card := (Finset.card_sigma K F).symm
  rw [hcard]
  have hmaps : ∀ x ∈ S, ((x.2.2.2 : ℤ) - x.2.2.1 + x.2.1) ∈ Finset.Ico L₀ (L₀ + W) := by
    intro ⟨k, a, b, c⟩ hx
    simp only [S, F, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    exact ⟨hx.2.2.2.1, hx.2.2.2.2⟩
  have hinj : Set.InjOn (fun x : (_ : ℕ) × ℕ × ℕ × ℕ =>
      (x.2.2.2 : ℤ) - x.2.2.1 + x.2.1) S := by
    intro ⟨k₁, a₁, b₁, c₁⟩ h₁ ⟨k₂, a₂, b₂, c₂⟩ h₂ heq
    simp only [S, F, prefixFinset, shellFinset, Finset.mem_coe, Finset.mem_sigma,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at h₁ h₂
    obtain ⟨hk, ha, hb, hc⟩ := multi_shell_injective_add h_triple
      h₁.2.1.1.2 h₁.2.1.2.1.2 h₁.2.1.2.2.2
      h₂.2.1.1.2 h₂.2.1.2.1.2 h₂.2.1.2.2.2
      h₁.2.1.1.1 h₁.2.1.2.1.1.1 h₁.2.2.1 h₁.2.1.2.2.1.2
      h₂.2.1.1.1 h₂.2.1.2.1.1.1 h₂.2.2.1 h₂.2.1.2.2.1.2
      heq
    subst hk ha hb hc
    rfl
  calc S.card
    _ ≤ (Finset.Ico L₀ (L₀ + W)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = W := by simp


lemma div_two_pow_bounds (x m : ℕ) :
    (x / 2 ^ m) * 2 ^ m ≤ x ∧ x < (x / 2 ^ m) * 2 ^ m + 2 ^ m := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have h1 : (x / 2 ^ m) * 2 ^ m ≤ x := Nat.div_mul_le_self x (2 ^ m)
  have h2 : x < (x / 2 ^ m) * 2 ^ m + 2 ^ m := by
    have hdiv := Nat.div_add_mod x (2 ^ m)
    have hmod := Nat.mod_lt x hpos
    have hmul : 2 ^ m * (x / 2 ^ m) = (x / 2 ^ m) * 2 ^ m := Nat.mul_comm _ _
    omega
  exact ⟨h1, h2⟩

/-- Multi-shell bound for `c / 2^m = b / 2^m + a / 2^m`:
the sum over `k ∈ K` is at most `3 * 2^m`. -/
lemma sum_div_eq_add_le {A : Set ℕ} [DecidablePred (· ∈ A)] (h_triple : IsB3 A)
    (K : Finset ℕ) (m : ℕ) :
    (∑ k ∈ K,
      ((prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun t => t.2.1 < t.2.2 ∧ t.2.2 / 2 ^ m = t.2.1 / 2 ^ m + t.1 / 2 ^ m)).card) ≤
      3 * 2 ^ m := by
  calc ∑ k ∈ K,
      ((prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun t => t.2.1 < t.2.2 ∧ t.2.2 / 2 ^ m = t.2.1 / 2 ^ m + t.1 / 2 ^ m)).card
    _ ≤ ∑ k ∈ K,
      ((prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun t => t.2.1 < t.2.2 ∧
          -(2 * ((2 ^ m : ℕ) : ℤ)) ≤ (t.2.2 : ℤ) - t.2.1 - t.1 ∧
          (t.2.2 : ℤ) - t.2.1 - t.1 < -(2 * ((2 ^ m : ℕ) : ℤ)) + ↑(3 * 2 ^ m))).card := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.card_le_card
      intro ⟨a, b, c⟩ ht
      simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
      obtain ⟨ha1, ha2⟩ := div_two_pow_bounds a m
      obtain ⟨hb1, hb2⟩ := div_two_pow_bounds b m
      obtain ⟨hc1, hc2⟩ := div_two_pow_bounds c m
      have hdiv : (c / 2 ^ m) * 2 ^ m = (b / 2 ^ m) * 2 ^ m + (a / 2 ^ m) * 2 ^ m := by
        rw [ht.2.2, add_mul]
      have hpow : ((2 ^ m : ℕ) : ℤ) = (2 ^ m : ℤ) := by push_cast; rfl
      refine ⟨ht.1, ht.2.1, ?_, ?_⟩ <;> omega
    _ ≤ 3 * 2 ^ m := sum_multi_shell_sub_le h_triple K (-(2 * ((2 ^ m : ℕ) : ℤ))) (3 * 2 ^ m)

/-- Multi-shell bound for `c / 2^m + a / 2^m = b / 2^m + N`:
the sum over `k ∈ K` is at most `3 * 2^m`. -/
lemma sum_div_add_eq_le {A : Set ℕ} [DecidablePred (· ∈ A)] (h_triple : IsB3 A)
    (K : Finset ℕ) (m N : ℕ) :
    (∑ k ∈ K,
      ((prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun t => t.2.1 < t.2.2 ∧ t.2.2 / 2 ^ m + t.1 / 2 ^ m = t.2.1 / 2 ^ m + N)).card) ≤
      3 * 2 ^ m := by
  calc ∑ k ∈ K,
      ((prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun t => t.2.1 < t.2.2 ∧ t.2.2 / 2 ^ m + t.1 / 2 ^ m = t.2.1 / 2 ^ m + N)).card
    _ ≤ ∑ k ∈ K,
      ((prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun t => t.2.1 < t.2.2 ∧
          (↑(N * 2 ^ m) - ((2 ^ m : ℕ) : ℤ)) ≤ (t.2.2 : ℤ) - t.2.1 + t.1 ∧
          (t.2.2 : ℤ) - t.2.1 + t.1 < (↑(N * 2 ^ m) - ((2 ^ m : ℕ) : ℤ)) + ↑(3 * 2 ^ m))).card := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.card_le_card
      intro ⟨a, b, c⟩ ht
      simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
      obtain ⟨ha1, ha2⟩ := div_two_pow_bounds a m
      obtain ⟨hb1, hb2⟩ := div_two_pow_bounds b m
      obtain ⟨hc1, hc2⟩ := div_two_pow_bounds c m
      have hdiv : (c / 2 ^ m) * 2 ^ m + (a / 2 ^ m) * 2 ^ m =
          (b / 2 ^ m) * 2 ^ m + N * 2 ^ m := by
        rw [← add_mul, ht.2.2, add_mul]
      have hpow : ((2 ^ m : ℕ) : ℤ) = (2 ^ m : ℤ) := by push_cast; rfl
      refine ⟨ht.1, ht.2.1, ?_, ?_⟩ <;> omega
    _ ≤ 3 * 2 ^ m :=
      sum_multi_shell_add_le h_triple K (↑(N * 2 ^ m) - ((2 ^ m : ℕ) : ℤ)) (3 * 2 ^ m)

/-- Fixed-shift multi-shell bound for `c / 2^m + q₀ = b / 2^m + a / 2^m`:
for any fixed `q₀ : ℕ`, the sum over `k ∈ K` is at most `3 * 2^m`. -/
lemma sum_div_shift_eq_le {A : Set ℕ} [DecidablePred (· ∈ A)] (h_triple : IsB3 A)
    (K : Finset ℕ) (m q₀ : ℕ) :
    (∑ k ∈ K,
      ((prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun t => t.2.1 < t.2.2 ∧ t.2.2 / 2 ^ m + q₀ = t.2.1 / 2 ^ m + t.1 / 2 ^ m)).card) ≤
      3 * 2 ^ m := by
  calc ∑ k ∈ K,
      ((prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun t => t.2.1 < t.2.2 ∧ t.2.2 / 2 ^ m + q₀ = t.2.1 / 2 ^ m + t.1 / 2 ^ m)).card
    _ ≤ ∑ k ∈ K,
      ((prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun t => t.2.1 < t.2.2 ∧
          -(↑(q₀ * 2 ^ m) + 2 * ((2 ^ m : ℕ) : ℤ)) ≤ (t.2.2 : ℤ) - t.2.1 - t.1 ∧
          (t.2.2 : ℤ) - t.2.1 - t.1 < -(↑(q₀ * 2 ^ m) + 2 * ((2 ^ m : ℕ) : ℤ)) + ↑(3 * 2 ^ m))).card := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.card_le_card
      intro ⟨a, b, c⟩ ht
      simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
      obtain ⟨ha1, ha2⟩ := div_two_pow_bounds a m
      obtain ⟨hb1, hb2⟩ := div_two_pow_bounds b m
      obtain ⟨hc1, hc2⟩ := div_two_pow_bounds c m
      have hdiv : (c / 2 ^ m) * 2 ^ m + q₀ * 2 ^ m =
          (b / 2 ^ m) * 2 ^ m + (a / 2 ^ m) * 2 ^ m := by
        rw [← add_mul, ht.2.2, add_mul]
      have hpow : ((2 ^ m : ℕ) : ℤ) = (2 ^ m : ℤ) := by push_cast; rfl
      refine ⟨ht.1, ht.2.1, ?_, ?_⟩ <;> omega
    _ ≤ 3 * 2 ^ m :=
      sum_multi_shell_sub_le h_triple K (-(↑(q₀ * 2 ^ m) + 2 * ((2 ^ m : ℕ) : ℤ))) (3 * 2 ^ m)

/-- Universal shell-free injectivity of `(a, b, c) ↦ (c : ℤ) - b - a` on ordered triples
`a ≤ b < c` in `A`. -/
lemma shell_free_injective_sub {A : Set ℕ} (h_triple : IsB3 A)
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha₁A : a₁ ∈ A) (hb₁A : b₁ ∈ A) (hc₁A : c₁ ∈ A)
    (ha₂A : a₂ ∈ A) (hb₂A : b₂ ∈ A) (hc₂A : c₂ ∈ A)
    (hab₁ : a₁ ≤ b₁) (hbc₁ : b₁ < c₁)
    (hab₂ : a₂ ≤ b₂) (hbc₂ : b₂ < c₂)
    (hdiff : (c₁ : ℤ) - b₁ - a₁ = (c₂ : ℤ) - b₂ - a₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hsum : a₂ + b₂ + c₁ = a₁ + b₁ + c₂ := by omega
  have hmult := h_triple a₂ b₂ c₁ a₁ b₁ c₂ ha₂A hb₂A hc₁A ha₁A hb₁A hc₂A hsum
  have hc : c₁ = c₂ := by
    rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
    · have hc₂_mem : c₂ ∈ ({a₂, b₂, c₁} : Multiset ℕ) := by rw [hmult]; simp
      rcases mem_multiset_three hc₂_mem with h | h | h <;> omega
    · rfl
    · have hc₁_mem : c₁ ∈ ({a₁, b₁, c₂} : Multiset ℕ) := by rw [← hmult]; simp
      rcases mem_multiset_three hc₁_mem with h | h | h <;> omega
  subst hc
  have ha : a₂ = a₁ := multiset_three_min_eq (by omega) (by omega) (by omega) (by omega) hmult
  subst ha
  exact ⟨rfl, by omega, rfl⟩

/-- Universal split injectivity of `(a, b, c) ↦ (c : ℤ) - b + a` on triples
`a ≤ M ≤ b < c` in `A`. -/
lemma split_injective_add {A : Set ℕ} (h_triple : IsB3 A)
    {M a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha₁A : a₁ ∈ A) (hb₁A : b₁ ∈ A) (hc₁A : c₁ ∈ A)
    (ha₂A : a₂ ∈ A) (hb₂A : b₂ ∈ A) (hc₂A : c₂ ∈ A)
    (ha₁ : a₁ ≤ M) (hb₁ : M ≤ b₁) (hbc₁ : b₁ < c₁)
    (ha₂ : a₂ ≤ M) (hb₂ : M ≤ b₂) (hbc₂ : b₂ < c₂)
    (hdiff : (c₁ : ℤ) - b₁ + a₁ = (c₂ : ℤ) - b₂ + a₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hsum : a₁ + b₂ + c₁ = a₂ + b₁ + c₂ := by omega
  have hmult := h_triple a₁ b₂ c₁ a₂ b₁ c₂ ha₁A hb₂A hc₁A ha₂A hb₁A hc₂A hsum
  have ha : a₁ = a₂ := multiset_three_min_eq (by omega) (by omega) (by omega) (by omega) hmult
  subst ha
  have hc : c₁ = c₂ := by
    rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
    · have hc₂_mem : c₂ ∈ ({a₁, b₂, c₁} : Multiset ℕ) := by rw [hmult]; simp
      rcases mem_multiset_three hc₂_mem with h | h | h <;> omega
    · rfl
    · have hc₁_mem : c₁ ∈ ({a₁, b₁, c₂} : Multiset ℕ) := by rw [← hmult]; simp
      rcases mem_multiset_three hc₁_mem with h | h | h <;> omega
  subst hc
  exact ⟨rfl, by omega, rfl⟩

/-- Exact integer-division coarsening relation from scale `m + 1` to scale `m`:
if `c / 2 ^ (m + 1) = b / 2 ^ (m + 1) + q`, then `c / 2 ^ m` and `b / 2 ^ m + 2 * q`
differ by at most `1`. -/
lemma coarsen_div_sub (b c m q : ℕ)
    (h : c / 2 ^ (m + 1) = b / 2 ^ (m + 1) + q) :
    c / 2 ^ m + 1 = b / 2 ^ m + 2 * q ∨
    c / 2 ^ m = b / 2 ^ m + 2 * q ∨
    c / 2 ^ m = b / 2 ^ m + 2 * q + 1 := by
  have hc : c / 2 ^ (m + 1) = (c / 2 ^ m) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have hb : b / 2 ^ (m + 1) = (b / 2 ^ m) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  omega

/-- Multi-shell bound for pairs `(b, c)` in shell `k > r` whose difference `c - b` lies in
`[2^r, 2^(r+1))` paired with `a` in shell `r`: the sum over all `k ∈ K` (with `r < k`)
is at most `2 * 2^r`. -/
lemma sum_shell_diff_le {A : Set ℕ} [DecidablePred (· ∈ A)] (h_triple : IsB3 A)
    (K : Finset ℕ) (r : ℕ) (hrK : ∀ k ∈ K, r < k) :
    (∑ k ∈ K,
      ((shellFinset A r ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun t => t.2.1 < t.2.2 ∧ 2 ^ r ≤ t.2.2 - t.2.1 ∧ t.2.2 - t.2.1 < 2 ^ (r + 1))).card) ≤
      2 * 2 ^ r := by
  calc ∑ k ∈ K,
      ((shellFinset A r ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun t => t.2.1 < t.2.2 ∧ 2 ^ r ≤ t.2.2 - t.2.1 ∧ t.2.2 - t.2.1 < 2 ^ (r + 1))).card
    _ ≤ ∑ k ∈ K,
      ((prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun t => t.2.1 < t.2.2 ∧
          -(((2 ^ r : ℕ) : ℤ)) ≤ (t.2.2 : ℤ) - t.2.1 - t.1 ∧
          (t.2.2 : ℤ) - t.2.1 - t.1 < -(((2 ^ r : ℕ) : ℤ)) + ↑(2 * 2 ^ r))).card := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.card_le_card
      intro ⟨a, b, c⟩ ht
      simp only [shellFinset, prefixFinset, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Ico, Finset.mem_range] at ht ⊢
      have hrk : r + 1 ≤ k := hrK k hk
      have hpow : 2 ^ (r + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hrk
      have hpow_succ : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      have hpow_z : ((2 ^ r : ℕ) : ℤ) = (2 ^ r : ℤ) := by push_cast; rfl
      refine ⟨⟨⟨by omega, ht.1.1.2⟩, ht.1.2⟩, ht.2.1, ?_, ?_⟩ <;> omega
    _ ≤ 2 * 2 ^ r :=
      sum_multi_shell_sub_le h_triple K (-(((2 ^ r : ℕ) : ℤ))) (2 * 2 ^ r)

/-- For any element `b` and window length `L`, the number of `c ∈ shellFinset A k`
with `b < c` and `c - b < L` has cube at most `27 * L`. -/
lemma card_small_diff_fiber_cubed_le {A : Set ℕ} [DecidablePred (· ∈ A)] (h_triple : IsB3 A)
    (k b L : ℕ) :
    (((shellFinset A k).filter (fun c => b < c ∧ c - b < L)).card) ^ 3 ≤ 27 * L := by
  have hsub : (shellFinset A k).filter (fun c => b < c ∧ c - b < L) ⊆
      (Finset.Ico b (b + L)).filter (· ∈ A) := by
    intro c hc
    simp only [shellFinset, Finset.mem_filter, Finset.mem_Ico] at hc ⊢
    exact ⟨⟨by omega, by omega⟩, hc.1.2⟩
  calc (((shellFinset A k).filter (fun c => b < c ∧ c - b < L)).card) ^ 3
    _ ≤ (((Finset.Ico b (b + L)).filter (· ∈ A)).card) ^ 3 :=
      Nat.pow_le_pow_left (Finset.card_le_card hsub) 3
    _ ≤ 27 * L := card_interval_cubed_le h_triple b L

/-- Multi-shell quadruple bound: for any finite set `B : Finset ℕ` of shift elements `a₂`
and any finite set `K` of shells `k`, the sum over `k ∈ K` and `a₂ ∈ B` of the number of
triples `(a₁, b, c) ∈ prefixFinset A k × shellFinset A k × shellFinset A k` with
`b < c` and `c / 2^m + a₂ / 2^m = b / 2^m + a₁ / 2^m` is at most `B.card * (3 * 2^m)`. -/
lemma sum_quadruple_div_eq_le {A : Set ℕ} [DecidablePred (· ∈ A)] (h_triple : IsB3 A)
    (K B : Finset ℕ) (m : ℕ) :
    (∑ k ∈ K, ∑ a₂ ∈ B,
      ((prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun t => t.2.1 < t.2.2 ∧ t.2.2 / 2 ^ m + a₂ / 2 ^ m = t.2.1 / 2 ^ m + t.1 / 2 ^ m)).card) ≤
      B.card * (3 * 2 ^ m) := by
  rw [Finset.sum_comm]
  calc ∑ a₂ ∈ B, ∑ k ∈ K,
      ((prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun t => t.2.1 < t.2.2 ∧ t.2.2 / 2 ^ m + a₂ / 2 ^ m = t.2.1 / 2 ^ m + t.1 / 2 ^ m)).card
    _ ≤ ∑ _a₂ ∈ B, 3 * 2 ^ m := by
      apply Finset.sum_le_sum
      intro a₂ _
      exact sum_div_shift_eq_le h_triple K m (a₂ / 2 ^ m)
    _ = B.card * (3 * 2 ^ m) := by simp

/-- Discrete Cauchy-Schwarz inequality on `Finset`:
`(∑ i ∈ I, g i) ^ 2 ≤ I.card * ∑ i ∈ I, (g i) ^ 2`. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} (I : Finset α) (g : α → ℕ) :
    (∑ i ∈ I, g i) ^ 2 ≤ I.card * ∑ i ∈ I, (g i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun i => (g i : ℝ))
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  exact_mod_cast h

/-- Fiber square sum identity: the number of pairs `(x, y) ∈ P ×ˢ P` with `f x = f y`
equals `∑ v ∈ I, ((P.filter (fun x => f x = v)).card) ^ 2` whenever `f` maps `P` into `I`. -/
lemma card_filter_eq_sum_sq_fiber {α β : Type*} [DecidableEq β]
    (P : Finset α) (I : Finset β) (f : α → β) (hf : ∀ x ∈ P, f x ∈ I) :
    ((P ×ˢ P).filter (fun p => f p.1 = f p.2)).card =
      ∑ v ∈ I, ((P.filter (fun x => f x = v)).card) ^ 2 := by
  have hpart : ((P ×ˢ P).filter (fun p => f p.1 = f p.2)).card =
      ∑ v ∈ I, (((P ×ˢ P).filter (fun p => f p.1 = f p.2)).filter (fun p => f p.1 = v)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    exact hf p.1 hp.1.1
  rw [hpart]
  apply Finset.sum_congr rfl
  intro v _
  have heq : (((P ×ˢ P).filter (fun p => f p.1 = f p.2)).filter (fun p => f p.1 = v)) =
      (P.filter (fun x => f x = v)) ×ˢ (P.filter (fun x => f x = v)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxv⟩
      exact ⟨⟨hx, hxv⟩, ⟨hy, hxy.symm.trans hxv⟩⟩
    · rintro ⟨⟨hx, hxv⟩, ⟨hy, hyv⟩⟩
      exact ⟨⟨⟨hx, hy⟩, hxv.trans hyv.symm⟩, hxv⟩
  rw [heq, Finset.card_product, sq]

/-- Combinatorial Cauchy-Schwarz: if `f` maps `P` into `I`, then
`P.card ^ 2 ≤ I.card * ((P ×ˢ P).filter (fun p => f p.1 = f p.2)).card`. -/
lemma card_sq_le_card_mul_filter_eq {α β : Type*} [DecidableEq β]
    (P : Finset α) (I : Finset β) (f : α → β) (hf : ∀ x ∈ P, f x ∈ I) :
    P.card ^ 2 ≤ I.card * ((P ×ˢ P).filter (fun p => f p.1 = f p.2)).card := by
  have hsum : P.card = ∑ v ∈ I, (P.filter (fun x => f x = v)).card :=
    Finset.card_eq_sum_card_fiberwise hf
  rw [hsum, card_filter_eq_sum_sq_fiber P I f hf]
  exact sq_sum_le_card_mul_sum_sq I (fun v => (P.filter (fun x => f x = v)).card)

/-- For any finite set `S : Finset ℕ` and any function `f : ℕ → ℕ`, the number of pairs
`(b, c) ∈ S ×ˢ S` with `f b = f c` is bounded by twice the number of strictly ordered pairs
`b < c` with `f c = f b` plus `S.card`. -/
lemma card_filter_eq_le_two_mul_lt_add_card (S : Finset ℕ) (f : ℕ → ℕ) :
    ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card ≤
      2 * ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ f p.2 = f p.1)).card + S.card := by
  let F := (S ×ˢ S).filter (fun p => f p.1 = f p.2)
  let F_lt := (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ f p.2 = f p.1)
  let F_gt := (S ×ˢ S).filter (fun p => p.2 < p.1 ∧ f p.1 = f p.2)
  let F_eq := (S ×ˢ S).filter (fun p => p.1 = p.2)
  have hsub : F ⊆ (F_lt ∪ F_gt) ∪ F_eq := by
    intro ⟨b, c⟩ hp
    simp only [F, F_lt, F_gt, F_eq, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product] at hp ⊢
    rcases lt_trichotomy b c with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨hp.1, hlt, hp.2.symm⟩)
    · exact Or.inr ⟨hp.1, rfl⟩
    · exact Or.inl (Or.inr ⟨hp.1, hgt, hp.2⟩)
  have hgt_le : F_gt.card ≤ F_lt.card := by
    apply Finset.card_le_card_of_injOn Prod.swap
    · intro ⟨b, c⟩ hp
      simp only [F_gt, F_lt, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Prod.swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2⟩
    · intro ⟨b₁, c₁⟩ _ ⟨b₂, c₂⟩ _ heq
      exact Prod.swap_injective heq
  have heq_le : F_eq.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro ⟨b, c⟩ hp
      simp only [F_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact hp.1.1
    · intro ⟨b₁, c₁⟩ h₁ ⟨b₂, c₂⟩ h₂ heq
      simp only [F_eq, Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      dsimp at heq
      ext <;> omega
  calc F.card
    _ ≤ ((F_lt ∪ F_gt) ∪ F_eq).card := Finset.card_le_card hsub
    _ ≤ (F_lt ∪ F_gt).card + F_eq.card := Finset.card_union_le _ _
    _ ≤ F_lt.card + F_gt.card + F_eq.card := by gcongr; exact Finset.card_union_le _ _
    _ ≤ 2 * F_lt.card + S.card := by omega

/-- Block Cauchy-Schwarz inequality on `shellFinset A k` at scale `m ≤ k`:
`(shellFinset A k).card ^ 2 ≤ 2 ^ (k - m) * (2 * R₀ + (shellFinset A k).card)`. -/
lemma shell_card_sq_le_two_pow_mul_same_block {A : Set ℕ} [DecidablePred (· ∈ A)]
    {k m : ℕ} (hmk : m ≤ k) :
    (shellFinset A k).card ^ 2 ≤
      2 ^ (k - m) *
        (2 * (((shellFinset A k ×ˢ shellFinset A k).filter
          (fun p => p.1 < p.2 ∧ p.2 / 2 ^ m = p.1 / 2 ^ m)).card) +
          (shellFinset A k).card) := by
  let S := shellFinset A k
  let I := Finset.Ico (2 ^ (k - m)) (2 ^ (k - m) + 2 ^ (k - m))
  have hI_card : I.card = 2 ^ (k - m) := by simp [I]
  have hf : ∀ x ∈ S, x / 2 ^ m ∈ I := by
    intro x hx
    simp only [S, shellFinset, I, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hpow1 : 2 ^ (k - m) * 2 ^ m = 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hmk]
    have hpow2 : (2 ^ (k - m) + 2 ^ (k - m)) * 2 ^ m = 2 ^ (k + 1) := by
      calc (2 ^ (k - m) + 2 ^ (k - m)) * 2 ^ m
        _ = 2 * (2 ^ (k - m) * 2 ^ m) := by ring
        _ = 2 * 2 ^ k := by rw [hpow1]
        _ = 2 ^ (k + 1) := by ring
    obtain ⟨h1, h2⟩ := div_two_pow_bounds x m
    constructor
    · by_contra hlt
      have hle : x / 2 ^ m + 1 ≤ 2 ^ (k - m) := by omega
      have hmul : (x / 2 ^ m + 1) * 2 ^ m ≤ 2 ^ (k - m) * 2 ^ m :=
        Nat.mul_le_mul_right (2 ^ m) hle
      have hmul2 : (x / 2 ^ m + 1) * 2 ^ m = (x / 2 ^ m) * 2 ^ m + 2 ^ m := by ring
      omega
    · by_contra hge
      have hle : 2 ^ (k - m) + 2 ^ (k - m) ≤ x / 2 ^ m := by omega
      have hmul : (2 ^ (k - m) + 2 ^ (k - m)) * 2 ^ m ≤ (x / 2 ^ m) * 2 ^ m :=
        Nat.mul_le_mul_right (2 ^ m) hle
      omega
  calc S.card ^ 2
    _ ≤ I.card * ((S ×ˢ S).filter (fun p => p.1 / 2 ^ m = p.2 / 2 ^ m)).card :=
      card_sq_le_card_mul_filter_eq S I (fun x => x / 2 ^ m) hf
    _ = 2 ^ (k - m) * ((S ×ˢ S).filter (fun p => p.1 / 2 ^ m = p.2 / 2 ^ m)).card := by
      rw [hI_card]
    _ ≤ 2 ^ (k - m) *
        (2 * (((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.2 / 2 ^ m = p.1 / 2 ^ m)).card) +
          S.card) :=
      Nat.mul_le_mul_left _ (card_filter_eq_le_two_mul_lt_add_card S (fun x => x / 2 ^ m))

/-- Convolution Cauchy-Schwarz inequality on `prefixFinset A t ×ˢ shellFinset A k`
at scale `m ≤ t ≤ k`:
`((prefixFinset A t).card * (shellFinset A k).card) ^ 2 ≤ (2 * 2 ^ (k - m)) * Q`. -/
lemma prefix_shell_conv_sq_le {A : Set ℕ} [DecidablePred (· ∈ A)]
    {m t k : ℕ} (hmt : m ≤ t) (htk : t ≤ k) :
    ((prefixFinset A t).card * (shellFinset A k).card) ^ 2 ≤
      (2 * 2 ^ (k - m)) *
        ((((prefixFinset A t ×ˢ shellFinset A k) ×ˢ
          (prefixFinset A t ×ˢ shellFinset A k)).filter
          (fun p => p.1.1 / 2 ^ m + p.1.2 / 2 ^ m = p.2.1 / 2 ^ m + p.2.2 / 2 ^ m)).card) := by
  let P := prefixFinset A t ×ˢ shellFinset A k
  let I := Finset.Ico (2 ^ (k - m)) (2 ^ (k - m) + 2 * 2 ^ (k - m))
  have hP_card : P.card = (prefixFinset A t).card * (shellFinset A k).card :=
    Finset.card_product _ _
  have hI_card : I.card = 2 * 2 ^ (k - m) := by simp [I]
  have hmk : m ≤ k := le_trans hmt htk
  have hf : ∀ x ∈ P, x.1 / 2 ^ m + x.2 / 2 ^ m ∈ I := by
    intro ⟨a, b⟩ hx
    simp only [P, prefixFinset, shellFinset, I, Finset.mem_product, Finset.mem_filter,
      Finset.mem_range, Finset.mem_Ico] at hx ⊢
    have hpow1 : 2 ^ (k - m) * 2 ^ m = 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hmk]
    have hpow2 : (2 ^ (k - m) + 2 ^ (k - m)) * 2 ^ m = 2 ^ (k + 1) := by
      calc (2 ^ (k - m) + 2 ^ (k - m)) * 2 ^ m
        _ = 2 * (2 ^ (k - m) * 2 ^ m) := by ring
        _ = 2 * 2 ^ k := by rw [hpow1]
        _ = 2 ^ (k + 1) := by ring
    have ht_le_k : 2 ^ t ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) htk
    obtain ⟨ha1, ha2⟩ := div_two_pow_bounds a m
    obtain ⟨hb1, hb2⟩ := div_two_pow_bounds b m
    constructor
    · by_contra hlt
      have h_add : b / 2 ^ m ≤ a / 2 ^ m + b / 2 ^ m := Nat.le_add_left _ _
      have hle : b / 2 ^ m + 1 ≤ 2 ^ (k - m) := by omega
      have hmul : (b / 2 ^ m + 1) * 2 ^ m ≤ 2 ^ (k - m) * 2 ^ m :=
        Nat.mul_le_mul_right (2 ^ m) hle
      have hmul2 : (b / 2 ^ m + 1) * 2 ^ m = (b / 2 ^ m) * 2 ^ m + 2 ^ m := by ring
      omega
    · by_contra hge
      have hle : 2 ^ (k - m) + 2 * 2 ^ (k - m) ≤ a / 2 ^ m + b / 2 ^ m := by omega
      have hmul : (2 ^ (k - m) + 2 * 2 ^ (k - m)) * 2 ^ m ≤ (a / 2 ^ m + b / 2 ^ m) * 2 ^ m :=
        Nat.mul_le_mul_right (2 ^ m) hle
      have hmul_lhs : (2 ^ (k - m) + 2 * 2 ^ (k - m)) * 2 ^ m = 3 * (2 ^ (k - m) * 2 ^ m) := by ring
      have hmul_rhs : (a / 2 ^ m + b / 2 ^ m) * 2 ^ m = (a / 2 ^ m) * 2 ^ m + (b / 2 ^ m) * 2 ^ m := by ring
      have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  rw [← hP_card, ← hI_card]
  exact card_sq_le_card_mul_filter_eq P I (fun x => x.1 / 2 ^ m + x.2 / 2 ^ m) hf

/-- Super-block convolution Cauchy-Schwarz inequality on `prefixFinset A t ×ˢ blockFinset A t v`
at scale `m ≤ t`:
`((prefixFinset A t).card * (blockFinset A t v).card) ^ 2 ≤ (2 * 2 ^ (t - m)) * Q_v`. -/
lemma prefix_block_conv_sq_le {A : Set ℕ} [DecidablePred (· ∈ A)]
    {m t : ℕ} (hmt : m ≤ t) (v : ℕ) :
    ((prefixFinset A t).card * (blockFinset A t v).card) ^ 2 ≤
      (2 * 2 ^ (t - m)) *
        ((((prefixFinset A t ×ˢ blockFinset A t v) ×ˢ
          (prefixFinset A t ×ˢ blockFinset A t v)).filter
          (fun p => p.1.1 / 2 ^ m + p.1.2 / 2 ^ m = p.2.1 / 2 ^ m + p.2.2 / 2 ^ m)).card) := by
  let P := prefixFinset A t ×ˢ blockFinset A t v
  let I := Finset.Ico (v * 2 ^ (t - m)) (v * 2 ^ (t - m) + 2 * 2 ^ (t - m))
  have hP_card : P.card = (prefixFinset A t).card * (blockFinset A t v).card :=
    Finset.card_product _ _
  have hI_card : I.card = 2 * 2 ^ (t - m) := by simp [I]
  have hf : ∀ x ∈ P, x.1 / 2 ^ m + x.2 / 2 ^ m ∈ I := by
    intro ⟨a, b⟩ hx
    simp only [P, prefixFinset, blockFinset, I, Finset.mem_product, Finset.mem_filter,
      Finset.mem_range, Finset.mem_Ico] at hx ⊢
    have hpow1 : 2 ^ (t - m) * 2 ^ m = 2 ^ t := by
      rw [← pow_add, Nat.sub_add_cancel hmt]
    obtain ⟨ha1, ha2⟩ := div_two_pow_bounds a m
    obtain ⟨hb1, hb2⟩ := div_two_pow_bounds b m
    constructor
    · by_contra hlt
      have h_add : b / 2 ^ m ≤ a / 2 ^ m + b / 2 ^ m := Nat.le_add_left _ _
      have hle : b / 2 ^ m + 1 ≤ v * 2 ^ (t - m) := by omega
      have hmul : (b / 2 ^ m + 1) * 2 ^ m ≤ (v * 2 ^ (t - m)) * 2 ^ m :=
        Nat.mul_le_mul_right (2 ^ m) hle
      have hmul2 : (b / 2 ^ m + 1) * 2 ^ m = (b / 2 ^ m) * 2 ^ m + 2 ^ m := by ring
      have hmul3 : (v * 2 ^ (t - m)) * 2 ^ m = v * (2 ^ (t - m) * 2 ^ m) := by ring
      rw [hpow1] at hmul3
      omega
    · by_contra hge
      have hle : v * 2 ^ (t - m) + 2 * 2 ^ (t - m) ≤ a / 2 ^ m + b / 2 ^ m := by omega
      have hmul : (v * 2 ^ (t - m) + 2 * 2 ^ (t - m)) * 2 ^ m ≤ (a / 2 ^ m + b / 2 ^ m) * 2 ^ m :=
        Nat.mul_le_mul_right (2 ^ m) hle
      have hmul_lhs : (v * 2 ^ (t - m) + 2 * 2 ^ (t - m)) * 2 ^ m =
          (v + 1) * (2 ^ (t - m) * 2 ^ m) + (2 ^ (t - m) * 2 ^ m) := by ring
      rw [hpow1] at hmul_lhs
      have hmul_rhs : (a / 2 ^ m + b / 2 ^ m) * 2 ^ m = (a / 2 ^ m) * 2 ^ m + (b / 2 ^ m) * 2 ^ m := by ring
      omega
  rw [← hP_card, ← hI_card]
  exact card_sq_le_card_mul_filter_eq P I (fun x => x.1 / 2 ^ m + x.2 / 2 ^ m) hf

/-- Quadruple decomposition into diagonal (`b / 2^m = c / 2^m`) and off-diagonal (`b < c` and
`c < b`) parts. -/
lemma quadruple_filter_le_diag_add_two_lt (U S : Finset ℕ) (m : ℕ) :
    (((U ×ˢ S) ×ˢ (U ×ˢ S)).filter
      (fun p => p.1.1 / 2 ^ m + p.1.2 / 2 ^ m = p.2.1 / 2 ^ m + p.2.2 / 2 ^ m)).card ≤
    ((U ×ˢ U).filter (fun p => p.1 / 2 ^ m = p.2 / 2 ^ m)).card *
      ((S ×ˢ S).filter (fun p => p.1 / 2 ^ m = p.2 / 2 ^ m)).card +
    2 * ∑ a₂ ∈ U,
      ((U ×ˢ (S ×ˢ S)).filter
        (fun t => t.2.1 < t.2.2 ∧ t.2.2 / 2 ^ m + a₂ / 2 ^ m = t.2.1 / 2 ^ m + t.1 / 2 ^ m)).card := by
  let Q := ((U ×ˢ S) ×ˢ (U ×ˢ S)).filter
    (fun p => p.1.1 / 2 ^ m + p.1.2 / 2 ^ m = p.2.1 / 2 ^ m + p.2.2 / 2 ^ m)
  let Q_eq := Q.filter (fun p => p.1.2 / 2 ^ m = p.2.2 / 2 ^ m)
  let Q_lt := Q.filter (fun p => p.1.2 / 2 ^ m < p.2.2 / 2 ^ m)
  let Q_gt := Q.filter (fun p => p.2.2 / 2 ^ m < p.1.2 / 2 ^ m)
  have hsub : Q ⊆ (Q_eq ∪ Q_lt) ∪ Q_gt := by
    intro p hp
    simp only [Q_eq, Q_lt, Q_gt, Finset.mem_union, Finset.mem_filter]
    rcases lt_trichotomy (p.1.2 / 2 ^ m) (p.2.2 / 2 ^ m) with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨hp, hlt⟩)
    · exact Or.inl (Or.inl ⟨hp, heq⟩)
    · exact Or.inr ⟨hp, hgt⟩
  have hgt_le : Q_gt.card ≤ Q_lt.card := by
    apply Finset.card_le_card_of_injOn Prod.swap
    · intro ⟨p₁, p₂⟩ hp
      simp only [Q_gt, Q_lt, Q, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Prod.swap] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.swap_injective heq
  let U_diag := (U ×ˢ U).filter (fun p => p.1 / 2 ^ m = p.2 / 2 ^ m)
  let S_diag := (S ×ˢ S).filter (fun p => p.1 / 2 ^ m = p.2 / 2 ^ m)
  have heq_le : Q_eq.card ≤ U_diag.card * S_diag.card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun p : (ℕ × ℕ) × (ℕ × ℕ) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
    · intro ⟨⟨a₁, b⟩, ⟨a₂, c⟩⟩ hp
      simp only [Q_eq, Q, U_diag, S_diag, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.1.1, hp.1.1.2.1⟩, by omega⟩, ⟨⟨hp.1.1.1.2, hp.1.1.2.2⟩, hp.2⟩⟩
    · intro ⟨⟨a₁, b₁⟩, ⟨a₂, c₁⟩⟩ _ ⟨⟨a₃, b₂⟩, ⟨a₄, c₂⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl
  let F (a₂ : ℕ) := (U ×ˢ (S ×ˢ S)).filter
    (fun t => t.2.1 < t.2.2 ∧ t.2.2 / 2 ^ m + a₂ / 2 ^ m = t.2.1 / 2 ^ m + t.1 / 2 ^ m)
  have hlt_le : Q_lt.card ≤ ∑ a₂ ∈ U, (F a₂).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_le_card_of_injOn
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (⟨p.2.1, (p.1.1, (p.1.2, p.2.2))⟩ : (_ : ℕ) × ℕ × ℕ × ℕ))
    · intro ⟨⟨a₁, b⟩, ⟨a₂, c⟩⟩ hp
      simp only [Q_lt, Q, F, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
        Finset.mem_product] at hp ⊢
      have hbc : b < c := by
        obtain ⟨hb1, hb2⟩ := div_two_pow_bounds b m
        obtain ⟨hc1, hc2⟩ := div_two_pow_bounds c m
        have hle : b / 2 ^ m + 1 ≤ c / 2 ^ m := hp.2
        have hmul : (b / 2 ^ m + 1) * 2 ^ m ≤ (c / 2 ^ m) * 2 ^ m :=
          Nat.mul_le_mul_right (2 ^ m) hle
        have hmul2 : (b / 2 ^ m + 1) * 2 ^ m = (b / 2 ^ m) * 2 ^ m + 2 ^ m := by ring
        omega
      exact ⟨hp.1.1.2.1, ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2.2⟩, hbc, by omega⟩
    · intro ⟨⟨a₁, b₁⟩, ⟨a₂, c₁⟩⟩ _ ⟨⟨a₃, b₂⟩, ⟨a₄, c₂⟩⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      rfl
  calc Q.card
    _ ≤ ((Q_eq ∪ Q_lt) ∪ Q_gt).card := Finset.card_le_card hsub
    _ ≤ (Q_eq ∪ Q_lt).card + Q_gt.card := Finset.card_union_le _ _
    _ ≤ Q_eq.card + Q_lt.card + Q_gt.card := by gcongr; exact Finset.card_union_le _ _
    _ ≤ U_diag.card * S_diag.card + 2 * ∑ a₂ ∈ U, (F a₂).card := by omega

lemma prefixFinset_subset_of_le (A : Set ℕ) [DecidablePred (· ∈ A)] {t k : ℕ} (htk : t ≤ k) :
    prefixFinset A t ⊆ prefixFinset A k := by
  intro x hx
  simp only [prefixFinset, Finset.mem_filter, Finset.mem_range] at hx ⊢
  have hpow : 2 ^ t ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) htk
  exact ⟨by omega, hx.2⟩

/-- Multi-shell bound for the off-diagonal quadruple sum with `U = prefixFinset A t`
across any finite set `K` of shells `k ≥ t`. -/
lemma sum_quadruple_prefix_le {A : Set ℕ} [DecidablePred (· ∈ A)] (h_triple : IsB3 A)
    (K : Finset ℕ) (m t : ℕ) (htK : ∀ k ∈ K, t ≤ k) :
    (∑ k ∈ K, ∑ a₂ ∈ prefixFinset A t,
      ((prefixFinset A t ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun x => x.2.1 < x.2.2 ∧ x.2.2 / 2 ^ m + a₂ / 2 ^ m = x.2.1 / 2 ^ m + x.1 / 2 ^ m)).card) ≤
      (prefixFinset A t).card * (3 * 2 ^ m) := by
  calc ∑ k ∈ K, ∑ a₂ ∈ prefixFinset A t,
      ((prefixFinset A t ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun x => x.2.1 < x.2.2 ∧ x.2.2 / 2 ^ m + a₂ / 2 ^ m = x.2.1 / 2 ^ m + x.1 / 2 ^ m)).card
    _ ≤ ∑ k ∈ K, ∑ a₂ ∈ prefixFinset A t,
      ((prefixFinset A k ×ˢ (shellFinset A k ×ˢ shellFinset A k)).filter
        (fun x => x.2.1 < x.2.2 ∧ x.2.2 / 2 ^ m + a₂ / 2 ^ m = x.2.1 / 2 ^ m + x.1 / 2 ^ m)).card := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro a₂ _
      apply Finset.card_le_card
      intro ⟨a₁, b, c⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
      exact ⟨⟨prefixFinset_subset_of_le A (htK k hk) hx.1.1, hx.1.2⟩, hx.2⟩
    _ ≤ (prefixFinset A t).card * (3 * 2 ^ m) :=
      sum_quadruple_div_eq_le h_triple K (prefixFinset A t) m

/-- For any finite subset `U` of `A` and any `a₁ : ℕ`, the fiber of `a₂ ∈ U` with
`a₁ / 2^m = a₂ / 2^m` is contained in `blockFinset A m (a₁ / 2^m)`. -/
lemma fiber_div_eq_subset_blockFinset {A : Set ℕ} [DecidablePred (· ∈ A)]
    {U : Finset ℕ} (hUA : ∀ x ∈ U, x ∈ A) (m a₁ : ℕ) :
    U.filter (fun a₂ => a₁ / 2 ^ m = a₂ / 2 ^ m) ⊆ blockFinset A m (a₁ / 2 ^ m) := by
  intro a₂ ha₂
  simp only [blockFinset, Finset.mem_filter, Finset.mem_Ico] at ha₂ ⊢
  obtain ⟨h1, h2⟩ := div_two_pow_bounds a₂ m
  have hmul : (a₁ / 2 ^ m + 1) * 2 ^ m = (a₁ / 2 ^ m) * 2 ^ m + 2 ^ m := by ring
  rw [← ha₂.2] at h1 h2
  exact ⟨⟨by omega, by omega⟩, hUA a₂ ha₂.1⟩

/-- Every equal-quotient fiber of a finite subset `U` of `A` at scale `2^m` has cube
at most `27 * 2^m`. -/
lemma card_fiber_div_eq_cubed_le {A : Set ℕ} [DecidablePred (· ∈ A)] (h_triple : IsB3 A)
    {U : Finset ℕ} (hUA : ∀ x ∈ U, x ∈ A) (m a₁ : ℕ) :
    ((U.filter (fun a₂ => a₁ / 2 ^ m = a₂ / 2 ^ m)).card) ^ 3 ≤ 27 * 2 ^ m := by
  calc ((U.filter (fun a₂ => a₁ / 2 ^ m = a₂ / 2 ^ m)).card) ^ 3
    _ ≤ (blockFinset A m (a₁ / 2 ^ m)).card ^ 3 :=
      Nat.pow_le_pow_left (Finset.card_le_card (fiber_div_eq_subset_blockFinset hUA m a₁)) 3
    _ ≤ 27 * 2 ^ m := card_blockFinset_cubed_le h_triple m (a₁ / 2 ^ m)

/-- The diagonal pair count `((U ×ˢ U).filter (fun p => p.1 / 2^m = p.2 / 2^m)).card`
equals the sum over `a₁ ∈ U` of the fiber cardinalities. -/
lemma card_diag_eq_sum_fiber (U : Finset ℕ) (m : ℕ) :
    ((U ×ˢ U).filter (fun p => p.1 / 2 ^ m = p.2 / 2 ^ m)).card =
      ∑ a₁ ∈ U, (U.filter (fun a₂ => a₁ / 2 ^ m = a₂ / 2 ^ m)).card := by
  have hpart : ((U ×ˢ U).filter (fun p => p.1 / 2 ^ m = p.2 / 2 ^ m)).card =
      ∑ a₁ ∈ U, (((U ×ˢ U).filter (fun p => p.1 / 2 ^ m = p.2 / 2 ^ m)).filter
        (fun p => p.1 = a₁)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    exact hp.1.1
  rw [hpart]
  apply Finset.sum_congr rfl
  intro a₁ ha₁
  have heq : (((U ×ˢ U).filter (fun p => p.1 / 2 ^ m = p.2 / 2 ^ m)).filter
      (fun p => p.1 = a₁)) =
      ({a₁} : Finset ℕ) ×ˢ (U.filter (fun a₂ => a₁ / 2 ^ m = a₂ / 2 ^ m)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨_, hy⟩, hxy⟩, rfl⟩
      exact ⟨rfl, hy, hxy⟩
    · rintro ⟨rfl, hy, hxy⟩
      exact ⟨⟨⟨ha₁, hy⟩, hxy⟩, rfl⟩
  rw [heq, Finset.card_product, Finset.card_singleton, one_mul]

/-- If every equal-quotient fiber of `U` at scale `2^m` has cardinality at most `M`,
then the diagonal pair count is at most `U.card * M`. -/
lemma card_diag_le_card_mul (U : Finset ℕ) (m M : ℕ)
    (hM : ∀ a₁ ∈ U, (U.filter (fun a₂ => a₁ / 2 ^ m = a₂ / 2 ^ m)).card ≤ M) :
    ((U ×ˢ U).filter (fun p => p.1 / 2 ^ m = p.2 / 2 ^ m)).card ≤ U.card * M := by
  rw [card_diag_eq_sum_fiber]
  calc ∑ a₁ ∈ U, (U.filter (fun a₂ => a₁ / 2 ^ m = a₂ / 2 ^ m)).card
    _ ≤ ∑ _a₁ ∈ U, M := Finset.sum_le_sum hM
    _ = U.card * M := by simp

/-- The cube of the diagonal pair count on any finite subset `U` of `A` at scale `2^m`
is at most `27 * 2^m * U.card ^ 3`. -/
lemma card_diag_cubed_le {A : Set ℕ} [DecidablePred (· ∈ A)] (h_triple : IsB3 A)
    {U : Finset ℕ} (hUA : ∀ x ∈ U, x ∈ A) (m : ℕ) :
    (((U ×ˢ U).filter (fun p => p.1 / 2 ^ m = p.2 / 2 ^ m)).card) ^ 3 ≤
      27 * 2 ^ m * U.card ^ 3 := by
  let f (a₁ : ℕ) := (U.filter (fun a₂ => a₁ / 2 ^ m = a₂ / 2 ^ m)).card
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨a₀, ha₀, hmax⟩ := U.exists_max_image f hne
    have hdiag : ((U ×ˢ U).filter (fun p => p.1 / 2 ^ m = p.2 / 2 ^ m)).card ≤ U.card * f a₀ :=
      card_diag_le_card_mul U m (f a₀) hmax
    have hcube : (f a₀) ^ 3 ≤ 27 * 2 ^ m := card_fiber_div_eq_cubed_le h_triple hUA m a₀
    calc (((U ×ˢ U).filter (fun p => p.1 / 2 ^ m = p.2 / 2 ^ m)).card) ^ 3
      _ ≤ (U.card * f a₀) ^ 3 := Nat.pow_le_pow_left hdiag 3
      _ = U.card ^ 3 * (f a₀) ^ 3 := by ring
      _ ≤ U.card ^ 3 * (27 * 2 ^ m) := Nat.mul_le_mul_left _ hcube
      _ = 27 * 2 ^ m * U.card ^ 3 := by ring

end Erdos41
