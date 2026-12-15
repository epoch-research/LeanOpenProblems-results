import FormalConjecturesUtil

/-!
# Structural Theorems for Erdős Problem 431 (Ostmann's Inverse Goldbach Problem)

This file formalizes key structural properties of any putative asymptotic additive decomposition
of the prime numbers `A + B =ᶠ[Filter.cofinite] {n | n.Prime}`:

1. **Eventual Exactness (`eventually_iff_prime`)**: Existence of a threshold `N₀` above which
   `n ∈ A + B ↔ n.Prime`.
2. **Global Primality (`prime_add_of_ge`)**: Every sum `a + b ≥ N₀` (`a ∈ A, b ∈ B`) is prime.
3. **Fundamental Modular Exactness (`eq_of_modEq_of_add_eq_prime`)**: If `a₀ ∈ A, b₀ ∈ B` represent
   a prime `p = a₀ + b₀`, then `a₀` is the unique element of `A` (with `a + b₀ ≥ N₀`) congruent to
   `a₀` modulo `p`.
4. **Singleton Exclusion Principle (`not_dvd_add_of_modEq_ne`)**: If a residue class modulo a prime
   `p` contains two distinct elements `a₁ ≠ a₂` of `A` (with `aᵢ + b ≥ N₀`), then `p ∤ (a₁ + b)`.
5. **Composite Modulus Global Exclusion (`not_dvd_add_of_not_prime`)**: If `m > 1` is composite,
   then `m ∤ (a + b)` for all `a ∈ A, b ∈ B` with `a + b ≥ max N₀ (m + 1)`.
6. **CRT Truncation & Universal Coprimality (`exists_ge_and_add_modEq`)**: For every modulus `q ≥ 1`,
   every truncation threshold `Z`, and every coprime residue class `r` (`r.Coprime q`), there exist
   `a ∈ A` and `b ∈ B` with `a ≥ Z`, `b ≥ Z`, and `a + b ≡ r [MOD q]`.
-/

namespace Erdos431

open scoped Pointwise

/-- If `A + B =ᶠ[Filter.cofinite] {n | n.Prime}`, there is a threshold `N₀` such that
for all `n ≥ N₀`, `n ∈ A + B ↔ n.Prime`. -/
theorem eventually_iff_prime {A B : Set ℕ}
    (hAB : (A + B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime}) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime := by
  have hfin : {n : ℕ | (n ∈ A + B) ≠ (n ∈ {m : ℕ | m.Prime})}.Finite := hAB
  obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
  refine ⟨N₀ + 1, fun n hn => ?_⟩
  by_contra hne
  have hmem : n ∈ {x : ℕ | (x ∈ A + B) ≠ (x ∈ {m : ℕ | m.Prime})} :=
    mt eq_iff_iff.mp hne
  exact Nat.not_lt.mpr hn (Nat.lt_succ_of_le (hN₀ hmem))

/-- Every sum `a + b ≥ N₀` with `a ∈ A` and `b ∈ B` is prime. -/
theorem prime_add_of_ge {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ B) (hge : N₀ ≤ a + b) :
    (a + b).Prime :=
  (hN₀ (a + b) hge).mp ⟨a, ha, b, hb, rfl⟩

/-- **Fundamental Modular Exactness**: If `a₀ ∈ A` and `b₀ ∈ B` satisfy `a₀ + b₀ = p` with `1 < p`,
and `a ∈ A` satisfies `a + b₀ ≥ N₀` and `a ≡ a₀ [MOD p]`, then `a = a₀`. -/
theorem eq_of_modEq_of_add_eq_prime {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime)
    {a₀ b₀ a p : ℕ} (hb₀ : b₀ ∈ B) (ha : a ∈ A)
    (hp : a₀ + b₀ = p) (hp1 : 1 < p) (hge : N₀ ≤ a + b₀) (hmod : a ≡ a₀ [MOD p]) :
    a = a₀ := by
  have hprime : (a + b₀).Prime := prime_add_of_ge hN₀ ha hb₀ hge
  have hmod_sum : a + b₀ ≡ p [MOD p] := hp ▸ hmod.add_right b₀
  have hdvd : p ∣ a + b₀ := by
    rw [Nat.ModEq, Nat.mod_self] at hmod_sum
    exact Nat.dvd_of_mod_eq_zero hmod_sum
  rcases (Nat.dvd_prime hprime).mp hdvd with rfl | hsum_eq
  · omega
  · omega

/-- **Singleton Exclusion Principle**: If `a₁, a₂ ∈ A` (`a₁ ≠ a₂`) lie in the same residue class
modulo `p`, then for every `b ∈ B` with `a₁ + b ≥ N₀` and `a₂ + b ≥ N₀`, `p ∤ (a₁ + b)`. -/
theorem not_dvd_add_of_modEq_ne {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime)
    {a₁ a₂ b p : ℕ} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb : b ∈ B)
    (hne : a₁ ≠ a₂) (hge₁ : N₀ ≤ a₁ + b) (hge₂ : N₀ ≤ a₂ + b)
    (hmod : a₁ ≡ a₂ [MOD p]) (hp : 1 < p) :
    ¬ p ∣ (a₁ + b) := by
  intro hdvd
  have hprime₁ : (a₁ + b).Prime := prime_add_of_ge hN₀ ha₁ hb hge₁
  have hprime₂ : (a₂ + b).Prime := prime_add_of_ge hN₀ ha₂ hb hge₂
  have heq₁ : p = a₁ + b :=
    ((Nat.dvd_prime hprime₁).mp hdvd).resolve_left (Nat.ne_of_gt hp)
  have hdvd₂ : p ∣ (a₂ + b) := by
    have hcongr : a₁ + b ≡ a₂ + b [MOD p] := hmod.add_right b
    exact (Nat.ModEq.dvd_iff hcongr dvd_rfl).mp hdvd
  have heq₂ : p = a₂ + b :=
    ((Nat.dvd_prime hprime₂).mp hdvd₂).resolve_left (Nat.ne_of_gt hp)
  omega

/-- **Composite Modulus Global Exclusion**: If `m > 1` is not prime, then `m ∤ (a + b)` for all
`a ∈ A, b ∈ B` with `a + b ≥ N₀`. -/
theorem not_dvd_add_of_not_prime {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime)
    {a b m : ℕ} (ha : a ∈ A) (hb : b ∈ B) (hge : N₀ ≤ a + b)
    (hm1 : 1 < m) (hm_comp : ¬ m.Prime) :
    ¬ m ∣ (a + b) := by
  intro hdvd
  have hprime : (a + b).Prime := prime_add_of_ge hN₀ ha hb hge
  rcases (Nat.dvd_prime hprime).mp hdvd with rfl | rfl
  · omega
  · exact hm_comp hprime

/-- Given `Z : ℕ`, `q ≠ 0`, and `r` coprime to `q`, there exist `a ∈ A` and `b ∈ B`
with `N₀ ≤ a + b`, `Z < a + b`, and `a + b ≡ r [MOD q]`. -/
theorem exists_gt_and_add_modEq_step {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime)
    {q r : ℕ} (hq : q ≠ 0) (hcop : r.Coprime q) (Z : ℕ) :
    ∃ a ∈ A, ∃ b ∈ B, N₀ ≤ a + b ∧ (a + b) ≡ r [MOD q] ∧ Z < a + b := by
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max N₀ Z) hq hcop
  have hp_ge_N₀ : N₀ ≤ p := le_trans (le_max_left N₀ Z) (Nat.le_of_lt hp_gt)
  have hp_gt_Z : Z < p := lt_of_le_of_lt (le_max_right N₀ Z) hp_gt
  obtain ⟨a, ha, b, hb, hab⟩ := (hN₀ p hp_ge_N₀).mpr hp_prime
  have hab' : a + b = p := hab
  refine ⟨a, ha, b, hb, ?_, ?_, ?_⟩
  · omega
  · rw [hab']; exact hp_mod
  · omega

/-- **Explicit Shift-Avoidance Lemma**: If `a₀, a₁ ∈ A` with `a₀ < a₁`, and `ℓ > N₀` is a prime
such that `p > ℓ` satisfies `p + a₁ ≡ a₀ [MOD ℓ]`, then for every `b ∈ B`, `a₀ + b ≠ p`. -/
theorem add_ne_of_add_modEq {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime)
    {a₀ a₁ b p ℓ : ℕ} (ha₁ : a₁ ∈ A) (hb : b ∈ B)
    (hlt : a₀ < a₁) (hℓ_ge : N₀ ≤ ℓ) (hℓ_gt1 : 1 < ℓ) (hp_gt : ℓ < p)
    (hmod : p + a₁ ≡ a₀ [MOD ℓ]) :
    a₀ + b ≠ p := by
  intro heq
  have hge₁ : N₀ ≤ a₁ + b := by omega
  have hprime₁ : (a₁ + b).Prime := prime_add_of_ge hN₀ ha₁ hb hge₁
  have hcongr : a₁ + b + a₀ ≡ a₀ [MOD ℓ] := by
    have h1 : a₁ + b + a₀ = p + a₁ := by omega
    rw [h1]
    exact hmod
  have hmod0 : a₁ + b ≡ 0 [MOD ℓ] :=
    Nat.ModEq.add_right_cancel' a₀ (by simpa using hcongr)
  have hdvd : ℓ ∣ (a₁ + b) := Nat.dvd_of_mod_eq_zero hmod0
  rcases (Nat.dvd_prime hprime₁).mp hdvd with rfl | hsum_eq
  · omega
  · omega

/-- **One-Sided Universal Avoidance**: If `a ∈ A` satisfies `max N₀ ℓ < a` with `1 < ℓ`,
then for *every* `b ∈ B` (without any truncation on `B`), `ℓ ∤ (a + b)`. -/
theorem not_dvd_add_of_gt_left {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime)
    {a b ℓ : ℕ} (ha : a ∈ A) (hb : b ∈ B)
    (hℓ1 : 1 < ℓ) (ha_gt : max N₀ ℓ < a) :
    ¬ ℓ ∣ (a + b) := by
  intro hdvd
  have hge : N₀ ≤ a + b := by omega
  have hprime : (a + b).Prime := prime_add_of_ge hN₀ ha hb hge
  rcases (Nat.dvd_prime hprime).mp hdvd with rfl | hsum_eq
  · omega
  · omega

/-- **One-Sided Universal Coprimality**: For any modulus `q ≥ 1`, if `a ∈ A` satisfies
`max N₀ q < a`, then for *every* `b ∈ B`, `(a + b).Coprime q`. -/
theorem coprime_add_of_gt_left {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime)
    {a b q : ℕ} (ha : a ∈ A) (hb : b ∈ B) (hq : 0 < q) (ha_gt : max N₀ q < a) :
    (a + b).Coprime q := by
  have hge : N₀ ≤ a + b := by omega
  have hprime : (a + b).Prime := prime_add_of_ge hN₀ ha hb hge
  rw [Nat.Prime.coprime_iff_not_dvd hprime]
  intro hdvd
  have hle : a + b ≤ q := Nat.le_of_dvd hq hdvd
  omega

/-- **Difference-Sum Universal Coprimality**: For any two elements `a₀ < a₁` of `A`
with `N₀ ≤ a₀`, and *every* `b ∈ B`, `a₁ - a₀` is coprime to `a₀ + b`. -/
theorem coprime_sub_add_of_lt {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime)
    {a₀ a₁ b : ℕ} (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A) (hb : b ∈ B)
    (hlt : a₀ < a₁) (hge₀ : N₀ ≤ a₀) :
    (a₀ + b).Coprime (a₁ - a₀) := by
  have hp₀ : (a₀ + b).Prime := prime_add_of_ge hN₀ ha₀ hb (by omega)
  have hp₁ : (a₁ + b).Prime := prime_add_of_ge hN₀ ha₁ hb (by omega)
  rw [Nat.Prime.coprime_iff_not_dvd hp₀]
  intro hdvd
  have hsum : a₁ + b = (a₁ - a₀) + (a₀ + b) := by omega
  have hdvd₁ : (a₀ + b) ∣ (a₁ + b) := hsum ▸ dvd_add hdvd dvd_rfl
  rcases (Nat.dvd_prime hp₁).mp hdvd₁ with heq1 | heq2
  · exact hp₀.ne_one heq1
  · omega

/-- Every prime strictly greater than `3` is congruent to `1` or `5` modulo `6`. -/
theorem prime_mod_six {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := by
    rw [Nat.Prime.dvd_iff_eq hp (by decide)]
    omega
  have h3 : ¬ 3 ∣ p := by
    rw [Nat.Prime.dvd_iff_eq hp (by decide)]
    omega
  omega

/-- **Global Modulo 6 Rigidity**: For any `a₁, a₂ ∈ A` and `b₁, b₂ ∈ B` with `aᵢ + bⱼ ≥ max N₀ 4`,
either `a₁ ≡ a₂ [MOD 6]` or `b₁ ≡ b₂ [MOD 6]`. -/
theorem modEq_six_or_modEq_six {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime)
    {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (h11 : max N₀ 4 ≤ a₁ + b₁) (h12 : max N₀ 4 ≤ a₁ + b₂)
    (h21 : max N₀ 4 ≤ a₂ + b₁) (h22 : max N₀ 4 ≤ a₂ + b₂) :
    a₁ ≡ a₂ [MOD 6] ∨ b₁ ≡ b₂ [MOD 6] := by
  have hp11 := prime_mod_six (prime_add_of_ge hN₀ ha₁ hb₁ (le_trans (le_max_left _ _) h11)) (by omega)
  have hp12 := prime_mod_six (prime_add_of_ge hN₀ ha₁ hb₂ (le_trans (le_max_left _ _) h12)) (by omega)
  have hp21 := prime_mod_six (prime_add_of_ge hN₀ ha₂ hb₁ (le_trans (le_max_left _ _) h21)) (by omega)
  have hp22 := prime_mod_six (prime_add_of_ge hN₀ ha₂ hb₂ (le_trans (le_max_left _ _) h22)) (by omega)
  simp only [Nat.ModEq]
  omega

/-- **100% Global Modulo 6 Homogeneity**: If `B` contains two elements `b₁, b₂ ≥ max N₀ 4`
with `b₁ ≢ b₂ [MOD 6]`, then *every* pair of elements `a₁, a₂ ∈ A` (even below `N₀`) satisfies
`a₁ ≡ a₂ [MOD 6]`. -/
theorem all_modEq_six_of_exists_ne {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime)
    {b₁ b₂ : ℕ} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (hb₁_ge : max N₀ 4 ≤ b₁) (hb₂_ge : max N₀ 4 ≤ b₂)
    (hb_ne : ¬ (b₁ ≡ b₂ [MOD 6]))
    {a₁ a₂ : ℕ} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) :
    a₁ ≡ a₂ [MOD 6] := by
  refine (modEq_six_or_modEq_six hN₀ ha₁ ha₂ hb₁ hb₂
    (by omega) (by omega) (by omega) (by omega)).resolve_right hb_ne

/-- **Disjointness of Residue Classes in `ZMod m`**: For any modulus `m > 1`, if `U ⊆ ZMod m`
consists of residues of `a ∈ A` with `a > max N₀ m` and `V ⊆ ZMod m` consists of negated residues
`-(b : ZMod m)` of `b ∈ B`, then `Disjoint U V` and `U.card + V.card ≤ m`. -/
theorem card_add_card_le_of_gt_left {A B : Set ℕ} {N₀ m : ℕ} [NeZero m]
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime) (hm1 : 1 < m)
    {U V : Finset (ZMod m)}
    (hU : ∀ u ∈ U, ∃ a ∈ A, max N₀ m < a ∧ (a : ZMod m) = u)
    (hV : ∀ v ∈ V, ∃ b ∈ B, - (b : ZMod m) = v) :
    Disjoint U V ∧ U.card + V.card ≤ m := by
  have hdisj : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro u huU huV
    obtain ⟨a, ha, ha_gt, rfl⟩ := hU u huU
    obtain ⟨b, hb, hbv⟩ := hV (a : ZMod m) huV
    have hsum0 : ((a + b : ℕ) : ZMod m) = 0 := by
      push_cast
      rw [← hbv, neg_add_cancel]
    have hdvd : m ∣ (a + b) := (ZMod.natCast_eq_zero_iff (a + b) m).mp hsum0
    exact not_dvd_add_of_gt_left hN₀ ha hb hm1 ha_gt hdvd
  refine ⟨hdisj, ?_⟩
  calc U.card + V.card = (U ∪ V).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ : Finset (ZMod m)).card := Finset.card_le_univ (U ∪ V)
    _ = m := ZMod.card m

/-- **Strict Prime Residue Bound (`#U + #V + 1 ≤ p`)**: For any prime `p ≥ N₀`, if `U ⊆ ZMod p`
consists of residues of `a ∈ A` with `a > p` and `V ⊆ ZMod p` consists of negated residues
`-(b : ZMod p)` of `b ∈ B` with `b > p`, then there is a residue class `(a₀ : ZMod p) ∉ U ∪ V`
coming from a representation `a₀ + b₀ = p`, and hence `U.card + V.card + 1 ≤ p`. -/
theorem card_add_card_add_one_le_of_prime {A B : Set ℕ} {N₀ p : ℕ} [NeZero p]
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime) (hp_ge : N₀ ≤ p) (hp_prime : p.Prime)
    {U V : Finset (ZMod p)}
    (hU : ∀ u ∈ U, ∃ a ∈ A, p < a ∧ (a : ZMod p) = u)
    (hV : ∀ v ∈ V, ∃ b ∈ B, p < b ∧ - (b : ZMod p) = v) :
    U.card + V.card + 1 ≤ p := by
  have hp1 : 1 < p := hp_prime.one_lt
  have hmax : max N₀ p = p := max_eq_right hp_ge
  have hUV : Disjoint U V := (card_add_card_le_of_gt_left hN₀ hp1
    (fun u hu => by obtain ⟨a, ha, hgt, rfl⟩ := hU u hu; exact ⟨a, ha, by omega, rfl⟩)
    (fun v hv => by obtain ⟨b, hb, _, hbv⟩ := hV v hv; exact ⟨b, hb, hbv⟩)).1
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := (hN₀ p hp_ge).mpr hp_prime
  have hab₀' : a₀ + b₀ = p := hab₀
  have ha₀_not_U : (a₀ : ZMod p) ∉ U := by
    intro hmem
    obtain ⟨a, ha, ha_gt, heq⟩ := hU (a₀ : ZMod p) hmem
    have hmod : a ≡ a₀ [MOD p] := (ZMod.natCast_eq_natCast_iff a a₀ p).mp heq
    have ha_eq : a = a₀ := eq_of_modEq_of_add_eq_prime hN₀ hb₀ ha hab₀' hp1 (by omega) hmod
    omega
  have ha₀_not_V : (a₀ : ZMod p) ∉ V := by
    intro hmem
    obtain ⟨b, hb, hb_gt, heq⟩ := hV (a₀ : ZMod p) hmem
    have hb₀_eq : (a₀ : ZMod p) = - (b₀ : ZMod p) := by
      have h0 : ((a₀ + b₀ : ℕ) : ZMod p) = 0 := by rw [hab₀', ZMod.natCast_self]
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hneg_eq : (b : ZMod p) = (b₀ : ZMod p) := neg_injective (heq.trans hb₀_eq)
    have hmod : b ≡ b₀ [MOD p] := (ZMod.natCast_eq_natCast_iff b b₀ p).mp hneg_eq
    have hN₀' : ∀ n ≥ N₀, n ∈ B + A ↔ n.Prime := by
       rw [add_comm B A]; exact hN₀
    have hb_eq : b = b₀ := eq_of_modEq_of_add_eq_prime hN₀' ha₀ hb (by omega) hp1 (by omega) hmod
    omega
  have hnot_union : (a₀ : ZMod p) ∉ U ∪ V := Finset.notMem_union.mpr ⟨ha₀_not_U, ha₀_not_V⟩
  calc U.card + V.card + 1 = (U ∪ V).card + 1 := by rw [Finset.card_union_of_disjoint hUV]
    _ = (insert (a₀ : ZMod p) (U ∪ V)).card := (Finset.card_insert_of_notMem hnot_union).symm
    _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
    _ = p := ZMod.card p

/-- Helper lemma for CRT truncation: given `q ≠ 0`, `r.Coprime q`, and `k : ℕ`, if `A` is infinite,
there is a refined modulus `q' ≠ 0`, a coprime residue `r'`, and a threshold `L` such that any sum
`a + b > L` (`a ∈ A, b ∈ B`) with `a + b ≡ r' [MOD q']` satisfies `a + b ≡ r [MOD q]` and `a ≠ k`. -/
theorem exists_mod_avoid_left {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime) (hA : A.Infinite)
    (k : ℕ) {q r : ℕ} (hq : q ≠ 0) (hcop : r.Coprime q) :
    ∃ q' r' L : ℕ, q' ≠ 0 ∧ r'.Coprime q' ∧
      ∀ a ∈ A, ∀ b ∈ B, L < a + b → a + b ≡ r' [MOD q'] →
        a + b ≡ r [MOD q] ∧ a ≠ k := by
  obtain ⟨a₁, ha₁, hk_lt⟩ := hA.exists_gt k
  obtain ⟨ℓ, hℓ_ge, hℓ_prime⟩ := Nat.exists_infinite_primes (max N₀ (max q a₁) + 2)
  have hℓ_gt_N₀ : N₀ ≤ ℓ := by omega
  have hℓ_gt1 : 1 < ℓ := hℓ_prime.one_lt
  have hℓ_gt_q : q < ℓ := by omega
  have hℓ_gt_a₁ : a₁ < ℓ := by omega
  have hqℓ_cop : q.Coprime ℓ := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ_prime]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hℓ_gt_q
  let r_ℓ : ℕ := ℓ - (a₁ - k)
  have hr_ℓ_cop : r_ℓ.Coprime ℓ := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ_prime]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  obtain ⟨r', hr'q, hr'ℓ⟩ := Nat.chineseRemainder hqℓ_cop r r_ℓ
  have hr'q_cop : r'.Coprime q := by
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec, hr'q, ← Nat.gcd_rec]
    exact hcop.symm
  have hr'ℓ_cop : r'.Coprime ℓ := by
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec, hr'ℓ, ← Nat.gcd_rec]
    exact hr_ℓ_cop.symm
  refine ⟨q * ℓ, r', ℓ, mul_ne_zero hq (by omega), hr'q_cop.mul_right hr'ℓ_cop, ?_⟩
  intro a ha b hb hgt hmod'
  have hmod_q : a + b ≡ r [MOD q] := (hmod'.of_mul_right ℓ).trans hr'q
  have hmod_ℓ : a + b ≡ r_ℓ [MOD ℓ] := (hmod'.of_mul_left q).trans hr'ℓ
  refine ⟨hmod_q, ?_⟩
  intro hak
  rw [hak] at hgt hmod_ℓ
  have hadd_mod : (k + b) + a₁ ≡ k [MOD ℓ] := by
    calc (k + b) + a₁ ≡ r_ℓ + a₁ [MOD ℓ] := hmod_ℓ.add_right a₁
      _ = ℓ + k := by omega
      _ ≡ 0 + k [MOD ℓ] := (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).add_right k
      _ = k := zero_add k
  exact add_ne_of_add_modEq hN₀ ha₁ hb hk_lt hℓ_gt_N₀ hℓ_gt1 hgt hadd_mod rfl

/-- **Full CRT Truncation Theorem**: For every threshold `k : ℕ`, every `M : ℕ`, every modulus
`q ≠ 0`, and every coprime residue class `r` (`r.Coprime q`), there exist `a ∈ A` and `b ∈ B`
with `k ≤ a`, `k ≤ b`, `M < a + b`, and `a + b ≡ r [MOD q]`. -/
theorem exists_ge_and_add_modEq {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime) (hA : A.Infinite) (hB : B.Infinite)
    (k : ℕ) :
    ∀ (M : ℕ) {q r : ℕ}, q ≠ 0 → r.Coprime q →
      ∃ a ∈ A, ∃ b ∈ B, k ≤ a ∧ k ≤ b ∧ M < a + b ∧ a + b ≡ r [MOD q] := by
  induction k with
  | zero =>
    intro M q r hq hcop
    obtain ⟨a, ha, b, hb, _, hmod, hgt⟩ := exists_gt_and_add_modEq_step hN₀ hq hcop M
    exact ⟨a, ha, b, hb, Nat.zero_le a, Nat.zero_le b, hgt, hmod⟩
  | succ k ih =>
    intro M q r hq hcop
    have hN₀_symm : ∀ n ≥ N₀, n ∈ B + A ↔ n.Prime := by rw [add_comm B A]; exact hN₀
    obtain ⟨q₁, r₁, L₁, hq₁, hcop₁, havoidA⟩ := exists_mod_avoid_left hN₀ hA k hq hcop
    obtain ⟨q₂, r₂, L₂, hq₂, hcop₂, havoidB⟩ := exists_mod_avoid_left hN₀_symm hB k hq₁ hcop₁
    obtain ⟨a, ha, b, hb, hka, hkb, hgt, hmod₂⟩ :=
      ih (max M (max L₁ L₂)) hq₂ hcop₂
    have hmod₂_symm : b + a ≡ r₂ [MOD q₂] := by rw [add_comm]; exact hmod₂
    obtain ⟨hmod₁_symm, hbk_ne⟩ := havoidB b hb a ha (by omega) hmod₂_symm
    have hmod₁ : a + b ≡ r₁ [MOD q₁] := by rw [add_comm]; exact hmod₁_symm
    obtain ⟨hmod_r, hak_ne⟩ := havoidA a ha b hb (by omega) hmod₁
    exact ⟨a, ha, b, hb, by omega, by omega, by omega, hmod_r⟩

/-- **Unconditional Global Modulo 6 Dichotomy**: For *any* infinite sets `A, B ⊆ ℕ` with
`A + B =ᶠ[Filter.cofinite] {n | n.Prime}`, either 100% of `A` lies in a single residue class
modulo `6`, or 100% of `B` lies in a single residue class modulo `6` (with zero exceptions). -/
theorem unconditional_modEq_six {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime) (hA : A.Infinite) (hB : B.Infinite) :
    (∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≡ a₂ [MOD 6]) ∨ (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≡ b₂ [MOD 6]) := by
  obtain ⟨a₁, ha₁, b₁, hb₁, hka₁, hkb₁, _, hmod₁⟩ :=
    exists_ge_and_add_modEq hN₀ hA hB (max N₀ 4) 0 (q := 6) (r := 1) (by decide) (by decide)
  obtain ⟨a₂, ha₂, b₂, hb₂, hka₂, hkb₂, _, hmod₅⟩ :=
    exists_ge_and_add_modEq hN₀ hA hB (max N₀ 4) 0 (q := 6) (r := 5) (by decide) (by decide)
  have hne : ¬ (a₁ ≡ a₂ [MOD 6] ∧ b₁ ≡ b₂ [MOD 6]) := by
    rintro ⟨ha_eq, hb_eq⟩
    have hsum : a₁ + b₁ ≡ a₂ + b₂ [MOD 6] := ha_eq.add hb_eq
    have h15 : 1 ≡ 5 [MOD 6] := hmod₁.symm.trans (hsum.trans hmod₅)
    revert h15; decide
  by_cases hb_eq : b₁ ≡ b₂ [MOD 6]
  · right
    have ha_ne : ¬ (a₁ ≡ a₂ [MOD 6]) := fun ha_eq => hne ⟨ha_eq, hb_eq⟩
    have hN₀_symm : ∀ n ≥ N₀, n ∈ B + A ↔ n.Prime := by rw [add_comm B A]; exact hN₀
    intro b hb b' hb'
    exact all_modEq_six_of_exists_ne hN₀_symm ha₁ ha₂ hka₁ hka₂ ha_ne hb hb'
  · left
    intro a ha a' ha'
    exact all_modEq_six_of_exists_ne hN₀ hb₁ hb₂ hkb₁ hkb₂ hb_eq ha ha'

/-- **Exact Modular Sumset Identity in `ZMod q`**: For every modulus `q ≥ 1` and every truncation
threshold `k > max N₀ q`, a residue class `x : ZMod q` is coprime to `q` if and only if it is
represented as `a + b` modulo `q` with `a ∈ A, b ∈ B` and `a ≥ k, b ≥ k`. -/
theorem coprime_val_iff_exists_ge_add_zmod {A B : Set ℕ} {N₀ q k : ℕ} [NeZero q]
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime) (hA : A.Infinite) (hB : B.Infinite)
    (hk : max N₀ q < k) (x : ZMod q) :
    x.val.Coprime q ↔ ∃ a ∈ A, ∃ b ∈ B, k ≤ a ∧ k ≤ b ∧ ((a + b : ℕ) : ZMod q) = x := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
  constructor
  · intro hcop
    obtain ⟨a, ha, b, hb, hka, hkb, _, hmod⟩ :=
      exists_ge_and_add_modEq hN₀ hA hB k N₀ hq0 hcop
    refine ⟨a, ha, b, hb, hka, hkb, ?_⟩
    have hcast : ((a + b : ℕ) : ZMod q) = (x.val : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff (a + b) x.val q).mpr hmod
    rw [hcast, ZMod.natCast_zmod_val]
  · rintro ⟨a, ha, b, hb, hka, _, rfl⟩
    have hab_cop : (a + b).Coprime q :=
      coprime_add_of_gt_left hN₀ ha hb hq_pos (lt_of_lt_of_le hk hka)
    rw [ZMod.val_natCast, Nat.Coprime, ← Nat.gcd_rec]
    exact hab_cop.symm

/-- **Strengthened Strict Prime Residue Bound**: If `p` is *any* prime such that `p ∈ A + B`
(even if `p < N₀`), and `U, V ⊆ ZMod p` consist of residues of `A_{> max N₀ p}` and negated
residues of `B_{> max N₀ p}`, then `U.card + V.card + 1 ≤ p`. -/
theorem card_add_card_add_one_le_of_mem_add {A B : Set ℕ} {N₀ p : ℕ} [NeZero p]
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime) (hp_mem : p ∈ A + B) (hp_prime : p.Prime)
    {U V : Finset (ZMod p)}
    (hU : ∀ u ∈ U, ∃ a ∈ A, max N₀ p < a ∧ (a : ZMod p) = u)
    (hV : ∀ v ∈ V, ∃ b ∈ B, max N₀ p < b ∧ - (b : ZMod p) = v) :
    U.card + V.card + 1 ≤ p := by
  have hp1 : 1 < p := hp_prime.one_lt
  have hUV : Disjoint U V := (card_add_card_le_of_gt_left hN₀ hp1 hU
    (fun v hv => by obtain ⟨b, hb, _, hbv⟩ := hV v hv; exact ⟨b, hb, hbv⟩)).1
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := hp_mem
  have hab₀' : a₀ + b₀ = p := hab₀
  have ha₀_not_U : (a₀ : ZMod p) ∉ U := by
    intro hmem
    obtain ⟨a, ha, ha_gt, heq⟩ := hU (a₀ : ZMod p) hmem
    have hmod : a ≡ a₀ [MOD p] := (ZMod.natCast_eq_natCast_iff a a₀ p).mp heq
    have ha_eq : a = a₀ := eq_of_modEq_of_add_eq_prime hN₀ hb₀ ha hab₀' hp1 (by omega) hmod
    omega
  have ha₀_not_V : (a₀ : ZMod p) ∉ V := by
    intro hmem
    obtain ⟨b, hb, hb_gt, heq⟩ := hV (a₀ : ZMod p) hmem
    have hb₀_eq : (a₀ : ZMod p) = - (b₀ : ZMod p) := by
      have h0 : ((a₀ + b₀ : ℕ) : ZMod p) = 0 := by rw [hab₀', ZMod.natCast_self]
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hneg_eq : (b : ZMod p) = (b₀ : ZMod p) := neg_injective (heq.trans hb₀_eq)
    have hmod : b ≡ b₀ [MOD p] := (ZMod.natCast_eq_natCast_iff b b₀ p).mp hneg_eq
    have hN₀' : ∀ n ≥ N₀, n ∈ B + A ↔ n.Prime := by rw [add_comm B A]; exact hN₀
    have hb_eq : b = b₀ := eq_of_modEq_of_add_eq_prime hN₀' ha₀ hb (by omega) hp1 (by omega) hmod
    omega
  have hnot_union : (a₀ : ZMod p) ∉ U ∪ V := Finset.notMem_union.mpr ⟨ha₀_not_U, ha₀_not_V⟩
  calc U.card + V.card + 1 = (U ∪ V).card + 1 := by rw [Finset.card_union_of_disjoint hUV]
    _ = (insert (a₀ : ZMod p) (U ∪ V)).card := (Finset.card_insert_of_notMem hnot_union).symm
    _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
    _ = p := ZMod.card p

/-- **Exclusion of `2` from `A + B`**: For any infinite sets `A, B ⊆ ℕ` with
`A + B =ᶠ[Filter.cofinite] {n | n.Prime}`, `2 ∉ A + B`. -/
theorem two_notMem_add {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime) (hA : A.Infinite) (hB : B.Infinite) :
    2 ∉ A + B := by
  intro h2
  obtain ⟨a₁, ha₁, b₁, hb₁, hka₁, hkb₁, _, _⟩ :=
    exists_ge_and_add_modEq hN₀ hA hB (max N₀ 2 + 1) 0 (q := 2) (r := 1) (by decide) (by decide)
  have hle := card_add_card_add_one_le_of_mem_add hN₀ h2 Nat.prime_two
    (U := {(a₁ : ZMod 2)}) (V := {- (b₁ : ZMod 2)})
    (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact ⟨a₁, ha₁, by omega, rfl⟩)
    (fun v hv => by rw [Finset.mem_singleton.mp hv]; exact ⟨b₁, hb₁, by omega, rfl⟩)
  simp only [Finset.card_singleton] at hle
  omega

/-- **Exclusion of `3` from `A + B`**: For any infinite sets `A, B ⊆ ℕ` with
`A + B =ᶠ[Filter.cofinite] {n | n.Prime}`, `3 ∉ A + B`. -/
theorem three_notMem_add {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime) (hA : A.Infinite) (hB : B.Infinite) :
    3 ∉ A + B := by
  intro h3
  obtain ⟨a₁, ha₁, b₁, hb₁, hka₁, hkb₁, _, hmod₁⟩ :=
    exists_ge_and_add_modEq hN₀ hA hB (max N₀ 3 + 1) 0 (q := 3) (r := 1) (by decide) (by decide)
  obtain ⟨a₂, ha₂, b₂, hb₂, hka₂, hkb₂, _, hmod₂⟩ :=
    exists_ge_and_add_modEq hN₀ hA hB (max N₀ 3 + 1) 0 (q := 3) (r := 2) (by decide) (by decide)
  have hle := card_add_card_add_one_le_of_mem_add hN₀ h3 Nat.prime_three
    (U := {(a₁ : ZMod 3), (a₂ : ZMod 3)}) (V := {- (b₁ : ZMod 3), - (b₂ : ZMod 3)})
    (fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | hu2
      · exact ⟨a₁, ha₁, by omega, rfl⟩
      · rw [Finset.mem_singleton.mp hu2]; exact ⟨a₂, ha₂, by omega, rfl⟩)
    (fun v hv => by
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact ⟨b₁, hb₁, by omega, rfl⟩
      · rw [Finset.mem_singleton.mp hv2]; exact ⟨b₂, hb₂, by omega, rfl⟩)
  have hne : ¬ ((a₁ : ZMod 3) = (a₂ : ZMod 3) ∧ (- (b₁ : ZMod 3) = - (b₂ : ZMod 3))) := by
    rintro ⟨ha_eq, hb_neg_eq⟩
    have ha_mod : a₁ ≡ a₂ [MOD 3] := (ZMod.natCast_eq_natCast_iff a₁ a₂ 3).mp ha_eq
    have hb_mod : b₁ ≡ b₂ [MOD 3] :=
      (ZMod.natCast_eq_natCast_iff b₁ b₂ 3).mp (neg_injective hb_neg_eq)
    have h12 : 1 ≡ 2 [MOD 3] := hmod₁.symm.trans ((ha_mod.add hb_mod).trans hmod₂)
    revert h12; decide
  by_cases ha_eq : (a₁ : ZMod 3) = (a₂ : ZMod 3)
  · have hb_ne : - (b₁ : ZMod 3) ≠ - (b₂ : ZMod 3) := fun hb_eq => hne ⟨ha_eq, hb_eq⟩
    have hV : ({- (b₁ : ZMod 3), - (b₂ : ZMod 3)} : Finset (ZMod 3)).card = 2 :=
      Finset.card_pair hb_ne
    have hU : 1 ≤ ({(a₁ : ZMod 3), (a₂ : ZMod 3)} : Finset (ZMod 3)).card :=
      Finset.Nonempty.card_pos ⟨(a₁ : ZMod 3), Finset.mem_insert_self _ _⟩
    omega
  · have hU : ({(a₁ : ZMod 3), (a₂ : ZMod 3)} : Finset (ZMod 3)).card = 2 :=
      Finset.card_pair ha_eq
    have hV : 1 ≤ ({- (b₁ : ZMod 3), - (b₂ : ZMod 3)} : Finset (ZMod 3)).card :=
      Finset.Nonempty.card_pos ⟨- (b₁ : ZMod 3), Finset.mem_insert_self _ _⟩
    omega

/-- **Universal Multi-Residue Theorem (`|A_{≥ k} mod p| ≥ 2`)**: For every prime `p ∈ A + B`
(in particular every prime `p ≥ N₀`) and every threshold `k : ℕ`, there exist `a₁, a₂ ∈ A`
with `k ≤ a₁`, `k ≤ a₂`, and `¬ (a₁ ≡ a₂ [MOD p])`. -/
theorem exists_ge_not_modEq_of_mem_add {A B : Set ℕ} {N₀ p : ℕ} [Fact p.Prime]
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime) (hA : A.Infinite) (hB : B.Infinite)
    (hp_mem : p ∈ A + B) (k : ℕ) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, k ≤ a₁ ∧ k ≤ a₂ ∧ ¬ (a₁ ≡ a₂ [MOD p]) := by
  have hp_prime : p.Prime := Fact.out
  by_contra h_all
  push Not at h_all
  let k' : ℕ := max k (max N₀ p + 1)
  obtain ⟨a₀, ha₀, hk'a₀⟩ := hA.exists_gt k'
  have ha₀_k : k ≤ a₀ := by omega
  let U : Finset (ZMod p) := {(a₀ : ZMod p)}
  let V : Finset (ZMod p) :=
    (Finset.univ.erase (0 : ZMod p)).image (fun x : ZMod p => (a₀ : ZMod p) - x)
  have hU_sub : ∀ u ∈ U, ∃ a ∈ A, max N₀ p < a ∧ (a : ZMod p) = u := by
    intro u hu
    rw [Finset.mem_singleton.mp hu]
    exact ⟨a₀, ha₀, by omega, rfl⟩
  have hV_sub : ∀ v ∈ V, ∃ b ∈ B, max N₀ p < b ∧ - (b : ZMod p) = v := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hval0 : x.val ≠ 0 := fun h => hx0 ((ZMod.val_eq_zero x).mp h)
    have hcop : x.val.Coprime p :=
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp_prime).mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hval0) (ZMod.val_lt x))))
    obtain ⟨a, ha, b, hb, hka, hkb, hab_eq⟩ :=
      (coprime_val_iff_exists_ge_add_zmod hN₀ hA hB (k := k') (by omega) x).mp hcop
    have ha_mod : a ≡ a₀ [MOD p] := h_all a ha a₀ ha₀ (by omega) ha₀_k
    have ha_zmod : (a : ZMod p) = (a₀ : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff a a₀ p).mpr ha_mod
    refine ⟨b, hb, by omega, ?_⟩
    push_cast at hab_eq
    rw [ha_zmod] at hab_eq
    rw [← hab_eq]
    ring
  have hle := card_add_card_add_one_le_of_mem_add hN₀ hp_mem hp_prime hU_sub hV_sub
  have hU_card : U.card = 1 := Finset.card_singleton _
  have hinj : Function.Injective (fun x : ZMod p => (a₀ : ZMod p) - x) :=
    fun x y hxy => sub_right_injective hxy
  have hV_card : V.card = p - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, ZMod.card p]
  have hp1 : 1 ≤ p := hp_prime.pos
  omega

/-- **If `A` is monochromatic modulo a prime `p`, then `p ∉ A + B`**: Immediate corollary of
`exists_ge_not_modEq_of_mem_add`. -/
theorem notMem_add_of_all_modEq {A B : Set ℕ} {N₀ p : ℕ} [Fact p.Prime]
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime) (hA : A.Infinite) (hB : B.Infinite)
    (hall : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≡ a₂ [MOD p]) :
    p ∉ A + B := by
  intro hp_mem
  obtain ⟨a₁, ha₁, a₂, ha₂, _, _, hne⟩ :=
    exists_ge_not_modEq_of_mem_add hN₀ hA hB hp_mem 0
  exact hne (hall a₁ ha₁ a₂ ha₂)

/-- **Persistence of Non-Homogeneity (`|A mod p| ≥ 2 → |A_{≥ k} mod p| ≥ 2`)**: For *any* prime `p`
(even `p < N₀` with `p ∉ A + B`), if `A` contains two elements `a₁ ≢ a₂ [MOD p]`, then for every
threshold `k : ℕ`, `A_{≥ k}` also contains two elements `a₁' ≢ a₂' [MOD p]`. -/
theorem exists_ge_not_modEq_of_not_modEq {A B : Set ℕ} {N₀ p : ℕ} [Fact p.Prime]
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime) (hA : A.Infinite) (hB : B.Infinite)
    {a₁ a₂ : ℕ} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hne : ¬ (a₁ ≡ a₂ [MOD p])) (k : ℕ) :
    ∃ a₁' ∈ A, ∃ a₂' ∈ A, k ≤ a₁' ∧ k ≤ a₂' ∧ ¬ (a₁' ≡ a₂' [MOD p]) := by
  have hp_prime : p.Prime := Fact.out
  have hp1 : 1 < p := hp_prime.one_lt
  have hN₀_symm : ∀ n ≥ N₀, n ∈ B + A ↔ n.Prime := by rw [add_comm B A]; exact hN₀
  by_contra h_all
  push Not at h_all
  let k' : ℕ := max k (max N₀ p + 1)
  obtain ⟨a₀, ha₀, hk'a₀⟩ := hA.exists_gt k'
  have ha₀_k : k ≤ a₀ := by omega
  have hall_eq_a₀ : ∀ a ∈ A, (a : ZMod p) = (a₀ : ZMod p) := by
    intro a ha
    by_contra ha_ne
    let x : ZMod p := (a₀ : ZMod p) - (a : ZMod p)
    have hx0 : x ≠ 0 := sub_ne_zero.mpr (Ne.symm ha_ne)
    have hval0 : x.val ≠ 0 := fun h => hx0 ((ZMod.val_eq_zero x).mp h)
    have hcop : x.val.Coprime p :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp_prime).mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hval0) (ZMod.val_lt x)))
    obtain ⟨a', ha', b', hb', hka', hkb', hab_eq⟩ :=
      (coprime_val_iff_exists_ge_add_zmod hN₀ hA hB (k := k') (by omega) x).mp hcop
    have ha'_mod : a' ≡ a₀ [MOD p] := h_all a' ha' a₀ ha₀ (by omega) ha₀_k
    have ha'_zmod : (a' : ZMod p) = (a₀ : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff a' a₀ p).mpr ha'_mod
    have hsum0 : ((b' + a : ℕ) : ZMod p) = 0 := by
      push_cast at hab_eq ⊢
      rw [ha'_zmod] at hab_eq
      linear_combination hab_eq
    have hdvd : p ∣ (b' + a) := (ZMod.natCast_eq_zero_iff (b' + a) p).mp hsum0
    exact not_dvd_add_of_gt_left hN₀_symm hb' ha hp1 (by omega) hdvd
  have ha₁₂_zmod : (a₁ : ZMod p) = (a₂ : ZMod p) :=
    (hall_eq_a₀ a₁ ha₁).trans (hall_eq_a₀ a₂ ha₂).symm
  exact hne ((ZMod.natCast_eq_natCast_iff a₁ a₂ p).mp ha₁₂_zmod)

/-- **Eventual Monochromaticity Implies 100% Global Monochromaticity**: For any prime `p`, if
there is *some* threshold `k : ℕ` above which `A_{≥ k}` lies in a single residue class modulo `p`,
then *all* of `A` (with zero exceptions) lies in a single residue class modulo `p`. -/
theorem all_modEq_of_ge_modEq {A B : Set ℕ} {N₀ p k : ℕ} [Fact p.Prime]
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime) (hA : A.Infinite) (hB : B.Infinite)
    (hge : ∀ a₁ ∈ A, ∀ a₂ ∈ A, k ≤ a₁ → k ≤ a₂ → a₁ ≡ a₂ [MOD p]) :
    ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≡ a₂ [MOD p] := by
  intro a₁ ha₁ a₂ ha₂
  by_contra hne
  obtain ⟨a₁', ha₁', a₂', ha₂', hka₁', hka₂', hne'⟩ :=
    exists_ge_not_modEq_of_not_modEq hN₀ hA hB ha₁ ha₂ hne k
  exact hne' (hge a₁' ha₁' a₂' ha₂' hka₁' hka₂')

/-- **Finiteness of Monochromatic Primes**: There is a bound `D > 0` (namely `a₂ - a₁` for any
`a₁ < a₂` in `A`) such that for every prime `p > D` and every threshold `k : ℕ`, `A_{≥ k}`
occupies at least two distinct residue classes modulo `p`. -/
theorem exists_bound_not_modEq_of_gt {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime) (hA : A.Infinite) (hB : B.Infinite) :
    ∃ D : ℕ, ∀ p : ℕ, [Fact p.Prime] → D < p → ∀ k : ℕ,
      ∃ a₁ ∈ A, ∃ a₂ ∈ A, k ≤ a₁ ∧ k ≤ a₂ ∧ ¬ (a₁ ≡ a₂ [MOD p]) := by
  obtain ⟨a₁, ha₁⟩ := hA.nonempty
  obtain ⟨a₂, ha₂, hlt⟩ := hA.exists_gt a₁
  refine ⟨a₂ - a₁, fun p hp hDp k => ?_⟩
  have hne : ¬ (a₁ ≡ a₂ [MOD p]) := by
    intro hmod
    have hdvd : p ∣ (a₂ - a₁) := Nat.dvd_of_mod_eq_zero
      (by
        have h1 : a₁ + (a₂ - a₁) ≡ a₁ + 0 [MOD p] := by
          rw [Nat.add_sub_of_le (Nat.le_of_lt hlt), add_zero]
          exact hmod.symm
        exact Nat.ModEq.add_left_cancel' a₁ h1)
    have hle : p ≤ a₂ - a₁ := Nat.le_of_dvd (by omega) hdvd
    omega
  exact exists_ge_not_modEq_of_not_modEq hN₀ hA hB ha₁ ha₂ hne k

/-- **Unified `p ≥ 5` Lower Bound for All Primes in `A + B`**: Using theUniversal Multi-Residue
Theorem (`|U_p| ≥ 2` and `|V_p| ≥ 2`) together with the Strict Prime Residue Bound
(`|U_p| + |V_p| + 1 ≤ p`), every prime `p ∈ A + B` satisfies `5 ≤ p`. -/
theorem five_le_of_prime_mem_add {A B : Set ℕ} {N₀ p : ℕ} [Fact p.Prime]
    (hN₀ : ∀ n ≥ N₀, n ∈ A + B ↔ n.Prime) (hA : A.Infinite) (hB : B.Infinite)
    (hp_mem : p ∈ A + B) :
    5 ≤ p := by
  have hp_prime : p.Prime := Fact.out
  have hN₀_symm : ∀ n ≥ N₀, n ∈ B + A ↔ n.Prime := by rw [add_comm B A]; exact hN₀
  have hp_mem_symm : p ∈ B + A := by rw [add_comm B A]; exact hp_mem
  let k : ℕ := max N₀ p + 1
  obtain ⟨a₁, ha₁, a₂, ha₂, hka₁, hka₂, ha_ne⟩ :=
    exists_ge_not_modEq_of_mem_add hN₀ hA hB hp_mem k
  obtain ⟨b₁, hb₁, b₂, hb₂, hkb₁, hkb₂, hb_ne⟩ :=
    exists_ge_not_modEq_of_mem_add hN₀_symm hB hA hp_mem_symm k
  let U : Finset (ZMod p) := {(a₁ : ZMod p), (a₂ : ZMod p)}
  let V : Finset (ZMod p) := {- (b₁ : ZMod p), - (b₂ : ZMod p)}
  have hU_card : U.card = 2 := Finset.card_pair
    (fun h => ha_ne ((ZMod.natCast_eq_natCast_iff a₁ a₂ p).mp h))
  have hV_card : V.card = 2 := Finset.card_pair
    (fun h => hb_ne ((ZMod.natCast_eq_natCast_iff b₁ b₂ p).mp (neg_injective h)))
  have hle := card_add_card_add_one_le_of_mem_add hN₀ hp_mem hp_prime
    (U := U) (V := V)
    (fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | hu2
      · exact ⟨a₁, ha₁, by omega, rfl⟩
      · rw [Finset.mem_singleton.mp hu2]; exact ⟨a₂, ha₂, by omega, rfl⟩)
    (fun v hv => by
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact ⟨b₁, hb₁, by omega, rfl⟩
      · rw [Finset.mem_singleton.mp hv2]; exact ⟨b₂, hb₂, by omega, rfl⟩)
  omega

end Erdos431
