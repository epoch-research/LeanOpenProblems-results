import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Zero-Wrap-Around Embedding of $\{1, \dots, N\}$ into $\mathbb{Z}/p\mathbb{Z}$

For any $k \ge 2$ and any prime $p > 2 N$, a subset $S \subseteq \{1, \dots, N\}$ whose image in
`ZMod p` contains a $k$-term progression $x, x + r, \dots, x + (k - 1)r$ with $r \ne 0$ already
contains a genuine non-trivial $k$-term arithmetic progression in $\mathbb{N}$.

Combined with Bertrand's postulate (`2 * k * N < p ≤ 4 * k * N`), this reduces bounding
`Set.IsAPOfLengthFree.maxCard k N` to bounding $k$-AP-free subsets of prime fields `ZMod p` with
zero wrap-around loss and initial density $\alpha_0 \ge |S| / (4 k N)$.
-/

namespace Erdos3

/-- Predicate asserting that `A ⊆ ZMod p` contains a non-trivial $k$-term arithmetic progression
(i.e. common difference `r ≠ 0`). -/
def HasNontrivialZModAP (k : ℕ) {p : ℕ} (A : Finset (ZMod p)) : Prop :=
  ∃ x r : ZMod p, r ≠ 0 ∧ ∀ j : ℕ, j < k → x + (j : ZMod p) * r ∈ A

/-- Predicate asserting that `A ⊆ ZMod p` contains no non-trivial $k$-term progression. -/
def ZModAPFree (k : ℕ) {p : ℕ} (A : Finset (ZMod p)) : Prop :=
  ¬ HasNontrivialZModAP k A

/-- `Nat.cast : ℕ → ZMod p` is injective on `Finset.Icc 1 N` whenever `N < p`, preserving
cardinality. -/
theorem card_image_natCast_of_subset_Icc {N p : ℕ} [NeZero p] (hp : N < p)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    (S.image (Nat.cast : ℕ → ZMod p)).card = S.card := by
  refine Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_
  have ha_lt : a < p := (Finset.mem_Icc.mp (hS ha)).2.trans_lt hp
  have hb_lt : b < p := (Finset.mem_Icc.mp (hS hb)).2.trans_lt hp
  have hval := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval

/-- Given `a₀, d : ℕ` with `0 < d`, the set `{a₀ + m * d | m < k}` is an arithmetic progression
of length `k` in `ℕ`. -/
theorem isAPOfLength_image_range (k a₀ d : ℕ) (hd : 0 < d) :
    (((Finset.range k).image fun m : ℕ ↦ a₀ + m * d : Finset ℕ) : Set ℕ).IsAPOfLength k := by
  refine ⟨a₀, d, ?_, ?_⟩
  · have hinj : Function.Injective fun m : ℕ ↦ a₀ + m * d := by
      intro m₁ m₂ h
      dsimp at h
      nlinarith
    rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective _ hinj, Finset.card_range]
  · ext y
    simp [smul_eq_mul]

/-- Second-difference rigidity: if `a : ℕ → ℕ` maps `{0, …, k - 1}` into `{1, …, N}` with
`2 * N < p` and `(a j : ZMod p) = x + j * r` for all `j < k`, then `(a j : ℤ) = a 0 + j * (a 1 - a 0)`
in `ℤ` for all `j < k`. -/
theorem int_ap_of_zmod_ap {k N p : ℕ} (hp : 2 * N < p)
    {a : ℕ → ℕ} (ha_Icc : ∀ j : ℕ, j < k → a j ∈ Finset.Icc 1 N)
    {x r : ZMod p} (ha_mod : ∀ j : ℕ, j < k → (a j : ZMod p) = x + (j : ZMod p) * r) :
    ∀ j : ℕ, j < k → (a j : ℤ) = (a 0 : ℤ) + (j : ℤ) * ((a 1 : ℤ) - (a 0 : ℤ)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rcases j with _ | _ | j'
    · ring
    · ring
    · change j' + 2 < k at hj
      have hj0 : j' < k := by omega
      have hj1 : j' + 1 < k := by omega
      let δ : ℤ := (a (j' + 2) : ℤ) - 2 * (a (j' + 1) : ℤ) + (a j' : ℤ)
      have hδ_mod : (δ : ZMod p) = 0 := by
        dsimp [δ]
        push_cast
        rw [ha_mod (j' + 2) hj, ha_mod (j' + 1) hj1, ha_mod j' hj0]
        push_cast
        ring
      have hdvd : (p : ℤ) ∣ δ := (ZMod.intCast_zmod_eq_zero_iff_dvd δ p).mp hδ_mod
      have h0_b := Finset.mem_Icc.mp (ha_Icc j' hj0)
      have h1_b := Finset.mem_Icc.mp (ha_Icc (j' + 1) hj1)
      have h2_b := Finset.mem_Icc.mp (ha_Icc (j' + 2) hj)
      have hδ_abs : δ.natAbs < p := by
        dsimp [δ]
        omega
      have hδ_zero : δ = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using hδ_abs)
      have ih0 := ih j' (by omega) hj0
      have ih1 := ih (j' + 1) (by omega) hj1
      dsimp [δ] at hδ_zero
      change (a (j' + 2) : ℤ) = (a 0 : ℤ) + ((j' + 2 : ℕ) : ℤ) * ((a 1 : ℤ) - (a 0 : ℤ))
      push_cast at ih1 ⊢
      linarith

/-- Any non-trivial $k$-AP in the `ZMod p` image of $S \subseteq \{1, \dots, N\}$ ($p > 2N$, $k \ge 2$)
lifts to a genuine length-$k$ arithmetic progression in $S \subseteq \mathbb{N}$. -/
theorem nat_ap_of_hasNontrivialZModAP {k N p : ℕ} (hk : 2 ≤ k) (hp : 2 * N < p)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hap : HasNontrivialZModAP k (S.image (Nat.cast : ℕ → ZMod p))) :
    ∃ T ⊆ (S : Set ℕ), T.IsAPOfLength k := by
  rcases hap with ⟨x, r, hr, hj_mem⟩
  have hex : ∀ j : ℕ, ∃ y : ℕ, j < k → y ∈ S ∧ (y : ZMod p) = x + (j : ZMod p) * r := by
    intro j
    by_cases hj : j < k
    · rcases Finset.mem_image.mp (hj_mem j hj) with ⟨y, hyS, hy_eq⟩
      exact ⟨y, fun _ ↦ ⟨hyS, hy_eq⟩⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose a ha using hex
  have ha_Icc : ∀ j : ℕ, j < k → a j ∈ Finset.Icc 1 N := fun j hj ↦ hS (ha j hj).1
  have ha_mod : ∀ j : ℕ, j < k → (a j : ZMod p) = x + (j : ZMod p) * r := fun j hj ↦ (ha j hj).2
  have hlin := int_ap_of_zmod_ap hp ha_Icc ha_mod
  let d : ℤ := (a 1 : ℤ) - (a 0 : ℤ)
  have hd_ne : d ≠ 0 := by
    intro hd0
    have ha10 : a 1 = a 0 := by dsimp [d] at hd0; omega
    have hmod10 : (a 1 : ZMod p) = (a 0 : ZMod p) := congrArg Nat.cast ha10
    rw [ha_mod 1 (by omega), ha_mod 0 (by omega)] at hmod10
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero,
      add_eq_left] at hmod10
    exact hr hmod10
  rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
  · let d' : ℕ := (-d).toNat
    have hd'_pos : 0 < d' := by dsimp [d']; omega
    have hd'_cast : (d' : ℤ) = -d := Int.toNat_of_nonneg (by omega)
    let T_fin : Finset ℕ := (Finset.range k).image fun m : ℕ ↦ a (k - 1) + m * d'
    refine ⟨(T_fin : Set ℕ), ?_, isAPOfLength_image_range k (a (k - 1)) d' hd'_pos⟩
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨m, hm_range, rfl⟩
    have hm : m < k := Finset.mem_range.mp hm_range
    have hidx : k - 1 - m < k := by omega
    have heq_int : (a (k - 1) + m * d' : ℕ) = a (k - 1 - m) := by
      have h1 := hlin (k - 1) (by omega)
      have h2 := hlin (k - 1 - m) hidx
      have hk1 : ((k - 1 - m : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (m : ℤ) := by omega
      zify
      rw [hd'_cast, h1, h2, hk1]
      ring
    rw [heq_int]
    exact Finset.mem_coe.mpr (ha (k - 1 - m) hidx).1
  · let d' : ℕ := d.toNat
    have hd'_pos : 0 < d' := by dsimp [d']; omega
    have hd'_cast : (d' : ℤ) = d := Int.toNat_of_nonneg (by omega)
    let T_fin : Finset ℕ := (Finset.range k).image fun m : ℕ ↦ a 0 + m * d'
    refine ⟨(T_fin : Set ℕ), ?_, isAPOfLength_image_range k (a 0) d' hd'_pos⟩
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨m, hm_range, rfl⟩
    have hm : m < k := Finset.mem_range.mp hm_range
    have heq_int : (a 0 + m * d' : ℕ) = a m := by
      have h1 := hlin m hm
      zify
      rw [hd'_cast, h1]
    rw [heq_int]
    exact Finset.mem_coe.mpr (ha m hm).1

/-- Bertrand prime reduction: for every `k ≥ 2` and `N ≥ 1`, there exists a prime `p` with
`2 * k * N < p ≤ 4 * k * N` such that if every `ZModAPFree k` subset `A ⊆ ZMod p` has cardinality
at most `B p`, then `Set.IsAPOfLengthFree.maxCard k N ≤ B p`. -/
theorem exists_prime_zmod_reduction {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ 2 * k * N < p ∧ p ≤ 4 * k * N ∧
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k →
        ∃ A : Finset (ZMod p), A.card = S.card ∧ ZModAPFree k A := by
  have h2kN_ne : 2 * k * N ≠ 0 := by positivity
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * k * N) h2kN_ne
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  refine ⟨p, hp_prime, hp_gt, by nlinarith, fun S hS hfree ↦ ?_⟩
  let A : Finset (ZMod p) := S.image (Nat.cast : ℕ → ZMod p)
  have hpN : N < p := by nlinarith
  have hp2N : 2 * N < p := by nlinarith
  refine ⟨A, card_image_natCast_of_subset_Icc hpN hS, fun hap ↦ ?_⟩
  obtain ⟨T, hTS, hTap⟩ := nat_ap_of_hasNontrivialZModAP hk hp2N hS hap
  have hk_le : (k : ℕ∞) ≤ 1 := hfree T hTS hTap
  have hk_le_nat : k ≤ 1 := by exact_mod_cast hk_le
  omega

/-- Direct transfer from a prime `ZMod p` upper bound on `ZModAPFree k` sets to
`Set.IsAPOfLengthFree.maxCard k N`. -/
theorem maxCard_le_of_zmod_bound {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ 2 * k * N < p ∧ p ≤ 4 * k * N ∧
      (∀ B : ℕ, (∀ A : Finset (ZMod p), ZModAPFree k A → A.card ≤ B) →
        Set.IsAPOfLengthFree.maxCard k N ≤ B) := by
  obtain ⟨p, hp_prime, hp_gt, hp_le, hlift⟩ := exists_prime_zmod_reduction hk hN
  refine ⟨p, hp_prime, hp_gt, hp_le, fun B hB ↦ ?_⟩
  unfold Set.IsAPOfLengthFree.maxCard
  refine csSup_le ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩ ?_
  · intro t ht htap
    rw [Finset.coe_empty, Set.subset_empty_iff] at ht
    subst ht
    exfalso
    exact Set.not_isAPOfLength_empty (by exact_mod_cast (by omega : 0 < k)) htap
  · rintro _ ⟨S, hS, hfree, rfl⟩
    obtain ⟨A, hcard, hAfree⟩ := hlift S hS hfree
    exact hcard ▸ hB A hAfree

end Erdos3
