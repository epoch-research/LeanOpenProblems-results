import Mathlib

/-! # Simultaneous sign balance for tag reflections

The only randomness in the proof is uniform counting on a finite Boolean cube. Singleton
indices in an expanded even moment cancel by a permutation of the cube. Tuples without a
singleton factor through a set of at most half as many indices as positions.
-/

set_option autoImplicit false

namespace SignBalance
open Finset
open scoped BigOperators

private theorem prod_neg_at_one {α R : Type*} [CommRing R] (T : Finset α) {a : α}
    (ha : a ∈ T) (f g : α → R) (h : f a = -g a)
    (h' : ∀ j ∈ T, j ≠ a → f j = g j) : ∏ j ∈ T, f j = - ∏ j ∈ T, g j := by
  classical
  have he : ∏ j ∈ T.erase a, f j = ∏ j ∈ T.erase a, g j :=
    prod_congr rfl fun j hj => h' j (mem_erase.mp hj).2 (mem_erase.mp hj).1
  rw [← mul_prod_erase T f ha, ← mul_prod_erase T g ha, h, he, neg_mul]

private theorem card_image_le_half {α : Type*} [DecidableEq α] {k : ℕ}
    (p : Fin (2*k) → α) (h : ¬ ∃ i, ∀ j, p j = p i → j = i) :
    (univ.image p).card ≤ k := by
  classical
  have hf (x) (hx : x ∈ univ.image p) : 2 ≤ (univ.filter fun j => p j = x).card := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    by_contra! hc
    refine h ⟨i, fun j hj => card_le_one.mp (by omega :
      (univ.filter fun u => p u = p i).card ≤ 1) j ?_ i ?_⟩ <;> simp [hj]
  have htot := sum_le_sum hf
  rw [← card_eq_sum_card_image p univ] at htot
  simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at htot
  omega

/-- Finite-counting moment bound. A private sign flip per summand suffices; no probability
space, measure, or independence API is needed. In particular `k = 4` costs `4^8 * n^4`.
The summands may vanish and need not have the same distribution. -/
theorem evenMoment_le_of_flips {α Ω : Type*} [Fintype α] [Fintype Ω] [Nonempty Ω]
    (X : α → Ω → ℝ) (hX : ∀ a ω, |X a ω| ≤ 1)
    (hf : ∀ a, ∃ e : Equiv.Perm Ω, ∀ ω,
      X a (e ω) = -X a ω ∧ ∀ b, b ≠ a → X b (e ω) = X b ω)
    (k : ℕ) (hk : 0 < k) :
    (𝔼 ω, (∑ a, X a ω) ^ (2*k)) ≤ (k : ℝ)^(2*k) * (Fintype.card α : ℝ)^k := by
  classical
  let A := univ.image (fun v : (Fin (2*k) → Fin k) × (Fin k → α) => v.2 ∘ v.1)
  have hc : A.card ≤ k^(2*k) * (Fintype.card α)^k := by
    simpa [Fintype.card_fun] using (card_image_le (s := univ)
      (f := fun v : (Fin (2*k) → Fin k) × (Fin k → α) => v.2 ∘ v.1))
  have hm (p : Fin (2*k) → α) (hp : ¬ ∃ i, ∀ j, p j = p i → j = i) : p ∈ A := by
    let r := univ.image p
    obtain ⟨e⟩ : Nonempty (r ↪ Fin k) := Function.Embedding.nonempty_of_card_le
      (by simpa only [Fintype.card_coe, Fintype.card_fin] using card_image_le_half p hp)
    let t (i) : r := ⟨p i, mem_image_of_mem p (mem_univ i)⟩
    let dflt := p ⟨0, by omega⟩
    refine mem_image.mpr ⟨⟨fun i => e (t i), Function.extend e Subtype.val (fun _ => dflt)⟩,
      mem_univ _, funext fun i => ?_⟩
    change Function.extend e Subtype.val (fun _ => dflt) (e (t i)) = (t i).val
    exact e.injective.extend_apply Subtype.val (fun _ => dflt) (t i)
  have he (p : Fin (2*k) → α) :
      (𝔼 ω, ∏ i, X (p i) ω) ≤ if p ∈ A then 1 else 0 := by
    split_ifs with hp
    · apply expect_le univ_nonempty
      intro ω _
      apply (le_abs_self _).trans
      rw [abs_prod]
      exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hX (p i) ω)
    · obtain ⟨i, hi⟩ := of_not_not (fun hn => hp (hm p hn))
      obtain ⟨e, he⟩ := hf (p i)
      let F (ω) := ∏ j, X (p j) ω
      have hF (ω) : F (e ω) = -F ω := by
        apply prod_neg_at_one univ (mem_univ i) _ _ (he ω).1
        exact fun j _ hj => (he ω).2 _ (fun h => hj (hi j h))
      have h0 := Fintype.expect_equiv e (fun ω => -F ω) F (fun ω => (hF ω).symm)
      rw [expect_neg_distrib] at h0
      change (𝔼 ω, F ω) ≤ 0
      linarith
  calc
    _ = ∑ p : Fin (2*k) → α, 𝔼 ω, ∏ i, X (p i) ω := by
      simp_rw [Fintype.sum_pow]; exact expect_sum_comm _ _ _
    _ ≤ ∑ p, if p ∈ A then (1 : ℝ) else 0 := sum_le_sum fun p _ => he p
    _ = A.card := by simp
    _ ≤ _ := by exact_mod_cast hc

/-- The finite uniform sample space for sign tables on `K`. -/
abbrev Cube (d : ℕ) (K : Type*) := Fin d × K → Bool

private def bitSign (b : Bool) : ℤ := if b then 1 else -1

/-- Integer sign table associated to a bit table. -/
def signTable {d : ℕ} {K : Type*} (ω : Cube d K) (s : Fin d) (u : K) : ℤ :=
  bitSign (ω (s, u))

/-- All entries are signs. -/
def IsSignTable {d : ℕ} {K : Type*} (σ : Fin d → K → ℤ) : Prop :=
  ∀ s u, σ s u = 1 ∨ σ s u = -1

theorem isSignTable_signTable {d : ℕ} {K : Type*} (ω : Cube d K) : IsSignTable (signTable ω) := by
  intro s u
  cases h : ω (s,u) <;> simp [signTable, bitSign, h]

/-- Signed observable at the two ends of an edge. -/
def corr {d : ℕ} {K : Type*} (σ : Fin d → K → ℤ) (S : Finset (Fin d)) (u v : K) : ℤ :=
  ∏ s ∈ S, σ s u * σ s v

theorem abs_corr {d : ℕ} {K : Type*} {σ : Fin d → K → ℤ} (hσ : IsSignTable σ)
    (S : Finset (Fin d)) (u v : K) : |corr σ S u v| = 1 := by
  have ha (s) (w) : |σ s w| = 1 := by rcases hσ s w with h | h <;> simp [h]
  simp [corr, abs_prod, abs_mul, ha]

private def flip {A : Type*} [DecidableEq A] (a : A) : Equiv.Perm (A → Bool) :=
  Function.Involutive.toPerm (fun ω u => if u = a then !(ω u) else ω u) (by
    intro ω; funext u; by_cases h : u = a <;> simp [h])

private theorem signTable_flip {d : ℕ} {K : Type*} [DecidableEq K] (ω : Cube d K)
    (s t : Fin d) (u v : K) : signTable (flip (s,u) ω) t v =
    if (t,v) = (s,u) then -signTable ω t v else signTable ω t v := by
  change bitSign (if (t,v) = (s,u) then !(ω (t,v)) else ω (t,v)) = _
  by_cases h : (t,v) = (s,u)
  · rw [if_pos h, if_pos h]; unfold signTable; cases ω (t,v) <;> decide
  · rw [if_neg h, if_neg h]; rfl

/-- Moment estimate on a finite list of edges with a private left endpoint: `u` is injective
on `T` and `u(T)` misses `v(T)`. Right endpoints are not required to be distinct. All factors
use the same random table, and only one factor of the nonempty `S` is flipped. -/
theorem matchingMoment_le {d : ℕ} {α K : Type*} [Fintype K] [DecidableEq K] (S : Finset (Fin d))
    (hS : S.Nonempty) (T : Finset α) (u v : α → K) (hu : Set.InjOn u (T : Set α))
    (hd : ∀ i ∈ T, ∀ j ∈ T, u i ≠ v j) (k : ℕ) (hk : 0 < k) :
    (𝔼 ω : Cube d K, (∑ i ∈ T, (corr (signTable ω) S (u i) (v i) : ℝ))^(2*k)) ≤
      (k : ℝ)^(2*k) * (T.card : ℝ)^k := by
  classical
  obtain ⟨s, hs⟩ := hS
  let X (i : T) (ω : Cube d K) : ℝ := corr (signTable ω) S (u i) (v i)
  have hX (i ω) : |X i ω| ≤ 1 := by
    dsimp only [X]; rw [← Int.cast_abs, abs_corr (isSignTable_signTable ω)]; simp
  have hf (i : T) : ∃ e : Equiv.Perm (Cube d K), ∀ ω,
      X i (e ω) = -X i ω ∧ ∀ j, j ≠ i → X j (e ω) = X j ω := by
    refine ⟨flip (s, u i), fun ω => ⟨?_, ?_⟩⟩
    · have hii := (hd i i.property i i.property).symm
      change ((corr _ _ _ _ : ℤ) : ℝ) = -((corr _ _ _ _ : ℤ) : ℝ)
      rw [← Int.cast_neg]; congr 1
      apply prod_neg_at_one _ hs
      · simp [signTable_flip, hii]
      · intro t _ ht
        simp [signTable_flip, ht]
    · intro j hj
      have hji : u j ≠ u i := fun h => hj (Subtype.ext (hu j.property i.property h))
      have hij := (hd i i.property j j.property).symm
      dsimp only [X, corr]
      congr 1
      exact prod_congr rfl fun t _ => by simp [signTable_flip, hji, hij]
  have hsum (ω) : (∑ i : T, X i ω) = ∑ j ∈ T, (corr (signTable ω) S (u j) (v j) : ℝ) :=
    sum_coe_sort T (fun j => (corr (signTable ω) S (u j) (v j) : ℝ))
  simpa only [hsum, Fintype.card_coe] using evenMoment_le_of_flips X hX hf k hk

/-- Each of the two strict orientations of an involution is a private-endpoint matching. -/
private def side {m : ℕ} (T : Finset (ZMod m)) (J : ZMod m) (b : Bool) : Finset (ZMod m) :=
  if b then T.filter fun i => i.val < (J-i).val else T.filter fun i => (J-i).val < i.val

private theorem side_disjoint {m : ℕ} (T : Finset (ZMod m)) (J : ZMod m) (b : Bool) :
    ∀ i ∈ side T J b, ∀ j ∈ side T J b, i ≠ J-j := by
  rintro i hi j hj rfl
  cases b <;> simp_all [side] <;> omega

/-- There are at most two genuine diagonal tags even for a composite or even modulus. -/
theorem card_diagonal_le_two {m : ℕ} [NeZero m] (T : Finset (ZMod m)) (J : ZMod m) :
    (T.filter fun i => i = J-i).card ≤ 2 := by
  classical
  let f (i : ZMod m) := decide (i.val+i.val < m)
  have hinj : Set.InjOn f (↑(T.filter fun i => i = J-i) : Set (ZMod m)) := by
    intro i hi j hj he
    have hi' := eq_sub_iff_add_eq.mp (mem_filter.mp hi).2
    have hj' := eq_sub_iff_add_eq.mp (mem_filter.mp hj).2
    have hh : (i+i).val = (j+j).val := congrArg ZMod.val (hi'.trans hj'.symm)
    have hiff : (i.val+i.val < m) ↔ (j.val+j.val < m) := decide_eq_decide.mp he
    apply ZMod.val_injective m
    by_cases h : i.val+i.val < m
    · rw [ZMod.val_add_of_lt h, ZMod.val_add_of_lt (hiff.mp h)] at hh
      omega
    · have h₁ := ZMod.val_add_val_of_le (not_lt.mp h)
      have h₂ := ZMod.val_add_val_of_le (not_lt.mp (mt hiff.mpr h))
      omega
  simpa using card_le_card_of_injOn (t := (univ : Finset Bool)) f (fun i _ => mem_univ _) hinj

/-- Choose one outcome for all tests by averaging the sum of their even powers. This is the
finite-moment union bound, including equality in the budget. -/
theorem exists_simultaneous_of_moments {τ Ω : Type*} [Fintype τ] [Fintype Ω] [Nonempty Ω]
    (X : τ → Ω → ℝ) (k : ℕ) (hk : 0 < k) {C r : ℝ} (hr : 0 ≤ r)
    (hX : ∀ t, (𝔼 ω, (X t ω)^(2*k)) ≤ C) (hb : (Fintype.card τ : ℝ) * C ≤ r^(2*k)) :
    ∃ ω, ∀ t, |X t ω| ≤ r := by
  classical
  have hsum : (𝔼 ω, ∑ t, (X t ω)^(2*k)) ≤ r^(2*k) := by
    rw [expect_sum_comm]
    exact (sum_le_sum fun t _ => hX t).trans (by simpa using hb)
  obtain ⟨ω, _, hω⟩ := exists_le_of_expect_le univ_nonempty hsum
  refine ⟨ω, fun t => le_of_pow_le_pow_left₀ (n := 2*k) (by omega) hr ?_⟩
  rw [(even_two_mul k).pow_abs]
  exact (single_le_sum (fun t _ => (even_two_mul k).pow_nonneg (X t ω)) (mem_univ t)).trans hω

private theorem sum_sides {m : ℕ} [NeZero m] (T : Finset (ZMod m)) (J : ZMod m)
    (f : ZMod m → ℝ) : ∑ i ∈ T, f i = (∑ i ∈ side T J true, f i) +
      (∑ i ∈ side T J false, f i) + ∑ i ∈ T with i = J-i, f i := by
  simp only [side, Bool.false_eq_true, ↓reduceIte, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy i.val (J-i).val with h | h | h
  · simp [h, h.asymm, ne_of_apply_ne ZMod.val h.ne]
  · simp only [h, lt_irrefl, if_false, if_pos (ZMod.val_injective m h), zero_add]
  · simp [h, h.asymm, ne_of_apply_ne ZMod.val h.ne']

private theorem abs_sum_of_sides {m : ℕ} [NeZero m] (T : Finset (ZMod m)) (J : ZMod m)
    (f : ZMod m → ℝ) (hf : ∀ i, |f i| ≤ 1) {r : ℝ}
    (hb : ∀ b, |∑ i ∈ side T J b, f i| ≤ r) : |∑ i ∈ T, f i| ≤ 2*r + 2 := by
  let D := T.filter fun i => i = J-i
  have hdiag : |∑ i ∈ D, f i| ≤ 2 := calc
    _ ≤ ∑ i ∈ D, |f i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ D, (1 : ℝ) := sum_le_sum fun i _ => hf i
    _ = D.card := by simp
    _ ≤ _ := by exact_mod_cast card_diagonal_le_two T J
  rw [sum_sides T J f]
  change |((_ + _) + ∑ i ∈ D, f i)| ≤ _
  have hab := abs_add_le (∑ i ∈ side T J true, f i) (∑ i ∈ side T J false, f i)
  exact (abs_add_le _ _).trans (by linarith [hb true, hb false])

/-- Simultaneous balance for an arbitrary *prescribed* finite family of sets of tags. The
budget is the number of tests (including two orientations) times a single eighth moment. -/
theorem exists_balanced_family (d m : ℕ) [NeZero m] {ι : Type*} [Fintype ι]
    (T : ι → Finset (ZMod m)) {r : ℝ} (hr : 0 ≤ r)
    (hbudget : ((2:ℝ)^d * m * Fintype.card ι * 2) * (4^8 * (m:ℝ)^4) ≤ r^8) :
    ∃ σ : Fin d → ZMod m → ℤ, IsSignTable σ ∧ ∀ (J : ZMod m) (S : Finset (Fin d)),
      S.Nonempty → ∀ q, |((∑ i ∈ T q, corr σ S i (J-i) : ℤ) : ℝ)| ≤ 2*r+2 := by
  classical
  let Test := Finset (Fin d) × ZMod m × ι × Bool
  let X : Test → Cube d (ZMod m) → ℝ := fun (S,J,q,b) ω =>
    if S.Nonempty then ∑ i ∈ side (T q) J b, (corr (signTable ω) S i (J-i) : ℝ) else 0
  have hcount : (Fintype.card Test : ℝ) = (2:ℝ)^d * m * Fintype.card ι * 2 := by
    simp [Test, Fintype.card_finset, ZMod.card, mul_assoc]
  have hX (t : Test) : (𝔼 ω, (X t ω)^8) ≤ 4^8 * (m:ℝ)^4 := by
    obtain ⟨S,J,q,b⟩ := t
    by_cases hS : S.Nonempty
    · let U := side (T q) J b
      have hc : U.card ≤ m := (U.card_le_univ).trans_eq (ZMod.card m)
      have hm := matchingMoment_le S hS U id (J - ·) Function.injective_id.injOn
        (side_disjoint (T q) J b) 4 (by decide)
      simp only [X, if_pos hS]
      refine hm.trans ?_
      change (4:ℝ)^8 * (U.card:ℝ)^4 ≤ _
      gcongr
    · simp only [X, if_neg hS, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        expect_const_zero]; positivity
  have hb : (Fintype.card Test : ℝ) * (4^8 * (m:ℝ)^4) ≤ r^8 := hcount ▸ hbudget
  obtain ⟨ω, hω⟩ := exists_simultaneous_of_moments X 4 (by decide) hr hX hb
  refine ⟨signTable ω, isSignTable_signTable ω, fun J S hS q => ?_⟩
  rw [Int.cast_sum]
  apply abs_sum_of_sides (T q) J
  · intro i; rw [← Int.cast_abs, abs_corr (isSignTable_signTable ω)]; simp
  · intro b; simpa only [X, if_pos hS] using hω (S,J,q,b)

/-- The residues with natural representatives in `[a,b)`, truncated to `[0,m)`. There is
no multiplicity from wrap-around. This definition needs no positivity typeclass on `m`. -/
def tagInterval (m a b : ℕ) : Finset (ZMod m) :=
  (Ico (min a m) (min b m)).image (fun i : ℕ => (i : ZMod m))

@[simp] theorem mem_tagInterval {m a b : ℕ} [NeZero m] {i : ZMod m} :
    i ∈ tagInterval m a b ↔ a ≤ i.val ∧ i.val < b := by
  constructor
  · rintro h
    obtain ⟨n, hn, rfl⟩ := mem_image.mp h
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hn
    rw [ZMod.val_natCast_of_lt (h₂.trans_le (min_le_right _ _))]
    omega
  · intro h
    exact mem_image.mpr ⟨i.val, mem_Ico.mpr (by have := i.val_lt; omega), ZMod.natCast_zmod_val i⟩

@[simp] theorem tagInterval_full (m : ℕ) [NeZero m] : tagInterval m 0 m = univ := by
  ext i; simp [i.val_lt]

private theorem natCast_injOn_interval (m a b : ℕ) :
    Set.InjOn (fun n : ℕ => (n : ZMod m)) (↑(Ico (min a m) (min b m)) : Set ℕ) := by
  intro i hi j hj hij
  have hi' := (mem_Ico.mp hi).2.trans_le (min_le_right b m)
  have hj' := (mem_Ico.mp hj).2.trans_le (min_le_right b m)
  simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val hij

@[simp] theorem card_tagInterval (m a b : ℕ) : (tagInterval m a b).card = min b m - min a m := by
  rw [tagInterval, card_image_of_injOn (natCast_injOn_interval ..), Nat.card_Ico]

/-- Convert the sum over residues to the literal half-open natural interval. -/
theorem sum_tagInterval_Ico {A : Type*} [AddCommMonoid A] (m a b : ℕ) (f : ZMod m → A) :
    ∑ i ∈ tagInterval m a b, f i = ∑ i ∈ Ico (min a m) (min b m), f (i : ZMod m) :=
  sum_image (natCast_injOn_interval m a b)

private theorem sum_tagInterval_range {A : Type*} [AddCommMonoid A] (m a b : ℕ) (f : ZMod m → A) :
    ∑ i ∈ tagInterval m a b, f i = ∑ i ∈ range m, if a ≤ i ∧ i < b then f (i : ZMod m) else 0 := by
  rw [sum_tagInterval_Ico, ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext i; simp only [mem_Ico, mem_filter, mem_range]; omega

/-- Simultaneous additive discrepancy on half-open intervals. In particular `a=0` gives
all prefixes, and `a=0, b=m` gives the full modulus. -/
def Balanced {d m : ℕ} (ε : ℝ) (σ : Fin d → ZMod m → ℤ) : Prop :=
  ∀ (J : ZMod m) (S : Finset (Fin d)), S.Nonempty → ∀ a b : ℕ,
    |((∑ i ∈ tagInterval m a b, corr σ S i (J-i) : ℤ) : ℝ)| ≤ ε*m

/-- For every fixed number of factors and positive tolerance, *every* sufficiently large
modulus admits a sign table balanced on all targets, nonempty subsets, and intervals. -/
theorem exists_balanced (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∃ σ : Fin d → ZMod m → ℤ, IsSignTable σ ∧ Balanced ε σ := by
  let t := ε/4
  have ht : 0 < t := by dsimp [t]; positivity
  let C := (2:ℝ)^d * 8 * 4^8
  obtain ⟨N, hN⟩ := exists_nat_ge (max (1/t) (C/t^8))
  refine ⟨max N 1, fun m hm => ?_⟩
  have hm' : 1 ≤ m := (le_max_right N 1).trans hm
  let : NeZero m := ⟨by omega⟩
  have hN' : (N : ℝ) ≤ m := by exact_mod_cast (le_max_left N 1).trans hm
  have htm : 1 ≤ (m:ℝ)*t := (div_le_iff₀ ht).mp <| (le_max_left ..).trans (hN.trans hN')
  have hC : C ≤ (m:ℝ)*t^8 := (div_le_iff₀ (pow_pos ht _)).mp <|
    (le_max_right ..).trans (hN.trans hN')
  let ι := Fin (m+1) × Fin (m+1)
  let T (q : ι) := tagInterval m q.1.val q.2.val
  have hsz : (Fintype.card ι : ℝ) ≤ (2*m : ℝ) * (2*m : ℝ) := by
    have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm'
    simp only [ι, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    gcongr <;> linarith
  have hb : ((2:ℝ)^d * m * Fintype.card ι * 2) * (4^8 * (m:ℝ)^4) ≤ ((m:ℝ)*t)^8 := calc
    _ ≤ ((2:ℝ)^d * m * ((2*m)*(2*m)) * 2) * (4^8 * (m:ℝ)^4) := by gcongr
    _ = C * (m:ℝ)^7 := by dsimp [C]; ring
    _ ≤ ((m:ℝ)*t^8) * m^7 := by gcongr
    _ = _ := by ring
  obtain ⟨σ, hσ, hs⟩ := exists_balanced_family d m T (by positivity) hb
  refine ⟨σ, hσ, fun J S hS a b => ?_⟩
  let q : ι := (⟨min a m, by omega⟩, ⟨min b m, by omega⟩)
  have hT : T q = tagInterval m a b := by simp [q, T, tagInterval]
  have H := hs J S hS q
  rw [hT] at H
  dsimp [t] at htm H
  linarith

/-- In particular one may prescribe powers of two as moduli. -/
theorem eventually_balanced_pow_two (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ σ : Fin d → ZMod (2^k) → ℤ,
      IsSignTable σ ∧ Balanced ε σ :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
    (Filter.eventually_atTop.mpr (exists_balanced d hε))

/-- The product weight at a pair of tags. The coefficients can be any real numbers in
`[-1,1]`, not just `0, ±1`. -/
def curveWeight {d : ℕ} {K : Type*} (σ : Fin d → K → ℤ) (δ : Fin d → ℝ) (u v : K) : ℝ :=
  ∏ s, (1 + δ s * ((σ s u * σ s v : ℤ) : ℝ))

/-- Exact multilinear expansion, separating the coefficient from the signed edge sum. -/
theorem sum_curveWeight {α K : Type*} {d : ℕ} (σ : Fin d → K → ℤ) (δ : Fin d → ℝ)
    (T : Finset α) (u v : α → K) : (∑ i ∈ T, curveWeight σ δ (u i) (v i)) =
      ∑ S : Finset (Fin d), (∏ s ∈ S, δ s) * ∑ i ∈ T, (corr σ S (u i) (v i) : ℝ) := by
  classical
  calc
    _ = ∑ i ∈ T, ∑ S : Finset (Fin d), (∏ s ∈ S, δ s) * (corr σ S (u i) (v i) : ℝ) := by
      apply sum_congr rfl
      intro i _
      rw [curveWeight, prod_one_add, powerset_univ]
      apply sum_congr rfl
      intro S _
      rw [prod_mul_distrib, corr, Int.cast_prod]
    _ = _ := by rw [sum_comm]; simp only [mul_sum]

/-- A family of signed edge sums with absolute errors at most `η` gives an additive
`(2^d - 1)*η` error in the total curve weight. -/
theorem weight_error_le {α K : Type*} {d : ℕ} (σ : Fin d → K → ℤ) (δ : Fin d → ℝ)
    (hδ : ∀ s, |δ s| ≤ 1) (T : Finset α) (u v : α → K) {η : ℝ}
    (h : ∀ S : Finset (Fin d), S.Nonempty → |((∑ i ∈ T, corr σ S (u i) (v i) : ℤ) : ℝ)| ≤ η) :
    |(∑ i ∈ T, curveWeight σ δ (u i) (v i)) - T.card| ≤ ((2:ℝ)^d-1)*η := by
  classical
  let B (S : Finset (Fin d)) := (∏ s ∈ S, δ s) * ∑ i ∈ T, (corr σ S (u i) (v i) : ℝ)
  let U := (univ : Finset (Finset (Fin d))).erase ∅
  have h₀ : B ∅ = T.card := by simp [B, corr]
  have hc : (U.card : ℝ) = (2:ℝ)^d - 1 := by
    simp only [U, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin,
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  have hB (S) (hS : S ∈ U) : |B S| ≤ η := by
    have hprod : |∏ s ∈ S, δ s| ≤ 1 := by
      rw [abs_prod]; exact prod_le_one (fun _ _ => abs_nonneg _) (fun s _ => hδ s)
    dsimp only [B]; rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hprod).trans <| by
      simpa only [Int.cast_sum] using h S (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hS))
  rw [sum_curveWeight]
  change |(∑ S, B S) - T.card| ≤ _
  rw [← h₀, ← sum_erase_eq_sub (mem_univ ∅)]
  calc
    _ ≤ ∑ S ∈ U, |B S| := abs_sum_le_sum_abs B U
    _ ≤ ∑ _S ∈ U, η := sum_le_sum hB
    _ = _ := by rw [sum_const, nsmul_eq_mul, hc]

theorem Balanced.weight_error {d m : ℕ} {σ : Fin d → ZMod m → ℤ} {ε : ℝ}
    (h : Balanced ε σ) (δ : Fin d → ℝ) (hδ : ∀ s, |δ s| ≤ 1) (J : ZMod m) (a b : ℕ) :
    |(∑ i ∈ tagInterval m a b, curveWeight σ δ i (J-i)) - (tagInterval m a b).card| ≤
      ((2:ℝ)^d-1)*(ε*m) :=
  weight_error_le σ δ hδ (tagInterval m a b) id (J - ·) (fun S hS => h J S hS a b)

/-- The same table simultaneously achieves target tolerance `ε*m` for both the original
correlations and *all* product weights with coefficients of absolute value at most one. -/
theorem exists_balanced_weights (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∃ σ : Fin d → ZMod m → ℤ, IsSignTable σ ∧ Balanced ε σ ∧
      ∀ δ : Fin d → ℝ, (∀ s, |δ s| ≤ 1) → ∀ (J : ZMod m) (a b : ℕ),
        |(∑ i ∈ tagInterval m a b, curveWeight σ δ i (J-i)) - (tagInterval m a b).card| ≤ ε*m := by
  let K := (2:ℝ)^d
  have hK : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hK' : 0 < K := lt_of_lt_of_le zero_lt_one hK
  obtain ⟨M,hM⟩ := exists_balanced d (div_pos hε hK')
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨σ,hσ,h⟩ := hM m hm
  refine ⟨σ, hσ, fun J S hS a b => (h J S hS a b).trans ?_, fun δ hδ J a b => ?_⟩
  · exact mul_le_mul_of_nonneg_right (div_le_self hε.le hK) (Nat.cast_nonneg m)
  · refine (h.weight_error δ hδ J a b).trans ?_
    calc
      (K-1)*(ε/K*m) ≤ K*(ε/K*m) := by gcongr; linarith
      _ = ε*m := by rw [← mul_assoc, mul_div_cancel₀ _ hK'.ne']

/-- Canonical reduction from a wide tag class of width `q*m` to the original class. -/
def reduceTag (q m : ℕ) : ZMod (q*m) →+* ZMod m := ZMod.castHom (dvd_mul_left m q) (ZMod m)

/-- A wide interval projects to `q` (possibly empty) natural intervals with multiplicity. -/
theorem sum_tagInterval_reduce {A : Type*} [AddCommMonoid A] (q m a b : ℕ) (f : ZMod m → A) :
    ∑ i ∈ tagInterval (q*m) a b, f (reduceTag q m i) =
      ∑ t ∈ range q, ∑ j ∈ tagInterval m (a-t*m) (b-t*m), f j := by
  simp_rw [sum_tagInterval_range, map_natCast]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]
    congr 1; apply sum_congr rfl
    intro i _
    have h : (a ≤ q*m+i ∧ q*m+i < b) ↔ a-q*m ≤ i ∧ i < b-q*m := by omega
    simp only [h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]

/-- Repeat the entire original table with period `m` in width `q*m`. Agreement under
reduction allows narrow and wide queries to be used together, not only separately. -/
def periodicLift {d m : ℕ} (q : ℕ) (σ : Fin d → ZMod m → ℤ) (s : Fin d) (i : ZMod (q*m)) : ℤ :=
  σ s (reduceTag q m i)

theorem IsSignTable.periodicLift {d m : ℕ} {σ : Fin d → ZMod m → ℤ} (h : IsSignTable σ) (q : ℕ) :
    IsSignTable (SignBalance.periodicLift q σ) := fun s i => h s (reduceTag q m i)

/-- Balance survives repetition with exactly the same relative tolerance. -/
theorem Balanced.periodicLift {d m : ℕ} {σ : Fin d → ZMod m → ℤ} {ε : ℝ}
    (h : Balanced ε σ) (q : ℕ) : Balanced ε (SignBalance.periodicLift q σ) := by
  intro J S hS a b
  let f (j : ZMod m) : ℝ := corr σ S j (reduceTag q m J - j)
  have he (i : ZMod (q*m)) : (corr (SignBalance.periodicLift q σ) S i (J-i) : ℝ) = f (reduceTag q m i) := by
    simp only [f, corr, SignBalance.periodicLift, map_sub]
  rw [Int.cast_sum]; simp_rw [he]; rw [sum_tagInterval_reduce]
  calc
    _ ≤ ∑ t ∈ range q, |∑ j ∈ tagInterval m (a-t*m) (b-t*m), f j| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _t ∈ range q, ε*m := sum_le_sum fun t _ => by
      simpa only [f, Int.cast_sum] using h (reduceTag q m J) S hS (a-t*m) (b-t*m)
    _ = _ := by simp; ring

/-- Choose the lookup width independently for each factor. `wide s = false` uses the narrow
array at the reduced index, and `true` uses the wide array at the original index. -/
def widthLookup {d m : ℕ} (q : ℕ) (σ : Fin d → ZMod m → ℤ) (τ : Fin d → ZMod (q*m) → ℤ)
    (wide : Fin d → Bool) (s : Fin d) (i : ZMod (q*m)) : ℤ :=
  if wide s then τ s i else σ s (reduceTag q m i)

@[simp] theorem widthLookup_periodicLift {d m : ℕ} (q : ℕ) (σ : Fin d → ZMod m → ℤ)
    (wide : Fin d → Bool) : widthLookup q σ (SignBalance.periodicLift q σ) wide = periodicLift q σ := by
  funext s i; simp [widthLookup, periodicLift]

/-- Mixed-width correlation bound, in particular for `q=2`: the two masks can also be
different at opposite ends of the same edge. No extra randomness is needed. -/
theorem Balanced.mixedWidths {d m : ℕ} {σ : Fin d → ZMod m → ℤ} {ε : ℝ}
    (h : Balanced ε σ) (q : ℕ) (L R : Fin d → Bool) (J : ZMod (q*m)) (S : Finset (Fin d))
    (hS : S.Nonempty) (a b : ℕ) :
    |((∑ i ∈ tagInterval (q*m) a b, ∏ s ∈ S, widthLookup q σ (SignBalance.periodicLift q σ) L s i *
      widthLookup q σ (SignBalance.periodicLift q σ) R s (J-i) : ℤ) : ℝ)| ≤ ε*(q*m : ℕ) := by
  simpa only [widthLookup_periodicLift, corr] using h.periodicLift q J S hS a b

end SignBalance
