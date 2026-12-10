import Submission.Proof.LinePack125Core

/-! # Cleared Egyptian frequencies and separated position counts

`Side j` labels the two signed halves of a moment word. Clearing with the
product (not necessarily the lcm) suffices: at a *singleton* prime exactly
one product-with-one-term-deleted survives. No uniqueness of sums of
Egyptian fractions is required, even when a denominator has many factors.
-/
namespace Erdos970.Research.Packet126
open Finset

abbrev Side (j : ℕ) := Fin j ⊕ Fin j
abbrev Pick (r k : ℕ) := Fin r → Fin k
abbrev Word (r k j : ℕ) := Side j → Pick r k
abbrev Names (r k : ℕ) := Fin r × Fin k → ℕ

def sign {j : ℕ} : Side j → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

def denom {r k : ℕ} (s : Names r k) (t : Pick r k) : ℕ := ∏ i, s (i,t i)

def numerator {j : ℕ} (n : Side j → ℕ) : ℤ :=
  ∑ a, sign a * (∏ b ∈ univ.erase a, (n b : ℤ))

theorem numerator_bound {j U : ℕ} {n : Side j → ℕ} (hb : ∀ a, n a ≤ U) :
    (numerator n).natAbs ≤ 2*j * U^(2*j-1) := by
  have hc : Fintype.card (Side j) = 2*j := by simp [Side, two_mul]
  have oneTerm (a : Side j) : |sign a * (∏ b ∈ univ.erase a, (n b : ℤ))| ≤
      (U^(2*j-1) : ℕ) := by
    rw [abs_mul, show |sign a| = 1 by cases a <;> simp [sign], one_mul, abs_of_nonneg (by positivity)]
    exact_mod_cast (calc (∏ b ∈ univ.erase a, n b) ≤ ∏ _b ∈ univ.erase a, U :=
                           prod_le_prod' fun b _ => hb b
                        _ = _ := by simp [card_erase_of_mem, hc])
  have h : |numerator n| ≤ (2*j * U^(2*j-1) : ℕ) := calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : Side j, ((U^(2*j-1) : ℕ) : ℤ) := sum_le_sum fun a _ => oneTerm a
    _ = _ := by simp [hc]
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

/-- The same clearing calculation in `ℚ` or in any residue field where the
visited denominators are units. -/
theorem cast_numerator {K : Type*} [Field K] {j : ℕ} (n : Side j → ℕ)
    (hn : ∀ a, (n a : K) ≠ 0) :
    (numerator n : K) = (∏ a, (n a : K)) *
      ((∑ i, (n (.inl i) : K)⁻¹) - ∑ i, (n (.inr i) : K)⁻¹) := by
  have eq1 (a : Side j) : (∏ b ∈ univ.erase a, (n b : K)) =
      (∏ b, (n b : K)) * (n a : K)⁻¹ := by
    rw [← prod_erase_mul _ _ (mem_univ a), mul_assoc, mul_inv_cancel₀ (hn a), mul_one]
  unfold numerator
  push_cast
  simp_rw [eq1]
  rw [Fintype.sum_sum_type]
  simp only [sign, Sum.elim_inl, Sum.elim_inr, Int.cast_one, Int.cast_neg, one_mul,
    neg_one_mul, sum_neg_distrib, sub_eq_add_neg, mul_add, mul_neg, mul_sum]

theorem numerator_eq_zero_iff {j : ℕ} {n : Side j → ℕ} (hn : ∀ a, n a ≠ 0) :
    numerator n = 0 ↔ (∑ i, (n (.inl i) : ℚ)⁻¹) = ∑ i, (n (.inr i) : ℚ)⁻¹ := by
  have h (a) : (n a : ℚ) ≠ 0 := by exact_mod_cast hn a
  rw [← Int.cast_eq_zero (α := ℚ), cast_numerator n h, mul_eq_zero, sub_eq_zero]
  exact or_iff_right (prod_ne_zero_iff.mpr fun a _ => h a)

/-- Reduction of a modular resonance to a divisor receipt. -/
theorem dvd_numerator {q j : ℕ} [Fact q.Prime] {n : Side j → ℕ}
    (hu : ∀ a, (n a : ZMod q) ≠ 0)
    (he : (∑ i, (n (.inl i) : ZMod q)⁻¹) = ∑ i, (n (.inr i) : ZMod q)⁻¹) :
    (q : ℤ) ∣ numerator n := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  rw [cast_numerator n hu, he, sub_self, mul_zero]

/-- In particular, a singleton prime in the list of denominators is
incompatible with rational resonance. -/
theorem numerator_ne_zero_of_single {q j : ℕ} (hq : q.Prime) {n : Side j → ℕ}
    (a : Side j) (ha : q ∣ n a) (hb : ∀ b, b ≠ a → ¬ q ∣ n b) : numerator n ≠ 0 := by
  let : Fact q.Prime := ⟨hq⟩
  intro hz
  have e : (numerator n : ZMod q) = 0 := by rw [hz, Int.cast_zero]
  simp only [numerator, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_natCast] at e
  rw [Fintype.sum_eq_single a] at e
  · have hs : (sign a : ZMod q) ≠ 0 := by cases a <;> simp [sign]
    exact (mul_ne_zero hs (prod_ne_zero_iff.mpr fun b h =>
      fun z => hb b (mem_erase.mp h).1 ((ZMod.natCast_eq_zero_iff ..).mp z))) e
  · intro b hba
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hba, mem_univ _⟩) ((ZMod.natCast_eq_zero_iff ..).mpr ha),
      mul_zero]

/-- A zero word uses each of its positions at least twice *in the same
slot*, including when the slot populations overlap. Primality is needed
only on the visited entries. -/
theorem no_singleton {r k j : ℕ} {s : Names r k} (sep : Function.Injective s)
    {w : Word r k j} (hp : ∀ a i, (s (i,w a i)).Prime)
    (hz : numerator (fun a => denom s (w a)) = 0) (a : Side j) (i : Fin r) :
    ∃ b, b ≠ a ∧ w b i = w a i := by
  by_contra! hn
  apply numerator_ne_zero_of_single (hp a i) a (dvd_prod_of_mem _ (mem_univ i)) _ hz
  intro b hba hd
  obtain ⟨t, _, ht⟩ := (Nat.prime_iff.mp (hp a i)).exists_mem_finset_dvd hd
  have he := sep ((Nat.prime_dvd_prime_iff_eq (hp a i) (hp b t)).mp ht)
  cases Prod.mk.inj he with
  | intro hi he => subst t; exact hn b hba he.symm

/-- Each fiber has size at least two, hence the slot uses at most `j` positions. -/
theorem image_card_le_half {j : ℕ} {A : Type*} [DecidableEq A] (f : Side j → A)
    (h : ∀ a, ∃ b, b ≠ a ∧ f b = f a) : (univ.image f).card ≤ j := by
  have hc : 2 * (univ.image f).card ≤ Fintype.card (Side j) := calc
    _ = ∑ _ ∈ univ.image f, 2 := by simp [mul_comm]
    _ ≤ ∑ x ∈ univ.image f, (univ.filter fun a => f a = x).card := by
      apply sum_le_sum
      intro x hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hba, he⟩ := h a
      exact one_lt_card_iff.mpr ⟨b, a, by simp [he], by simp, hba⟩
    _ = _ := by rw [← card_eq_sum_card_fiberwise fun a _ => mem_image_of_mem f (mem_univ a), card_univ]
  simp [Side] at hc
  omega

/-- The constant in the zero-word count is `j^(2*j*r)`: code each axis by
an ordered dictionary of `j` positions and a signed word in that dictionary. -/
def thin {r k j : ℕ} (w : Word r k j) : Prop := ∀ i, (univ.image (fun a => w a i)).card ≤ j

theorem thin_of_zero {r k j : ℕ} {s : Names r k} (sep : Function.Injective s)
    {w : Word r k j} (hp : ∀ a i, (s (i,w a i)).Prime)
    (hz : numerator (fun a => denom s (w a)) = 0) : thin w :=
  fun i => image_card_le_half _ (fun a => no_singleton sep hp hz a i)

noncomputable def thinWords (r k j : ℕ) : Finset (Word r k j) := by
  classical exact univ.filter thin

theorem card_thinWords (r k j : ℕ) (hk : 0 < k) :
    (thinWords r k j).card ≤ (k^j * j^(2*j))^r := by
  classical
  let C := Fin r → (Fin j → Fin k) × (Side j → Fin j)
  let dec (c : C) : Word r k j := fun a i => (c i).1 ((c i).2 a)
  have sub : thinWords r k j ⊆ univ.image dec := by
    intro w hw
    have hw' : thin w := (mem_filter.mp hw).2
    have code (i : Fin r) : ∃ d : (Fin j → Fin k) × (Side j → Fin j), ∀ a, d.1 (d.2 a) = w a i := by
      let T := univ.image (fun a => w a i)
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥T) (β := Fin j) (by rw [Fintype.card_coe, Fintype.card_fin]; exact hw' i)
      let u (a : Side j) : T := ⟨w a i, mem_image_of_mem _ (mem_univ a)⟩
      exact ⟨⟨Function.extend e Subtype.val (fun _ => ⟨0,hk⟩), fun a => e (u a)⟩,
        fun a => e.injective.extend_apply (fun v : T => v.val) (fun _ => (⟨0,hk⟩ : Fin k)) (u a)⟩
    choose c hc using code
    exact mem_image.mpr ⟨c, mem_univ _, funext fun a => funext fun i => hc i a⟩
  calc _ ≤ (univ.image dec).card := card_le_card sub
       _ ≤ Fintype.card C := card_image_le.trans_eq (card_univ : (univ : Finset C).card = _)
       _ = _ := by simp [C, Side, two_mul]

end Erdos970.Research.Packet126
