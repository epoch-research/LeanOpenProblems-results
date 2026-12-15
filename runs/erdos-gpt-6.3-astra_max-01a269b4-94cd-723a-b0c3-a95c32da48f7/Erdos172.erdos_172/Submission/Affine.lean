import Submission.Box
import Submission.Sieve
import Submission.Distribute
import Submission.TestCRT

/-!
# Coupling progressions on a bit cube

The discarded factors are private to their rows, so their products can be
used as the moduli in `Avg.distribute`. The retained factors may be shared;
we sieve against the product of their union, counting each factor only once.
-/

namespace Erdos172.Cube
open Avg Finset

namespace Affine

/-- Shared primes contribute twice on the right, with the excess equal to
    the mass of the gcd. -/
private lemma mass_mul_le (m n : ℕ) : mass (m * n) ≤ mass m + mass n := by
  unfold mass
  rw [← Nat.sum_primeFactors_gcd_add_sum_primeFactors_mul]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ by positivity)

private lemma mass_prod_le {A : Type} (s : Finset A) (g : A → ℕ) {u : ℝ}
    (hg : ∀ a ∈ s, mass (g a) ≤ u) :
    mass (∏ a ∈ s, g a) ≤ (s.card : ℝ) * u := by
  classical
  rw [← nsmul_eq_mul]
  refine le_trans ?_ (sum_le_card_nsmul s (fun a ↦ mass (g a)) u hg)
  clear hg
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (mass_mul_le _ _).trans (add_le_add le_rfl ih)

/-- A product of clean factors is positive and coprime to the base modulus,
    even for the empty product. Its mass costs at most `ε` per factor. -/
private lemma volume_bounds {S : Finset ℕ} {L n : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hc : S.card ≤ n) (hS : ∀ x ∈ S, Clean L ε x) :
    0 < volume S ∧ Nat.Coprime (volume S) L ∧ mass (volume S) ≤ (n : ℝ) * ε := by
  have hmod : volume S ≡ 1 [MOD L] := Nat.ModEq.prod_one fun x hx ↦ (hS x hx).2.1
  refine ⟨prod_pos fun x hx ↦ Nat.zero_lt_one.trans (hS x hx).1,
    hmod.gcd_eq.trans (Nat.gcd_one_left _), ?_⟩
  exact (mass_prod_le S id (fun x hx ↦ (hS x hx).2.2)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hε)

/-- Each discarded product is coprime both to all other discarded products
    and to every retained factor, including those in its own row. -/
private lemma coprime_parts {A : Type} [Fintype A] {P R : A → Finset ℕ}
    (hR : ∀ a, R a ⊆ P a)
    (hcop : ∀ a, ∀ x ∈ P a, ∀ b, ∀ y ∈ P b, x ≠ y → Nat.Coprime x y)
    (hsep : ∀ a b, a ≠ b → ∀ x ∈ P a \ R a, x ∉ P b) :
    (∀ a b, a ≠ b → Nat.Coprime (volume (P a \ R a)) (volume (P b \ R b))) ∧
    Nat.Coprime (volume (univ.biUnion R)) (∏ a, volume (P a \ R a)) := by
  have aux (a b : A) (y : ℕ) (hy : y ∈ P b) (hsame : a = b → y ∈ R b) :
      Nat.Coprime (volume (P a \ R a)) y := by
    refine Nat.Coprime.prod_left fun x hx ↦ hcop a x (mem_sdiff.mp hx).1 b y hy ?_
    intro hxy
    subst y
    by_cases hab : a = b
    · subst b
      exact (mem_sdiff.mp hx).2 (hsame rfl)
    · exact hsep a b hab x hx hy
  constructor
  · intro a b hab
    exact Nat.Coprime.prod_right fun y hy ↦
      aux a b y (mem_sdiff.mp hy).1 (fun h ↦ (hab h).elim)
  · refine Nat.Coprime.prod_left fun y hy ↦ Nat.Coprime.prod_right fun a _ ↦ ?_
    obtain ⟨b, _, hb⟩ := mem_biUnion.mp hy
    exact (aux a b y (hR b hb) (fun _ ↦ hb)).symm

end Affine

open Classical in
theorem affine (B : Type) [Fintype B] (N L₀ : ℕ) (hL₀ : 0 < L₀)
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (L : ℕ) (_ : 0 < L) (_ : L₀ ∣ L) (ε : ℝ), 0 < ε ∧ ε ≤ η ∧
    ∀ P R : Word B → Finset ℕ,
      (∀ a, R a ⊆ P a) →
      (∀ a, (P a).card ≤ N) →
      (∀ a, ∀ x ∈ P a, Clean L ε x) →
      (∀ a, ∀ x ∈ P a, ∀ b, ∀ y ∈ P b, x ≠ y → Nat.Coprime x y) →
      (∀ a b, a ≠ b → ∀ x ∈ P a \ R a, x ∉ P b) →
      ∀ (z : Word B → ℕ) (f : Word B → ℕ → Prop), (∀ a, Nat.ModEq L (z a) 1) →
      δ * Fintype.card (Word B) ≤ ∑ a, prob (fun k ↦ f a (z a + L * volume (P a \ R a) * k)) →
      ∃ q : Word B → ℕ, Flat q ∧ (∀ a, Clean L η (q a)) ∧
        (∀ a b, a ≠ b → Nat.Coprime (q a) (q b)) ∧
        (∀ a b, ∀ x ∈ R b, Nat.Coprime (q a) x) ∧
        (δ/4) * Fintype.card (Word B) ≤ ((univ.filter fun a ↦ f a (q a)).card : ℝ) := by
  obtain ⟨e, hflat, he⟩ := coding B
  obtain ⟨ρ, hρ, H, hsieve⟩ := Avg.sieve (Word B) e he δ η hδ hη
  -- Include both the sieve cutoff and the largest code in the factorial.
  let K := max H (univ.sup e)
  let L := L₀ * K.factorial
  have hL : 0 < L := Nat.mul_pos hL₀ (Nat.factorial_pos K)
  have hsmall (p : ℕ) (hp : p.Prime) (hle : p ≤ K) : p ∣ L :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hle) L₀
  have hindex : ∀ p : ℕ, p.Prime → (∃ a, p ≤ e a) → p ∣ L := by
    rintro p hp ⟨a, ha⟩
    exact hsmall p hp ((ha.trans (le_sup (f := e) (mem_univ a))).trans (le_max_right _ _))
  -- Either product uses at most `N` factors per word. The extra `1` also
  -- gives a positive denominator when no factors are allowed.
  let ε := min η (ρ / (1 + (N : ℝ) * Fintype.card (Word B)))
  have hε : 0 < ε := by unfold ε; positivity
  have hcost : ((Fintype.card (Word B) * N : ℕ) : ℝ) * ε ≤ ρ := by
    have hdiv : ε * (1 + (N : ℝ) * Fintype.card (Word B)) ≤ ρ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    rw [Nat.cast_mul]
    linarith only [hε, hdiv]
  refine ⟨L, hL, dvd_mul_right _ _, ε, hε, min_le_left _ _, ?_⟩
  intro P R hR hcard hclean hcop hsep z f hz hprob
  let d (a : Word B) := volume (P a \ R a)
  let M := ∏ a, d a
  let V := volume (univ.biUnion R)
  obtain ⟨hdd, hVM⟩ := Affine.coprime_parts hR hcop hsep
  have hd (a : Word B) : 0 < d a ∧ (d a).Coprime L ∧ mass (d a) ≤ (N : ℝ) * ε :=
    Affine.volume_bounds hε.le ((card_le_card sdiff_subset).trans (hcard a))
      fun x hx ↦ hclean a x (mem_sdiff.mp hx).1
  have hM : 0 < M := prod_pos fun a _ ↦ (hd a).1
  have hmM : mass M ≤ ρ := by
    refine (Affine.mass_prod_le univ d fun a _ ↦ (hd a).2.2).trans ?_
    rw [card_univ, ← mul_assoc, ← Nat.cast_mul]
    exact hcost
  have hVcard : (univ.biUnion R).card ≤ Fintype.card (Word B) * N := by
    simpa only [card_univ] using card_biUnion_le_card_mul univ R N
      (fun a _ ↦ (card_le_card (hR a)).trans (hcard a))
  have hVclean : ∀ x ∈ univ.biUnion R, Clean L ε x := by
    intro x hx
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hx
    exact hclean a x (hR a ha)
  obtain ⟨hV, hVL, hmV⟩ := Affine.volume_bounds hε.le hVcard hVclean
  -- A single pair of parameters realizes all the prescribed marginal means.
  obtain ⟨r, h, hr, hmarg⟩ := Avg.distribute (Word B) e he L hL hindex d z
    (fun a ↦ (hd a).1) (fun a ↦ (hd a).2.1) hdd hz
  have hmean : δ * Fintype.card (Word B) ≤ ∑ a,
      μ (fun t ↦ prob (fun k ↦ f a (r + L * (M*k + (h+e a)*t)))) :=
    hprob.trans_eq (sum_congr rfl fun a _ ↦ (hmarg a (f a)).symm)
  -- Sieve the common pattern against `V`, then restrict coprimality to each
  -- retained factor. The affine change of the code preserves flatness.
  obtain ⟨b, s, hq, hpair, hcount⟩ := hsieve L M V r h hL hM hV
    (fun p hp hpH ↦ hsmall p hp (hpH.trans (le_max_left _ _)))
    hr (hVL.mul_right hVM) hmM (hmV.trans hcost) f hmean
  refine ⟨fun a ↦ b + s * e a, hflat.scale_add b s, fun a ↦ (hq a).1, hpair, ?_, ?_⟩
  · intro a c x hx
    have hxV : x ∈ univ.biUnion R := mem_biUnion.mpr ⟨c, mem_univ c, hx⟩
    exact (hq a).2.of_dvd_right (dvd_prod_of_mem id hxV)
  · simpa only [sum_boole] using hcount

end Erdos172.Cube
