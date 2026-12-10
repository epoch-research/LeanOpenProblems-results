import Mathlib

/-!
# Divisors in ℤ[i] of a positive rational integer

There are at most `4 * n.divisors.card ^ 2` Gaussian divisors of `n`.
A rational prime is either a Gaussian prime or a product of two Gaussian
primes (not necessarily distinct up to units). A divisor of `p^k` therefore
has at most `(k+1)^2` possibilities up to associates. The coprime-product
induction counts units only once, after treating all the prime powers.
For fixed norm `p^k`, the split exponents sum to `k` rather than varying
independently. This also gives the classical bound `r₂(n) ≤ 4 * τ(n)`.
-/

namespace Erdos773.FrameLag
open Finset

/-- A finite list of representatives sufficing to cover the predicate up to units. -/
private def AssocCover (P : GaussianInt → Prop) (c : ℕ) : Prop :=
  ∃ S : Finset GaussianInt, S.card ≤ c ∧ ∀ z, P z → ∃ s ∈ S, Associated s z

private abbrev DivCover (q : GaussianInt) (c : ℕ) : Prop := AssocCover (· ∣ q) c

private lemma divCover_mono {q : GaussianInt} {b c : ℕ} (h : DivCover q b) (hbc : b ≤ c) :
    DivCover q c := by
  obtain ⟨S, hS, hcov⟩ := h
  exact ⟨S, hS.trans hbc, hcov⟩

private lemma assocCover_mul {P Q R : GaussianInt → Prop} {b c : ℕ}
    (hx : AssocCover P b) (hy : AssocCover Q c)
    (hm : ∀ z, R z → ∃ u v, P u ∧ Q v ∧ z = u*v) : AssocCover R (b*c) := by
  classical
  obtain ⟨A, hA, hcA⟩ := hx
  obtain ⟨B, hB, hcB⟩ := hy
  refine ⟨(A ×ˢ B).image (fun p => p.1 * p.2), card_image_le.trans ?_, ?_⟩
  · rw [card_product]
    exact Nat.mul_le_mul hA hB
  · intro z hz
    obtain ⟨u, v, hu, hv, rfl⟩ := hm z hz
    obtain ⟨a, ha, haux⟩ := hcA u hu
    obtain ⟨b, hb, hbuy⟩ := hcB v hv
    exact ⟨a*b, mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩, haux.mul_mul hbuy⟩

private lemma divCover_mul {x y : GaussianInt} {b c : ℕ}
    (hx : DivCover x b) (hy : DivCover y c) : DivCover (x*y) (b*c) :=
  assocCover_mul hx hy (fun _ => exists_dvd_and_dvd_of_dvd_mul)

private lemma divCover_prime_pow {w : GaussianInt} (hw : Prime w) (k : ℕ) :
    DivCover (w^k) (k+1) := by
  classical
  refine ⟨(range (k+1)).image (w^·), card_image_le.trans_eq (card_range _), ?_⟩
  intro z hz
  obtain ⟨i, hi, ha⟩ := (dvd_prime_pow hw k).mp hz
  exact ⟨w^i, mem_image_of_mem _ (mem_range.mpr (by omega)), ha.symm⟩

private lemma gaussian_prime_of_norm {p : ℕ} (hp : p.Prime) {w : GaussianInt}
    (hw : w.norm = p) : Prime w := by
  have h : Prime w.norm := hw ▸ Nat.prime_iff_prime_int.mp hp
  apply Irreducible.prime
  refine ⟨fun hu => h.not_isUnit ((Zsqrtd.isUnit_iff_norm_isUnit _).mp hu), ?_⟩
  intro a b hab
  exact (h.irreducible.isUnit_or_isUnit ((congrArg Zsqrtd.norm hab).trans (Zsqrtd.norm_mul a b))).imp
    (Zsqrtd.isUnit_iff_norm_isUnit _).mpr (Zsqrtd.isUnit_iff_norm_isUnit _).mpr

private lemma prime_or_split {p : ℕ} (hp : p.Prime) : Prime (p : GaussianInt) ∨
    ∃ w : GaussianInt, w.norm = p ∧ (p : GaussianInt) = w * star w := by
  by_cases h : Irreducible (p : GaussianInt)
  · exact Or.inl h.prime
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hab⟩ := GaussianInt.sq_add_sq_of_nat_prime_of_not_irreducible p h
  let w : GaussianInt := ⟨a,b⟩
  have hw : w.norm = p := by
    have H : (a:ℤ)^2 + (b:ℤ)^2 = p := by exact_mod_cast hab
    simpa [w, Zsqrtd.norm, sq] using H
  refine Or.inr ⟨w,hw,?_⟩
  simpa only [hw, Int.cast_natCast] using Zsqrtd.norm_eq_mul_conj w

private lemma divCover_nat_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    DivCover ((p : GaussianInt)^k) ((k+1)^2) := by
  rcases prime_or_split hp with hpG | ⟨w,hw,heq⟩
  · exact divCover_mono (divCover_prime_pow hpG k) (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  rw [heq, mul_pow, sq (k + 1)]
  exact divCover_mul (divCover_prime_pow (gaussian_prime_of_norm hp hw) k)
    (divCover_prime_pow (gaussian_prime_of_norm hp ((Zsqrtd.norm_conj w).trans hw)) k)

private lemma divCover_nat : ∀ (n : ℕ), n ≠ 0 → DivCover n (n.divisors.card^2) := by
  apply Nat.recOnPosPrimePosCoprime
  · intro p k hp _ _
    simpa only [Nat.cast_pow, Nat.divisors_prime_pow hp, card_map, card_range]
      using divCover_nat_prime_pow hp k
  · exact fun h => (h rfl).elim
  · intro _
    simp only [Nat.cast_one, Nat.divisors_one, card_singleton, one_pow]
    exact ⟨{1}, (card_singleton _).le, fun z hz =>
      ⟨1, mem_singleton_self _, (associated_one_iff_isUnit.mpr (isUnit_iff_dvd_one.mpr hz)).symm⟩⟩
  · intro a b ha hb hc ia ib _
    rw [Nat.cast_mul, hc.card_divisors_mul, mul_pow]
    exact divCover_mul (ia (by omega)) (ib (by omega))

private def fourUnits : Finset GaussianInt := {⟨1,0⟩, ⟨-1,0⟩, ⟨0,1⟩, ⟨0,-1⟩}

private lemma mem_fourUnits {z : GaussianInt} (hz : IsUnit z) : z ∈ fourUnits := by
  obtain ⟨x,y⟩ := z
  have H : x*x + y*y = 1 := by
    simpa [Zsqrtd.norm] using (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) _).mpr hz
  have bounds {a b : ℤ} (h : a*a + b*b = 1) : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a+1), sq_nonneg (a-1)]
  obtain ⟨_,_⟩ := bounds H
  obtain ⟨_,_⟩ := bounds ((add_comm _ _).trans H)
  interval_cases x <;> interval_cases y <;> first | decide | norm_num at H

private lemma exists_cover_of_assoc {P : GaussianInt → Prop} {c : ℕ} (h : AssocCover P c) :
    ∃ D : Finset GaussianInt, D.card ≤ 4 * c ∧ ∀ z, P z → z ∈ D := by
  classical
  obtain ⟨A, hA, hcov⟩ := h
  refine ⟨(A ×ˢ fourUnits).image (fun p => p.1*p.2), card_image_le.trans ?_, ?_⟩
  · rw [card_product, mul_comm 4]
    exact Nat.mul_le_mul hA card_le_four
  · intro z hz
    obtain ⟨b,hb,u,hu⟩ := hcov z hz
    exact mem_image.mpr ⟨(b, ↑u), mem_product.mpr ⟨hb,mem_fourUnits u.isUnit⟩, hu⟩

/-- All signed Gaussian divisors, not just their associate classes, of a nonzero rational
integer `n` fit in a single set of size at most `4 τ(n)^2`. -/
theorem exists_gaussian_divisor_cover (n : ℕ) (hn : n ≠ 0) :
    ∃ D : Finset GaussianInt, D.card ≤ 4 * n.divisors.card^2 ∧ ∀ z, z ∣ (n : GaussianInt) → z ∈ D :=
  exists_cover_of_assoc (divCover_nat n hn)

/-- Finite-mask form of the Gaussian divisor estimate. -/
theorem card_gaussian_divisors_le (n : ℕ) (hn : n ≠ 0) (S : Finset GaussianInt)
    (hS : ∀ z ∈ S, z ∣ (n : GaussianInt)) : S.card ≤ 4 * n.divisors.card^2 := by
  obtain ⟨D, hD, hcov⟩ := exists_gaussian_divisor_cover n hn
  exact (card_le_card (t := D) (fun z hz => hcov z (hS z hz))).trans hD

private def nnorm : GaussianInt →* ℕ := Int.natAbsHom.toMonoidHom.comp Zsqrtd.normMonoidHom

private lemma dvd_nnorm (z : GaussianInt) : z ∣ (nnorm z : GaussianInt) := by
  change z ∣ (z.norm.natAbs : GaussianInt)
  rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
  exact dvd_mul_right _ _

private lemma nnorm_natCast (n : ℕ) : nnorm (n : GaussianInt) = n^2 := by
  change (n : GaussianInt).norm.natAbs = n^2
  simp [Zsqrtd.norm_natCast, sq, Int.natAbs_mul]

private abbrev NormCover (n c : ℕ) : Prop := AssocCover (fun z => nnorm z = n) c

private lemma norm_split_of_coprime {a b : ℕ} (ha : 0 < a) (hc : a.Coprime b) (z : GaussianInt)
    (hz : nnorm z = a*b) : ∃ x y, nnorm x = a ∧ nnorm y = b ∧ z = x*y := by
  have hd := dvd_nnorm z
  rw [hz, Nat.cast_mul] at hd
  obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rw [map_mul] at hz
  have hdx : nnorm x ∣ a^2 := (nnorm_natCast a) ▸ map_dvd nnorm hx
  have hdy : nnorm y ∣ b^2 := (nnorm_natCast b) ▸ map_dvd nnorm hy
  have cx := Nat.Coprime.of_dvd_left hdx (hc.pow_left 2)
  have cy := Nat.Coprime.of_dvd_right hdy (hc.pow_right 2)
  have hxa : nnorm x = a := Nat.dvd_antisymm (cx.dvd_of_dvd_mul_right (hz ▸ dvd_mul_right _ _))
    (cy.dvd_of_dvd_mul_right (hz.symm ▸ dvd_mul_right _ _))
  exact ⟨x,y,hxa,Nat.mul_left_cancel ha (hxa ▸ hz),rfl⟩

private lemma normCover_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : NormCover (p^k) (k+1) := by
  classical
  rcases prime_or_split hp with hpG | ⟨w,hw,heq⟩
  · obtain ⟨S,hS,hc⟩ := divCover_prime_pow hpG k
    exact ⟨S,hS,fun z hz => hc z (by simpa only [hz, Nat.cast_pow] using dvd_nnorm z)⟩
  let f (i : ℕ) := w^i * (star w)^(k-i)
  refine ⟨(range (k+1)).image f, card_image_le.trans_eq (card_range _), ?_⟩
  intro z hz
  have hd := dvd_nnorm z
  rw [hz, Nat.cast_pow, heq, mul_pow] at hd
  obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨i,hi,hxi⟩ := (dvd_prime_pow (gaussian_prime_of_norm hp hw) k).mp hx
  have hs := (Zsqrtd.norm_conj w).trans hw
  obtain ⟨j,_,hyj⟩ := (dvd_prime_pow (gaussian_prime_of_norm hp hs) k).mp hy
  have nw : nnorm w = p := by change w.norm.natAbs = p; simp [hw]
  have ns : nnorm (star w) = p := by change (star w).norm.natAbs = p; simp [hs]
  have hij : i+j = k := (Nat.pow_right_inj hp.one_lt).mp <| calc
    p^(i+j) = nnorm (w^i * (star w)^j) := by rw [map_mul, map_pow, map_pow, nw, ns, pow_add]
    _ = nnorm (x*y) := congrArg Int.natAbs ((Zsqrtd.norm_eq_of_associated (by decide) (hxi.mul_mul hyj)).symm)
    _ = p^k := hz
  refine ⟨f i, mem_image_of_mem _ (mem_range.mpr (by omega)), ?_⟩
  simpa only [f, show k-i = j by omega] using (hxi.mul_mul hyj).symm

private lemma normCover_nat : ∀ n : ℕ, n ≠ 0 → NormCover n n.divisors.card := by
  apply Nat.recOnPosPrimePosCoprime
  · intro p k hp _ _
    simpa only [Nat.divisors_prime_pow hp, card_map, card_range] using normCover_prime_pow hp k
  · exact fun h => (h rfl).elim
  · intro _
    simp only [Nat.divisors_one, card_singleton]
    exact ⟨{1}, (card_singleton _).le, fun z hz =>
      ⟨1, mem_singleton_self _, (associated_one_iff_isUnit.mpr (Zsqrtd.norm_eq_one_iff.mp hz)).symm⟩⟩
  · intro a b ha hb hc ia ib _
    rw [hc.card_divisors_mul]
    exact assocCover_mul (ia (by omega)) (ib (by omega)) (norm_split_of_coprime (by omega) hc)

/-- All signed, ordered representations of a fixed positive norm fit in a list of size
`4 * τ(n)`. There is no primitivity or parity condition. -/
theorem exists_gaussian_norm_cover (n : ℕ) (hn : n ≠ 0) :
    ∃ D : Finset GaussianInt, D.card ≤ 4 * n.divisors.card ∧ ∀ z : GaussianInt, z.norm.natAbs = n → z ∈ D :=
  exists_cover_of_assoc (normCover_nat n hn)

end Erdos773.FrameLag
