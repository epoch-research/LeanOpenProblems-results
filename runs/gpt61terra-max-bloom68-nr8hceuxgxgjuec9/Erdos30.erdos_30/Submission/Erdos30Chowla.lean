import Submission.Erdos30Lower
import Mathlib.NumberTheory.PrimeCounting

/-!
# Chowla's endpoint extension of a cyclic Sidon set

Exact finite results and conditional asymptotic implications. No theorem here
asserts the conjectural estimate or the existence of large negative deviations.
The definitions are independent of `Submission.Spec`.
-/

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace Erdos30Chowla

open Filter

/-- Reduction modulo `v` is injective on the representatives `1, ..., v`. -/
lemma cast_inj_Icc {v a b : ℕ} (hv : 0 < v)
    (ha : a ∈ Finset.Icc 1 v) (hb : b ∈ Finset.Icc 1 v)
    (heq : (a : ZMod v) = b) : a = b := by
  letI : NeZero v := ⟨hv.ne'⟩
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  have hae : a-1 < v := by omega
  have hbe : b-1 < v := by omega
  have hsub : ((a-1 : ℕ) : ZMod v) = (b-1 : ℕ) := by
    rw [Nat.cast_sub ha'.1, Nat.cast_sub hb'.1]
    rw [heq]
  have hvv := congrArg (fun z : ZMod v => z.val) hsub
  rw [ZMod.val_natCast_of_lt hae, ZMod.val_natCast_of_lt hbe] at hvv
  omega

/-- A modular Sidon set of distinct representatives is an ordinary Sidon set. -/
lemma ordinary_sidon {v : ℕ} (hv : 0 < v) {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 v)
    (hs : IsSidon ((A.image (fun a : ℕ => (a : ZMod v))) : Set (ZMod v))) :
    IsSidon (A : Set ℕ) := by
  intro a ha b hb c hc d hd heq
  have ha' : (a : ZMod v) ∈ A.image (fun a : ℕ => (a : ZMod v)) := Finset.mem_image_of_mem _ ha
  have hb' : (b : ZMod v) ∈ A.image (fun a : ℕ => (a : ZMod v)) := Finset.mem_image_of_mem _ hb
  have hc' : (c : ZMod v) ∈ A.image (fun a : ℕ => (a : ZMod v)) := Finset.mem_image_of_mem _ hc
  have hd' : (d : ZMod v) ∈ A.image (fun a : ℕ => (a : ZMod v)) := Finset.mem_image_of_mem _ hd
  have heq' : (a : ZMod v) + c = (b : ZMod v) + d := by
    have h := congrArg (fun n : ℕ => (n : ZMod v)) heq
    simpa only [Nat.cast_add] using h
  rcases hs (a : ZMod v) ha' b hb' c hc' d hd' heq' with h | h
  · exact Or.inl ⟨cast_inj_Icc hv (hsub ha) (hsub hb) h.1,
      cast_inj_Icc hv (hsub hc) (hsub hd) h.2⟩
  · exact Or.inr ⟨cast_inj_Icc hv (hsub ha) (hsub hd) h.1,
      cast_inj_Icc hv (hsub hc) (hsub hb) h.2⟩

/-- If `1` is a modular mark, the *integer* mark `v+1` may be adjoined.
The extended set is not claimed to be Sidon modulo `v`. -/
theorem extend_endpoint {v : ℕ} (hv : 0 < v) {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 v) (h1 : 1 ∈ A)
    (hs : IsSidon ((A.image (fun a : ℕ => (a : ZMod v))) : Set (ZMod v))) :
    IsSidon ((insert (v+1) A : Finset ℕ) : Set ℕ) := by
  have hA := ordinary_sidon hv hsub hs
  have hset : ((insert (v+1) A : Finset ℕ) : Set ℕ) = (A : Set ℕ) ∪ {v+1} := by
    ext x
    simp [or_comm]
  rw [hset]
  apply (Set.IsSidon.insert hA).2
  right
  intro a ha b hb
  have haB := Finset.mem_Icc.mp (hsub ha)
  have hbB := Finset.mem_Icc.mp (hsub hb)
  constructor
  · omega
  · intro c hc heq
    have hcB := Finset.mem_Icc.mp (hsub hc)
    have h1' : (1 : ZMod v) ∈ A.image (fun a : ℕ => (a : ZMod v)) := by
      exact Finset.mem_image.mpr ⟨1, h1, by simp⟩
    have ha' : (a : ZMod v) ∈ A.image (fun a : ℕ => (a : ZMod v)) := Finset.mem_image_of_mem _ ha
    have hb' : (b : ZMod v) ∈ A.image (fun a : ℕ => (a : ZMod v)) := Finset.mem_image_of_mem _ hb
    have hc' : (c : ZMod v) ∈ A.image (fun a : ℕ => (a : ZMod v)) := Finset.mem_image_of_mem _ hc
    have heq' : (1 : ZMod v) + a = (b : ZMod v) + c := by
      have h := congrArg (fun n : ℕ => (n : ZMod v)) heq
      simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add] using h
    rcases hs 1 h1' b hb' a ha' c hc' heq' with h | h
    · have hb1 := cast_inj_Icc hv (hsub h1) (hsub hb) (by simpa only [Nat.cast_one] using h.1)
      have hac := cast_inj_Icc hv (hsub ha) (hsub hc) h.2
      omega
    · have hc1 := cast_inj_Icc hv (hsub h1) (hsub hc) (by simpa only [Nat.cast_one] using h.1)
      have hab := cast_inj_Icc hv (hsub ha) (hsub hb) h.2
      omega

/-- Chowla's inequality, for representatives already containing `1`. -/
theorem max_lower_bound {v : ℕ} (hv : 0 < v) {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 v) (h1 : 1 ∈ A)
    (hs : IsSidon ((A.image (fun a : ℕ => (a : ZMod v))) : Set (ZMod v))) :
    A.card + 1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (v+1)) := by
  have hnot : v+1 ∉ A := by
    intro ha
    have := Finset.mem_Icc.mp (hsub ha)
    omega
  have hextsub : insert (v+1) A ⊆ Finset.Icc 1 (v+1) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · have hh := Finset.mem_Icc.mp (hsub ha)
      exact Finset.mem_Icc.mpr ⟨hh.1, by omega⟩
  have hbound := Erdos30Partial.sidon_card_le_max hextsub (extend_endpoint hv hsub h1 hs)
  simpa only [Finset.card_insert_of_notMem hnot] using hbound

/-- Any rotation/cut of a cyclic Sidon set remains group-Sidon when reduced
modulo the original modulus. -/
lemma arc_mod_sidon {v n : ℕ} (hv : 0 < v) (D : Finset (ZMod v))
    (hs : IsSidon (D : Set (ZMod v))) (shift : ZMod v) :
    IsSidon (((Erdos30Partial.arcRuler D shift n).image
      (fun a : ℕ => (a : ZMod v))) : Set (ZMod v)) := by
  letI : NeZero v := ⟨hv.ne'⟩
  intro x hx y hy z hz w hw heq
  change x ∈ (Erdos30Partial.arcRuler D shift n).image (fun a : ℕ => (a : ZMod v)) at hx
  change y ∈ (Erdos30Partial.arcRuler D shift n).image (fun a : ℕ => (a : ZMod v)) at hy
  change z ∈ (Erdos30Partial.arcRuler D shift n).image (fun a : ℕ => (a : ZMod v)) at hz
  change w ∈ (Erdos30Partial.arcRuler D shift n).image (fun a : ℕ => (a : ZMod v)) at hw
  rcases Finset.mem_image.mp hx with ⟨xN, hxN, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨yN, hyN, rfl⟩
  rcases Finset.mem_image.mp hz with ⟨zN, hzN, rfl⟩
  rcases Finset.mem_image.mp hw with ⟨wN, hwN, rfl⟩
  change xN ∈ (Erdos30Partial.arcSelection D shift n).image (fun a => (a-shift).val+1) at hxN
  change yN ∈ (Erdos30Partial.arcSelection D shift n).image (fun a => (a-shift).val+1) at hyN
  change zN ∈ (Erdos30Partial.arcSelection D shift n).image (fun a => (a-shift).val+1) at hzN
  change wN ∈ (Erdos30Partial.arcSelection D shift n).image (fun a => (a-shift).val+1) at hwN
  rcases Finset.mem_image.mp hxN with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hyN with ⟨b, hb, rfl⟩
  rcases Finset.mem_image.mp hzN with ⟨c, hc, rfl⟩
  rcases Finset.mem_image.mp hwN with ⟨d, hd, rfl⟩
  have ha' : a ∈ D := (Finset.mem_filter.mp ha).1
  have hb' : b ∈ D := (Finset.mem_filter.mp hb).1
  have hc' : c ∈ D := (Finset.mem_filter.mp hc).1
  have hd' : d ∈ D := (Finset.mem_filter.mp hd).1
  have heq' : a + c = b + d := by
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at heq
    linear_combination heq
  rcases hs a ha' b hb' c hc' d hd' heq' with h | h
  · exact Or.inl ⟨by rw [h.1], by rw [h.2]⟩
  · exact Or.inr ⟨by rw [h.1], by rw [h.2]⟩

/-- Every nonempty cyclic Sidon set of size `k` yields an ordinary
`(k+1)`-mark ruler of span at most `v`. -/
theorem cyclic_augmentation {v : ℕ} (hv : 0 < v) (D : Finset (ZMod v))
    (hne : D.Nonempty) (hs : IsSidon (D : Set (ZMod v))) :
    D.card + 1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (v+1)) := by
  letI : NeZero v := ⟨hv.ne'⟩
  obtain ⟨shift, hshift⟩ := hne
  let A := Erdos30Partial.arcRuler D shift v
  have hsub : A ⊆ Finset.Icc 1 v := Erdos30Partial.arcRuler_subset D shift
  have h1 : 1 ∈ A := by
    change 1 ∈ (Erdos30Partial.arcSelection D shift v).image (fun a => (a-shift).val+1)
    apply Finset.mem_image.mpr
    refine ⟨shift, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨hshift, by simpa using hv⟩
    · simp
  have hmod := arc_mod_sidon (n := v) hv D hs shift
  have hbound := max_lower_bound hv hsub h1 hmod
  have hfilter : Erdos30Partial.arcSelection D shift v = D := by
    apply Finset.filter_eq_self.mpr
    intro a ha
    exact ZMod.val_lt (a-shift)
  have hcard : A.card = D.card := by
    dsimp [A]
    rw [Erdos30Partial.arcRuler_card hv, hfilter]
  simpa only [hcard] using hbound

/-- The Singer numerical consequence, conditional only on the existence of
such a cyclic set. This does not formalize the Singer existence theorem. -/
theorem singer_numerical_consequence (q : ℕ)
    (D : Finset (ZMod (q^2+q+1)))
    (hs : IsSidon (D : Set (ZMod (q^2+q+1)))) (hcard : D.card = q+1) :
    q+2 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (q^2+q+2)) := by
  have hne : D.Nonempty := Finset.card_pos.mp (by omega)
  have h := cyclic_augmentation (show 0 < q^2+q+1 by omega) D hne hs
  simpa only [hcard, Nat.add_assoc] using h

/-- The Bose numerical consequence, conditional on a cyclic set of the
stated size. This does not formalize the Bose existence theorem. -/
theorem bose_numerical_consequence (q : ℕ) (hq : 2 ≤ q)
    (D : Finset (ZMod (q^2-1)))
    (hs : IsSidon (D : Set (ZMod (q^2-1)))) (hcard : D.card = q) :
    q+1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (q^2)) := by
  have hq2 : 1 < q^2 := by nlinarith
  have hv : 0 < q^2-1 := by omega
  have hne : D.Nonempty := Finset.card_pos.mp (by omega)
  have h := cyclic_augmentation hv D hne hs
  have heq : q^2-1+1 = q^2 := by omega
  rw [hcard, heq] at h
  exact h

/-- A Bose-sized cyclic set below `sqrt N` bounds the negative error by
its distance from `floor(sqrt N)`. No prime-gap or existence theorem is
assumed or inferred here. -/
theorem deficit_lt_floor_gap (N q : ℕ) (hq : 2 ≤ q) (hsmall : q ≤ Nat.sqrt N)
    (D : Finset (ZMod (q^2-1)))
    (hs : IsSidon (D : Set (ZMod (q^2-1)))) (hcard : D.card = q) :
    Real.sqrt (N : ℝ) - (Erdos30Partial.htest N : ℝ) <
      (Nat.sqrt N : ℝ) - (q : ℝ) := by
  have hqN : q^2 ≤ N := (Nat.le_sqrt').mp hsmall
  have hbose := bose_numerical_consequence q hq D hs hcard
  have hbig : q+1 ≤ Erdos30Partial.htest N :=
    hbose.trans (Erdos30Partial.htest_monotone hqN)
  have hbigR : (q : ℝ)+1 ≤ (Erdos30Partial.htest N : ℝ) := by exact_mod_cast hbig
  have hsqrt := Real.real_sqrt_lt_nat_sqrt_succ (a := N)
  linarith

/-- A negative error at `N` can exceed the error at the preceding square
by less than one. This uses only monotonicity of the actual maximum. -/
theorem deficit_lt_floor_square_plus_one (N : ℕ) :
    Real.sqrt (N : ℝ) - (Erdos30Partial.htest N : ℝ) <
      (Nat.sqrt N : ℝ) - (Erdos30Partial.htest ((Nat.sqrt N)^2) : ℝ) + 1 := by
  have hmono := Erdos30Partial.htest_monotone (Nat.sqrt_le' N)
  have hmonoR : (Erdos30Partial.htest ((Nat.sqrt N)^2) : ℝ) ≤
      (Erdos30Partial.htest N : ℝ) := by exact_mod_cast hmono
  have hsqrt := Real.real_sqrt_lt_nat_sqrt_succ (a := N)
  linarith

/-- The same necessary-gap mechanism, with an additive 2, is unconditional
for primes using the already formalized Ruzsa construction. -/
theorem prime_deficit_gap_unconditional (N p : ℕ) (hp : p.Prime)
    (hsmall : p ≤ Nat.sqrt N) :
    Real.sqrt (N : ℝ) - (Erdos30Partial.htest N : ℝ) <
      (Nat.sqrt N : ℝ) - (p : ℝ) + 2 := by
  have hpR : (p : ℝ) ≤ Real.sqrt (N : ℝ) :=
    (Nat.cast_le.mpr hsmall).trans Real.nat_sqrt_le_real_sqrt
  have hcard := Erdos30Partial.real_lower_from_prime_below hp hpR
  have hsqrt := Real.real_sqrt_lt_nat_sqrt_succ (a := N)
  linarith

/-- If `p ≤ floor(sqrt N) < P`, any prime `p` bounds the deficit by
`P-p+2`. In particular `P` may be the next prime after `p`. -/
theorem deficit_lt_enclosing_gap (N p P : ℕ) (hp : p.Prime)
    (hlo : p ≤ Nat.sqrt N) (hhi : Nat.sqrt N < P) :
    Real.sqrt (N : ℝ) - (Erdos30Partial.htest N : ℝ) < ((P-p : ℕ) : ℝ) + 2 := by
  have hgap := prime_deficit_gap_unconditional N p hp hlo
  have hpP : p ≤ P := by omega
  have hpPR : ((P-p : ℕ) : ℝ) = (P : ℝ) - (p : ℝ) := Nat.cast_sub hpP
  have hhiR : (Nat.sqrt N : ℝ) < (P : ℝ) := by exact_mod_cast hhi
  linarith

/-- A deficit in the interval between successive indexed primes is strictly
smaller than the prime gap plus two. -/
theorem deficit_lt_nth_prime_gap (N n : ℕ)
    (hlo : Nat.nth Nat.Prime n ≤ Nat.sqrt N)
    (hhi : Nat.sqrt N < Nat.nth Nat.Prime (n+1)) :
    Real.sqrt (N : ℝ) - (Erdos30Partial.htest N : ℝ) <
      ((Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n : ℕ) : ℝ) + 2 := by
  exact deficit_lt_enclosing_gap N _ _ (Nat.prime_nth_prime n) hlo hhi

/-- Using Ruzsa rulers both below and above the square root improves the
finite estimate to half the enclosing prime gap plus one. -/
theorem deficit_le_half_nth_prime_gap (N n : ℕ)
    (hlo : Nat.nth Nat.Prime n ≤ Nat.sqrt N)
    (hhi : Nat.sqrt N < Nat.nth Nat.Prime (n+1)) :
    Real.sqrt (N : ℝ) - (Erdos30Partial.htest N : ℝ) ≤
      ((Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n : ℕ) : ℝ)/2 + 1 := by
  have hloR : ((Nat.nth Nat.Prime n : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) :=
    (Nat.cast_le.mpr hlo).trans Real.nat_sqrt_le_real_sqrt
  have hhiN : Nat.sqrt N+1 ≤ Nat.nth Nat.Prime (n+1) := by omega
  have hhiR : (Nat.sqrt N : ℝ)+1 ≤ ((Nat.nth Nat.Prime (n+1) : ℕ) : ℝ) := by
    exact_mod_cast hhiN
  have hsqrt := Real.real_sqrt_lt_nat_sqrt_succ (a := N)
  have hhiR' : Real.sqrt (N : ℝ) ≤ ((Nat.nth Nat.Prime (n+1) : ℕ) : ℝ) := by
    linarith
  have hpP : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n+1) := by omega
  have hcast : ((Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n : ℕ) : ℝ) =
      ((Nat.nth Nat.Prime (n+1) : ℕ) : ℝ) - ((Nat.nth Nat.Prime n : ℕ) : ℝ) :=
    Nat.cast_sub hpP
  have hgap := Erdos30Partial.real_two_prime_gap_lower
    (Nat.prime_nth_prime n) (Nat.prime_nth_prime (n+1)) hloR hhiR'
  linarith

/-- A deficit excludes all primes from the symmetric window of radius
`D-1` about `sqrt N`. This uses only the existing Ruzsa construction. -/
theorem no_prime_in_symmetric_window (N p : ℕ) (D : ℝ) (hp : p.Prime)
    (hdef : D ≤ Real.sqrt (N : ℝ) - (Erdos30Partial.htest N : ℝ)) :
    (p : ℝ) ≤ Real.sqrt (N : ℝ) - D + 1 ∨
      Real.sqrt (N : ℝ) + D - 1 ≤ (p : ℝ) := by
  by_cases hbelow : (p : ℝ) ≤ Real.sqrt (N : ℝ)
  · have hcard := Erdos30Partial.real_lower_from_prime_below hp hbelow
    left
    linarith
  · have habove : Real.sqrt (N : ℝ) ≤ (p : ℝ) := le_of_not_ge hbelow
    have hcard := Erdos30Partial.real_lower_from_prime_above hp habove
    right
    linarith

/-- Polynomial negative deviations for the actual maximum would force
arbitrarily late consecutive-prime gaps of the corresponding polynomial
size, with an additive loss of two. The implication uses the formalized
Ruzsa construction and does not assume a Singer or Bose existence theorem. -/
theorem polynomial_deficits_force_prime_gaps_additive
    (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ)
    (hdef : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      c * (N : ℝ)^δ ≤ Real.sqrt (N : ℝ) - (Erdos30Partial.htest N : ℝ)) :
    ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
      (2*c) * ((Nat.nth Nat.Prime n : ℕ) : ℝ)^(2*δ) ≤
        ((Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n : ℕ) : ℝ) + 2 := by
  intro B
  obtain ⟨N, hN, hdev⟩ := hdef ((Nat.nth Nat.Prime B)^2)
  let t := Nat.sqrt N
  have hBt : Nat.nth Nat.Prime B ≤ t := (Nat.le_sqrt').mpr hN
  have hcount : B < Nat.count Nat.Prime (t+1) := by
    apply (Nat.lt_nth_iff_count_lt (p := Nat.Prime) Nat.infinite_setOfPred_prime).mpr
    exact Nat.lt_succ_of_le hBt
  let n := Nat.count Nat.Prime (t+1)-1
  have hn : n+1 = Nat.count Nat.Prime (t+1) := by dsimp [n]; omega
  have hnB : B ≤ n := by omega
  have hlo : Nat.nth Nat.Prime n ≤ t := by
    have hh := Nat.nth_lt_of_lt_count (show n < Nat.count Nat.Prime (t+1) by omega)
    omega
  have hhi : t < Nat.nth Nat.Prime (n+1) := by
    have hh := Nat.le_nth_count (p := Nat.Prime) Nat.infinite_setOfPred_prime (t+1)
    rw [← hn] at hh
    omega
  have hp2 : (Nat.nth Nat.Prime n)^2 ≤ N := (Nat.le_sqrt').mp hlo
  have hp2R : ((Nat.nth Nat.Prime n : ℕ) : ℝ)^2 ≤ (N : ℝ) := by exact_mod_cast hp2
  have hpPow : ((Nat.nth Nat.Prime n : ℕ) : ℝ)^(2*δ) =
      (((Nat.nth Nat.Prime n : ℕ) : ℝ)^2)^δ := by
    rw [Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num [Real.rpow_natCast]
  have hpow : ((Nat.nth Nat.Prime n : ℕ) : ℝ)^(2*δ) ≤ (N : ℝ)^δ := by
    rw [hpPow]
    exact Real.rpow_le_rpow (sq_nonneg _) hp2R hδ.le
  have hgap := deficit_le_half_nth_prime_gap N n hlo hhi
  have hcmp := (mul_le_mul_of_nonneg_left hpow hc.le).trans hdev
  refine ⟨n, hnB, ?_⟩
  nlinarith

/-- Hence a fixed-power negative subsequence would imply infinitely many
fixed-power gaps between consecutive primes. This is only a necessary
condition; no converse is asserted. -/
theorem polynomial_deficits_force_prime_gaps
    (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ)
    (hdef : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      c * (N : ℝ)^δ ≤ Real.sqrt (N : ℝ) - (Erdos30Partial.htest N : ℝ)) :
    ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
      c * ((Nat.nth Nat.Prime n : ℕ) : ℝ)^(2*δ) <
        ((Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n : ℕ) : ℝ) := by
  have htNat : Tendsto (Nat.nth Nat.Prime) atTop atTop :=
    (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).tendsto_atTop
  have htR : Tendsto (fun n : ℕ => ((Nat.nth Nat.Prime n : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp htNat
  have htPow : Tendsto (fun n : ℕ => ((Nat.nth Nat.Prime n : ℕ) : ℝ)^(2*δ))
      atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 2*δ by linarith)).comp htR
  obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp
    (htPow.eventually (eventually_ge_atTop (4/c)))
  intro B
  obtain ⟨n, hn, hgap⟩ :=
    polynomial_deficits_force_prime_gaps_additive c δ hc hδ hdef (max B B₀)
  have hn₀ : B₀ ≤ n := (le_max_right B B₀).trans hn
  have hlarge := (div_le_iff₀ hc).mp (hB₀ n hn₀)
  refine ⟨n, (le_max_left B B₀).trans hn, ?_⟩
  nlinarith

/-- As a contrapositive, subpower upper bounds for consecutive-prime gaps
would establish the negative side of the conjectured estimate. The
hypothesis is not proved here, and no claim is made about the positive side. -/
theorem subpower_prime_gaps_imply_negative_side
    (hgap : ∀ η : ℝ, 0 < η → ∀ C : ℝ, 0 < C → ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      ((Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n : ℕ) : ℝ) ≤
        C * ((Nat.nth Nat.Prime n : ℕ) : ℝ)^η) :
    ∀ δ : ℝ, 0 < δ → ∀ c : ℝ, 0 < c → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      Real.sqrt (N : ℝ) - (Erdos30Partial.htest N : ℝ) < c * (N : ℝ)^δ := by
  intro δ hδ c hc
  by_contra hn
  push Not at hn
  obtain ⟨B, hB⟩ := hgap (2*δ) (by linarith) c hc
  obtain ⟨n, hnB, hlarge⟩ := polynomial_deficits_force_prime_gaps c δ hc hδ hn B
  exact (not_lt_of_ge (hB n hnB)) hlarge

/-- A positive deficit of `D` forces every prime at or below the integer
square root to be more than `D-2` below it. -/
theorem no_prime_in_deficit_window (N p : ℕ) (D : ℝ) (hp : p.Prime)
    (hsmall : p ≤ Nat.sqrt N)
    (hdef : D ≤ Real.sqrt (N : ℝ) - (Erdos30Partial.htest N : ℝ)) :
    (p : ℝ) < (Nat.sqrt N : ℝ) - D + 2 := by
  have hgap := prime_deficit_gap_unconditional N p hp hsmall
  linarith

#print axioms no_prime_in_deficit_window
#print axioms no_prime_in_symmetric_window
#print axioms deficit_le_half_nth_prime_gap
#print axioms subpower_prime_gaps_imply_negative_side
#print axioms polynomial_deficits_force_prime_gaps
#print axioms polynomial_deficits_force_prime_gaps_additive
#print axioms deficit_lt_nth_prime_gap
#print axioms deficit_lt_enclosing_gap
#print axioms prime_deficit_gap_unconditional
#print axioms deficit_lt_floor_square_plus_one
#print axioms deficit_lt_floor_gap
#print axioms singer_numerical_consequence
#print axioms bose_numerical_consequence
#print axioms cyclic_augmentation
#print axioms extend_endpoint
#print axioms max_lower_bound
end Erdos30Chowla
