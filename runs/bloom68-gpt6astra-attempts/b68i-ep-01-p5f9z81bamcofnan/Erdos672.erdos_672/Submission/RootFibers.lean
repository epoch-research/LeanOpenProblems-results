/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Valuations

/-!
# Root-fiber capacity for primitive arithmetic progressions

Write `n + i * d = A i * X i ^ l` and put `K = k - 1` and `M = n + K * d`.
Under `K ^ l < M ^ (l - 1)`, roots belonging to one fixed coefficient have
pairwise natural distance strictly less than `d`. Hence their residues modulo
`d` are distinct. Primitivity makes these residues units, and their powers lie
in a common fiber. Translating a nonempty power fiber by the inverse of one
of its elements injects it into the solutions of `u ^ l = 1`.

The resulting coefficient multiplicity bound is a necessary condition only,
not a proof of Erdős problem 672. No hypothesis on the whole progression
product is needed. The diameter argument uses only natural-number algebra
and inequalities, not real roots. All results allow `d = 1`.
-/

namespace Erdos672RootFibers

open Erdos672Valuations

/-- The number `rho_l(d)` of `l`th roots of unity among the units modulo `d`.
The definition is total; the counting theorems assume `d > 0`. -/
noncomputable def rho (l d : ℕ) : ℕ :=
  Nat.card {u : (ZMod d)ˣ // u ^ l = 1}

/-- Elementary two-root diameter lemma. The span bound and the upper bound
on `M` suffice; no roots in an ordered field are involved. -/
theorem root_gap_lt_of_height {A U V d K M l : ℕ}
    (hA : 0 < A) (hd : 0 < d) (hl : 2 ≤ l) (hUV : U ≤ V)
    (hspan : A * (V ^ l - U ^ l) ≤ K * d)
    (hM : M ≤ A * U ^ l + K * d)
    (hheight : K ^ l < M ^ (l - 1)) : V - U < d := by
  have hl' : l - 1 + 1 = l := by omega
  have hpow (x : ℕ) : x ^ l = x * x ^ (l - 1) := by
    simpa only [hl'] using pow_succ' x (l - 1)
  have hsmall : U ^ l ≤ U * V ^ (l - 1) := by
    rw [hpow U]
    exact Nat.mul_le_mul_left U (Nat.pow_le_pow_left hUV (l - 1))
  have hgap : (V - U) * V ^ (l - 1) ≤ V ^ l - U ^ l := by
    rw [Nat.mul_sub_right_distrib, ← hpow V]
    exact Nat.sub_le_sub_left hsmall _
  by_contra hnot
  have hdgap : d ≤ V - U := by omega
  have hAV : A * V ^ (l - 1) ≤ K := by
    apply Nat.le_of_mul_le_mul_right (c := d) _ hd
    calc
      A * V ^ (l - 1) * d = A * (d * V ^ (l - 1)) := by ring
      _ ≤ A * ((V - U) * V ^ (l - 1)) :=
        Nat.mul_le_mul_left A (Nat.mul_le_mul_right _ hdgap)
      _ ≤ A * (V ^ l - U ^ l) := Nat.mul_le_mul_left A hgap
      _ ≤ K * d := hspan
  have hAU : A * U ^ l ≤ K * U := by
    calc
      A * U ^ l ≤ A * (U * V ^ (l - 1)) := Nat.mul_le_mul_left A hsmall
      _ = (A * V ^ (l - 1)) * U := by ring
      _ ≤ K * U := Nat.mul_le_mul_right U hAV
  have hMV : M ≤ K * V := by
    calc
      M ≤ A * U ^ l + K * d := hM
      _ ≤ K * U + K * d := Nat.add_le_add_right hAU _
      _ = K * (U + d) := by ring
      _ ≤ K * V := Nat.mul_le_mul_left K (by omega)
  have hV : V ^ (l - 1) ≤ K := by
    calc
      V ^ (l - 1) = 1 * V ^ (l - 1) := by simp
      _ ≤ A * V ^ (l - 1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ K := hAV
  have hcontr : M ^ (l - 1) ≤ K ^ l := by
    calc
      M ^ (l - 1) ≤ (K * V) ^ (l - 1) := Nat.pow_le_pow_left hMV _
      _ = K ^ (l - 1) * V ^ (l - 1) := mul_pow _ _ _
      _ ≤ K ^ (l - 1) * K := Nat.mul_le_mul_left _ hV
      _ = K ^ l := by rw [← pow_succ, hl']
  exact (not_le_of_gt hheight) hcontr

/-- For a fixed coefficient, the roots strictly increase with the indices.
The term identities themselves suffice; positivity of the coefficient and
of the exponent need not be assumed separately here. -/
theorem root_lt_of_index_lt {n d l A U V i j : ℕ}
    (hd : 0 < d) (hij : i < j)
    (hU : n + i * d = A * U ^ l) (hV : n + j * d = A * V ^ l) : U < V := by
  by_contra hnot
  have hVU : V ≤ U := by omega
  have hp := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hVU l)
  have ht := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hd) n
  omega

/-- Any two terms with the same coefficient have root distance less than
`d` under the height condition. The indices need not be ordered. -/
theorem same_coefficient_root_dist_lt {n d k l A U V i j : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hl : 2 ≤ l) (hi : i < k) (hj : j < k)
    (hU : n + i * d = A * U ^ l) (hV : n + j * d = A * V ^ l)
    (hheight : (k - 1) ^ l < (n + (k - 1) * d) ^ (l - 1)) :
    Nat.dist U V < d := by
  have bound {r s u v : ℕ} (hs : s < k)
      (hu : n + r * d = A * u ^ l) (hv : n + s * d = A * v ^ l)
      (huv : u ≤ v) : v - u < d := by
    have hA : 0 < A := Nat.pos_of_mul_pos_right (hu ▸ term_pos hn r)
    apply root_gap_lt_of_height hA hd hl huv _ _ hheight
    · calc
        A * (v ^ l - u ^ l) = (s - r) * d := by
          rw [Nat.mul_sub_left_distrib, ← hv, ← hu, Nat.add_sub_add_left,
            ← Nat.mul_sub_right_distrib]
        _ ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    · rw [← hu]
      omega
  rcases le_total U V with hUV | hVU
  · rw [Nat.dist_eq_sub_of_le hUV]
    exact bound hj hU hV hUV
  · rw [Nat.dist_eq_sub_of_le_right hVU]
    exact bound hi hV hU hVU

/-- Array form of the same-coefficient diameter bound. Positivity of the
coefficients and roots follows from the positive term identities, so it is
not an additional hypothesis. -/
theorem coefficient_fiber_roots_dist_lt {n d k l : ℕ} {A X : ℕ → ℕ}
    (hn : 0 < n) (hd : 0 < d) (hl : 2 ≤ l)
    (hfactor : ∀ i < k, n + i * d = A i * X i ^ l)
    (hheight : (k - 1) ^ l < (n + (k - 1) * d) ^ (l - 1))
    {i j : ℕ} (hi : i < k) (hj : j < k) (hA : A i = A j) :
    Nat.dist (X i) (X j) < d := by
  apply same_coefficient_root_dist_lt hn hd hl hi hj (hfactor i hi) _ hheight
  simpa only [hA] using hfactor j hj

/-- Congruent natural numbers at distance less than the modulus are equal.
This also treats modulus one, without any nontriviality assumption on `ZMod`. -/
theorem eq_of_modEq_of_dist_lt {d U V : ℕ}
    (hmod : U ≡ V [MOD d]) (hdist : Nat.dist U V < d) : U = V := by
  rcases le_total U V with hUV | hVU
  · rw [Nat.dist_eq_sub_of_le hUV] at hdist
    have := Nat.eq_zero_of_dvd_of_lt hmod.dvd' hdist
    omega
  · rw [Nat.dist_eq_sub_of_le_right hVU] at hdist
    have := Nat.eq_zero_of_dvd_of_lt hmod.symm.dvd' hdist
    omega

/-- Reduction modulo `d` is injective on the indices having any one fixed
coefficient. This is injectivity of indices, not just of distinct root values. -/
theorem coefficient_fiber_residues_injOn {n d k l : ℕ} {A X : ℕ → ℕ}
    (hn : 0 < n) (hd : 0 < d) (hl : 2 ≤ l)
    (hfactor : ∀ i < k, n + i * d = A i * X i ^ l)
    (hheight : (k - 1) ^ l < (n + (k - 1) * d) ^ (l - 1)) (a : ℕ) :
    Set.InjOn (fun i : ℕ => (X i : ZMod d)) {i | i < k ∧ A i = a} := by
  intro i hi j hj hmod
  have hA : A i = A j := hi.2.trans hj.2.symm
  have hX : X i = X j := eq_of_modEq_of_dist_lt
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp hmod)
    (coefficient_fiber_roots_dist_lt hn hd hl hfactor hheight hi.1 hj.1 hA)
  apply Erdos672Aux.progression_term_injective n hd
  change n + i * d = n + j * d
  rw [hfactor i hi.1, hfactor j hj.1, hA, hX]

/-- A coefficient dividing a primitive progression term is coprime to `d`. -/
theorem coefficient_coprime_difference {n d l A X i : ℕ}
    (hnd : n.gcd d = 1) (hfactor : n + i * d = A * X ^ l) : A.Coprime d := by
  exact (term_coprime_difference hnd i).of_dvd_left ⟨X ^ l, hfactor⟩

/-- Every extracted root is coprime to `d`, for any positive exponent. -/
theorem root_coprime_difference {n d l A X i : ℕ}
    (hnd : n.gcd d = 1) (hl : 0 < l)
    (hfactor : n + i * d = A * X ^ l) : X.Coprime d := by
  apply (term_coprime_difference hnd i).of_dvd_left
  rw [hfactor]
  exact dvd_mul_of_dvd_right (dvd_pow_self X (ne_of_gt hl)) A

/-- The powers of all roots for coefficient `A` lie in the congruence fiber
`A * X ^ l ≡ n (mod d)`. -/
theorem root_power_modEq {n d l A X i : ℕ}
    (hfactor : n + i * d = A * X ^ l) : A * X ^ l ≡ n [MOD d] := by
  rw [← hfactor]
  simp [Nat.ModEq, Nat.add_mod]

/-- The common fiber identity in the unit group, where cancellation is valid
also for `d = 1`. -/
theorem coefficient_mul_root_unit_pow {n d l A X i : ℕ}
    (hnd : n.gcd d = 1) (hl : 0 < l)
    (hfactor : n + i * d = A * X ^ l) :
    ZMod.unitOfCoprime A (coefficient_coprime_difference hnd hfactor) *
        (ZMod.unitOfCoprime X (root_coprime_difference hnd hl hfactor)) ^ l =
      ZMod.unitOfCoprime n hnd := by
  apply Units.ext
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
  simpa only [Nat.cast_mul, Nat.cast_pow] using
    (ZMod.natCast_eq_natCast_iff (A * X ^ l) n d).mpr (root_power_modEq hfactor)

/-- Two roots of the same coefficient have equal powers in the unit group. -/
theorem same_coefficient_unit_powers {n d l A U V i j : ℕ}
    (hnd : n.gcd d = 1) (hl : 0 < l)
    (hU : n + i * d = A * U ^ l) (hV : n + j * d = A * V ^ l) :
    (ZMod.unitOfCoprime U (root_coprime_difference hnd hl hU)) ^ l =
      (ZMod.unitOfCoprime V (root_coprime_difference hnd hl hV)) ^ l := by
  exact mul_left_cancel ((coefficient_mul_root_unit_pow hnd hl hU).trans
    (coefficient_mul_root_unit_pow hnd hl hV).symm)

/-- Finite commutative-group fiber bound. In the nonempty case the actual
injection is `x ↦ f x * (f x₀)⁻¹`; the empty case is immediate. -/
theorem card_le_pow_one_of_injective {S G : Type*} [CommGroup G] [Finite G]
    (l : ℕ) (f : S → G) (hinj : Function.Injective f)
    (hpow : ∀ x y, f x ^ l = f y ^ l) :
    Nat.card S ≤ Nat.card {u : G // u ^ l = 1} := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · let := hS
    simp
  · obtain ⟨x₀⟩ := hS
    let g : S → {u : G // u ^ l = 1} := fun x =>
      ⟨f x * (f x₀)⁻¹, by rw [mul_pow, inv_pow, hpow x x₀, mul_inv_cancel]⟩
    apply Nat.card_le_card_of_injective g
    intro x y hxy
    apply hinj
    exact mul_right_cancel (congrArg Subtype.val hxy)

/-- Every power fiber in the unit group has at most `rho l d` elements. -/
theorem unit_power_fiber_card_le {d : ℕ} (hd : 0 < d) (l : ℕ) (c : (ZMod d)ˣ) :
    Nat.card {u : (ZMod d)ˣ // u ^ l = c} ≤ rho l d := by
  let : NeZero d := ⟨ne_of_gt hd⟩
  exact card_le_pow_one_of_injective l Subtype.val Subtype.val_injective
    (fun x y => x.property.trans y.property.symm)

/-- Main capacity bound: under the height condition, the number of indices
with any fixed coefficient is at most the number of unit `l`th roots of unity
modulo `d`. No perfect-power product hypothesis is used. -/
theorem coefficient_fiber_card_le {n d k l : ℕ} {A X : ℕ → ℕ}
    (hn : 0 < n) (hd : 0 < d) (hnd : n.gcd d = 1) (hl : 2 ≤ l)
    (hfactor : ∀ i < k, n + i * d = A i * X i ^ l)
    (hheight : (k - 1) ^ l < (n + (k - 1) * d) ^ (l - 1)) (a : ℕ) :
    ((Finset.range k).filter (fun i => A i = a)).card ≤ rho l d := by
  classical
  let : NeZero d := ⟨ne_of_gt hd⟩
  let s := (Finset.range k).filter (fun i => A i = a)
  have hs (i : s) : (i : ℕ) < k ∧ A i = a := by
    simpa only [s, Finset.mem_filter, Finset.mem_range] using i.property
  have hfac (i : s) : n + (i : ℕ) * d = a * X i ^ l := by
    simpa only [(hs i).2] using hfactor i (hs i).1
  have hlpos : 0 < l := by omega
  let f : s → (ZMod d)ˣ := fun i =>
    ZMod.unitOfCoprime (X i) (root_coprime_difference hnd hlpos (hfac i))
  have hinj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply coefficient_fiber_residues_injOn hn hd hl hfactor hheight a (hs i) (hs j)
    exact congrArg (fun u : (ZMod d)ˣ => (u : ZMod d)) hij
  have hpow (i j : s) : f i ^ l = f j ^ l :=
    same_coefficient_unit_powers hnd hlpos (hfac i) (hfac j)
  have hcard := card_le_pow_one_of_injective l f hinj hpow
  simpa only [s, rho, Nat.card_eq_finsetCard] using hcard

/-- Modulus one is harmless: its unit group, and hence every root-of-unity
subtype, has one element. Thus the main bound specializes to multiplicity one. -/
@[simp] theorem rho_one (l : ℕ) : rho l 1 = 1 := by
  unfold rho
  exact Nat.card_of_subsingleton (⟨1, one_pow l⟩ : {u : (ZMod 1)ˣ // u ^ l = 1})

/-- The canonical extracted root of every positive primitive progression term
is coprime to the common difference. -/
theorem canonical_root_coprime_difference {n d l : ℕ}
    (hn : 0 < n) (hnd : n.gcd d = 1) (hl : 0 < l) (i : ℕ) :
    (powerQuotient l (n + i * d)).Coprime d := by
  exact root_coprime_difference hnd hl
    (eq_powerResidue_mul_powerQuotient_pow (term_pos hn i) l)

/-- The diameter bound for the canonical valuation decomposition. -/
theorem canonical_coefficient_fiber_roots_dist_lt {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hl : 2 ≤ l)
    (hheight : (k - 1) ^ l < (n + (k - 1) * d) ^ (l - 1))
    {i j : ℕ} (hi : i < k) (hj : j < k)
    (hA : powerResidue l (n + i * d) = powerResidue l (n + j * d)) :
    Nat.dist (powerQuotient l (n + i * d)) (powerQuotient l (n + j * d)) < d := by
  exact coefficient_fiber_roots_dist_lt hn hd hl
    (fun r _ => eq_powerResidue_mul_powerQuotient_pow (term_pos hn r) l)
    hheight hi hj hA

/-- Canonical root residues are injective on every fixed-coefficient fiber. -/
theorem canonical_coefficient_fiber_residues_injOn {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hl : 2 ≤ l)
    (hheight : (k - 1) ^ l < (n + (k - 1) * d) ^ (l - 1)) (a : ℕ) :
    Set.InjOn (fun i : ℕ => (powerQuotient l (n + i * d) : ZMod d))
      {i | i < k ∧ powerResidue l (n + i * d) = a} := by
  exact coefficient_fiber_residues_injOn hn hd hl
    (fun r _ => eq_powerResidue_mul_powerQuotient_pow (term_pos hn r) l) hheight a

/-- The global necessary coefficient-capacity condition for the canonical
`powerResidue` / `powerQuotient` decomposition. It does not assert that such
progressions are impossible. -/
theorem canonical_coefficient_fiber_card_le {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hnd : n.gcd d = 1) (hl : 2 ≤ l)
    (hheight : (k - 1) ^ l < (n + (k - 1) * d) ^ (l - 1)) (a : ℕ) :
    ((Finset.range k).filter (fun i => powerResidue l (n + i * d) = a)).card ≤
      rho l d := by
  exact coefficient_fiber_card_le hn hd hnd hl
    (fun r _ => eq_powerResidue_mul_powerQuotient_pow (term_pos hn r) l) hheight a

end Erdos672RootFibers
