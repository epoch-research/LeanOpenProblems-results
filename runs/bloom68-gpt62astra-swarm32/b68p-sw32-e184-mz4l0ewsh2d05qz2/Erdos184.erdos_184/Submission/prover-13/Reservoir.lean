import FormalConjecturesUtil

/-! # A small set meeting simultaneous reservoir quotas

We sample a tuple of vertices with replacement; a tuple avoiding one prescribed block
comes from the smaller power of the complement. This counting argument needs no
probability space. Dividing each quota set into disjoint blocks then gives a multi-hit
reservoir.
-/

open Finset
open scoped Classical
namespace Erdos184Prep

variable {V I : Type*} [Fintype V] [Fintype I]

/-- Count tuples in powers of the complements of the sets. -/
theorem exists_hitting_tuple (S : I → Finset V) (t q : ℕ)
    (hsize : ∀ i, q ≤ (S i).card)
    (hcount : Fintype.card I * (Fintype.card V - q)^t < (Fintype.card V)^t) :
    ∃ f : Fin t → V, ∀ i, ∃ j, f j ∈ S i := by
  classical
  let bad (i : I) : Finset (Fin t → V) :=
    univ.image (fun g : Fin t → ↥((S i)ᶜ) => fun j => ((g j : ↥((S i)ᶜ)) : V))
  by_contra! hh
  have hcover : (univ : Finset (Fin t → V)) ⊆ univ.biUnion bad := by
    intro f hf
    obtain ⟨i, hi⟩ := hh f
    refine mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩
    change f ∈ univ.image _
    apply mem_image.mpr
    exact ⟨fun j => ⟨f j, mem_compl.mpr (hi j)⟩, mem_univ _, rfl⟩
  have hbad (i : I) : (bad i).card ≤ (Fintype.card V - q)^t := by
    calc
      (bad i).card ≤ (univ : Finset (Fin t → ↥((S i)ᶜ))).card := card_image_le
      _ = (Fintype.card V - (S i).card)^t := by simp
      _ ≤ _ := pow_le_pow_left' (Nat.sub_le_sub_left (hsize i) _) _
  exact hcount.not_ge <| calc
    (Fintype.card V)^t = (univ : Finset (Fin t → V)).card := by simp
    _ ≤ (univ.biUnion bad).card := card_le_card hcover
    _ ≤ ∑ i, (bad i).card := card_biUnion_le
    _ ≤ ∑ _i : I, (Fintype.card V - q)^t := sum_le_sum (fun i _ => hbad i)
    _ = _ := by simp

/-- Quantitative bound for sampling simultaneous disjoint sub-blocks. -/
theorem exists_multihit_tuple (S : I → Finset V) (k q t : ℕ)
    (hsize : ∀ i, k*q ≤ (S i).card)
    (hcount : Fintype.card I * k * (Fintype.card V - q)^t < (Fintype.card V)^t) :
    ∃ U : Finset V, U.card ≤ t ∧ ∀ i, k ≤ (U ∩ S i).card := by
  classical
  have he (i : I) : Nonempty ((Fin k × Fin q) ↪ S i) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hsize i)
  let e (i : I) := (he i).some
  let blk (z : I × Fin k) : Finset V :=
    univ.image <| fun l : Fin q => (e z.1 (z.2, l)).1
  have hb (z : I × Fin k) : q ≤ (blk z).card := by
    let g : Fin q → V := fun l => (e z.1 (z.2,l)).1
    have hinj : Function.Injective g := by
      intro l l' h
      exact congrArg Prod.snd ((e z.1).injective (Subtype.ext h))
    change q ≤ (univ.image g).card
    rw [card_image_of_injective _ hinj]
    simp
  obtain ⟨f, hf⟩ := exists_hitting_tuple blk t q hb (by simpa using hcount)
  refine ⟨univ.image f, (card_image_le.trans_eq (by simp)), fun i ↦ ?_⟩
  have hj (l : Fin k) : ∃ x : Fin q, ((e i (l,x)).1 : V) ∈ univ.image f := by
    obtain ⟨j, hmem⟩ := hf (i,l)
    obtain ⟨x, _, heq⟩ := mem_image.mp hmem
    exact ⟨x, heq ▸ mem_image_of_mem f (mem_univ j)⟩
  choose g hg using hj
  let h (l : Fin k) : ↥(univ.image f ∩ S i) :=
    ⟨(e i (l,g l)).1, mem_inter.mpr ⟨hg l, (e i (l,g l)).2⟩⟩
  have hi : Function.Injective h := by
    intro l l' heq
    have hval : (e i (l,g l)).1 = (e i (l',g l')).1 := congrArg (fun z : ↥(univ.image f ∩ S i) => z.1) heq
    exact congrArg Prod.fst ((e i).injective (Subtype.ext hval))
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective h hi

private lemma bernoulli_nat (u v s : ℕ) : (u + s*v) * u^s ≤ (u+v)^s * u := by
  induction s with
  | zero => simp
  | succ s ih =>
    calc
      (u + (s+1)*v)*u^(s+1) ≤ (u + s*v)*u^s*(u+v) := by
        rw [pow_succ]
        nlinarith [Nat.zero_le (s*v*v*u^s)]
      _ ≤ ((u+v)^s * u) * (u+v) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ]; ring

private lemma amplified_count {D n q s a m : ℕ}
    (hq : q < n) (hr : D*n ≤ q*s) (hm : m < (D+1)^a) :
    m*(n-q)^(s*a) < n^(s*a) := by
  let u := n-q
  have hu : 0 < u := Nat.sub_pos_of_lt hq
  have hun : u+q=n := Nat.sub_add_cancel hq.le
  have h1 : (D+1)*u ≤ u+s*q := by
    have : D*u ≤ D*n := Nat.mul_le_mul_left _ (Nat.sub_le n q)
    nlinarith
  have hb : (D+1)*u^s ≤ n^s := by
    apply Nat.le_of_mul_le_mul_right (c := u) _ hu
    calc
      ((D+1) * u^s) * u = ((D+1)*u) * u^s := by ring
      _ ≤ (u+s*q) * u^s := Nat.mul_le_mul_right _ h1
      _ ≤ (u+q)^s*u := bernoulli_nat u q s
      _ = n^s*u := by rw [hun]
  change m*u^(s*a) < n^(s*a)
  calc
    _ < (D+1)^a*u^(s*a) := Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos hu)
    _ = ((D+1)*u^s)^a := by rw [pow_mul, mul_pow]
    _ ≤ (n^s)^a := pow_le_pow_left' hb _
    _ = n^(s*a) := (pow_mul ..).symm

/-- Polynomial regime: each quota set has `k` disjoint `q`-sets.
`a` independent batches of `s` observations suffice to see every block.
Typically `a` is a large absolute constant, `s=o(card V)`, and `D` grows polynomially. -/
theorem exists_reservoir (S : I → Finset V) (k q s a D : ℕ)
    (hsize : ∀ i, k*q ≤ (S i).card) (hq : q < Fintype.card V)
    (hr : D * Fintype.card V ≤ q*s) (hm : Fintype.card I * k < (D+1)^a) :
    ∃ U : Finset V, U.card ≤ s*a ∧ ∀ i, k ≤ (U ∩ S i).card :=
  exists_multihit_tuple S k q (s*a) hsize (amplified_count hq hr hm)

/-- A convenient fixed-scale sampler for robust-neighborhood quotas.  The separation
`100,74,70` of exponents also leaves room for the forbidden routing vertices. -/
theorem exists_reservoir_scale (S : I → Finset V) {p : ℕ} (hp : 500 ≤ p)
    (hlo : p^100 ≤ Fintype.card V) (hhi : Fintype.card V ≤ p^101)
    (hm : Fintype.card I ≤ p^400) (hsize : ∀ i, p^74 ≤ (S i).card) :
    ∃ U : Finset V, U.card ≤ p^99 ∧ ∀ i, p^70 ≤ (U ∩ S i).card := by
  classical
  obtain ⟨U, hU, hi⟩ := exists_reservoir S (p^70) (p^4) (p^98) 500 p
    (fun i => by rw [← pow_add]; exact hsize i)
    (lt_of_lt_of_le (pow_lt_pow_right₀ (by omega : 1 < p) (by decide : 4 < 100)) hlo)
    (calc
      p * Fintype.card V ≤ p * p^101 := Nat.mul_le_mul_left _ hhi
      _ = p^4 * p^98 := by rw [← pow_succ', ← pow_add])
    (calc
      Fintype.card I * p^70 ≤ p^400 * p^70 := Nat.mul_le_mul_right _ hm
      _ = p^470 := (pow_add p 400 70).symm
      _ < p^500 := pow_lt_pow_right₀ (by omega) (by decide)
      _ ≤ (p+1)^500 := pow_le_pow_left' (by omega : p ≤ p+1) _)
  exact ⟨U, hU.trans (by rw [show p^99 = p^98 * p from pow_succ p 98]; gcongr), hi⟩

end Erdos184Prep
