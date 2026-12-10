import FormalConjecturesUtil

/-!
# Balance from disjoint short blocks

In a slab of `s * u` indices, each residue modulo `u` gives one block of length
`s`. Full slabs cover at least half of any interval of length at least `2 * (s * u)`.
If the interval itself contains at least half the progression, the short-block
bound with factor `16` therefore gives balance with factor `64`.
-/

namespace E138

open Finset

/-- Each Boolean color occurs on at least a `1/64` fraction of the progression. -/
def Balanced (bits : ℕ → Bool) (k a d : ℕ) : Prop :=
  ∀ c : Bool, k ≤ 64 * ((univ : Finset (Fin k)).filter fun i => bits (a + i.val * d) = c).card

/-- Counts on the rows of an embedding can be added without counting any hit twice. -/
private lemma count_rows {J : Type*} [Fintype J] {s k : ℕ} (e : J × Fin s ↪ Fin k)
    (P : Fin k → Prop) [DecidablePred P]
    (hrow : ∀ j : J, s ≤ 16 * (univ.filter fun i : Fin s => P (e (j, i))).card) :
    Fintype.card J * s ≤ 16 * (univ.filter P).card := by
  have hsum : (∑ j : J, (univ.filter fun i : Fin s => P (e (j, i))).card) ≤
      (univ.filter P).card := calc
    _ = (univ.filter fun x : J × Fin s => P (e x)).card := by
      simp only [card_filter, Fintype.sum_prod_type]
    _ ≤ _ := card_le_card_of_injOn e
      (fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩) e.injective.injOn
  refine le_trans ?_ (Nat.mul_le_mul_left 16 hsum)
  rw [mul_sum]
  simpa using (sum_le_sum (s := univ) fun j _ => hrow j)

/-- Reorder `(slab, residue, position)` into index order `(slab, position, residue)`. -/
private def slabIndex {n s u : ℕ} : (Fin n × Fin u) × Fin s ≃ Fin (n * (s * u)) :=
  ((Equiv.prodAssoc _ _ _).trans
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodComm _ _).trans finProdFinEquiv))).trans
    finProdFinEquiv

variable {α : Type*} {tag : ℕ → α} {b : α → Bool} {s k a d : ℕ}
variable (hs : 128 ≤ s) (hk : 4 * s ≤ k)
variable (hshort : ∀ x v : ℕ, Function.Injective (fun i : Fin s => tag (x + i.val * v)) →
  ∀ c : Bool, s ≤ 16 * ((univ : Finset (Fin s)).filter fun i => b (tag (x + i.val * v)) = c).card)

include hshort in
private lemma balanced_on_interval {start len u : ℕ} (hs0 : 0 < s) (hu : 0 < u)
    (hfit : start + len ≤ k) (hhalf : k ≤ 2 * len) (hslab : 2 * (s * u) ≤ len)
    (hblocks : ∀ h : ℕ, h + (s - 1) * u < len →
      Function.Injective (fun i : Fin s => tag (a + (start + h + i.val * u) * d))) :
    Balanced (b ∘ tag) k a d := by
  let n := len / (s * u)
  have hn : n * (s * u) ≤ len := Nat.div_mul_le_self ..
  have hcover : k ≤ 4 * (n * u * s) := by
    have hrem := Nat.mod_lt len (Nat.mul_pos hs0 hu)
    have hdiv : n * (s * u) + len % (s * u) = len := Nat.div_add_mod' ..
    rw [show n * u * s = n * (s * u) by ring]
    omega
  let e : (Fin n × Fin u) × Fin s ↪ Fin k :=
    (slabIndex.toEmbedding.trans (Fin.natAddEmb start)).trans
      (Fin.castLEEmb ((Nat.add_le_add_left hn start).trans hfit))
  let first (p : Fin n × Fin u) := p.1.val * (s * u) + p.2.val
  have index_eq (p : Fin n × Fin u) (i : Fin s) :
      (slabIndex (p, i)).val = first p + i.val * u := by
    change p.2.val + u * i.val + s * u * p.1.val = p.1.val * (s * u) + p.2.val + i.val * u
    ring
  have inside (p : Fin n × Fin u) : first p + (s - 1) * u < len := by
    let last : Fin s := ⟨s - 1, by omega⟩
    simpa only [index_eq, last] using lt_of_lt_of_le (slabIndex (p, last)).isLt hn
  intro c
  let P (j : Fin k) := b (tag (a + j.val * d)) = c
  have hcount := count_rows e P fun p => by
    have hAP (i : Fin s) : a + (start + first p + i.val * u) * d =
        (a + (start + first p) * d) + i.val * (u * d) := by ring
    have hi := hblocks (first p) (inside p)
    have h := hshort (a + (start + first p) * d) (u * d) (by simpa only [hAP] using hi) c
    have he (i : Fin s) : (e (p, i)).val = start + first p + i.val * u := by
      change start + (slabIndex (p, i)).val = _
      rw [index_eq]
      exact (Nat.add_assoc ..).symm
    simpa only [P, he, hAP] using h
  simp only [Fintype.card_prod, Fintype.card_fin] at hcount
  change k ≤ 64 * (univ.filter P).card
  omega

include hs hk hshort

/-- Balance from injectivity on all length-`s` subprogressions at index step `u`. -/
theorem balanced_of_spaced {u : ℕ} (hu : 1 ≤ u) (hsize : 2 * s * u ≤ k)
    (hblocks : ∀ h : ℕ, h + (s - 1) * u < k →
      Function.Injective (fun i : Fin s => tag (a + (h + i.val * u) * d))) :
    Balanced (b ∘ tag) k a d := by
  have hfull : k < 2 * k := by omega
  apply balanced_on_interval hshort (start := 0) (len := k) (u := u) (by omega) hu
    (by simp) hfull.le (by simpa only [Nat.mul_assoc] using hsize)
  simpa only [Nat.zero_add] using hblocks

/-- Balance from one injective contiguous segment containing at least half the progression. -/
theorem balanced_of_segment {start len : ℕ} (hfit : start + len ≤ k) (hhalf : k ≤ 2 * len)
    (hinj : Function.Injective (fun i : Fin len => tag (a + (start + i.val) * d))) :
    Balanced (b ∘ tag) k a d := by
  apply balanced_on_interval hshort (u := 1) (by omega) (by decide) hfit hhalf
    (by rw [Nat.mul_one]; omega)
  intro h hh
  simp only [Nat.mul_one] at hh ⊢
  let shift (i : Fin s) : Fin len := ⟨h + i.val, by have := i.isLt; omega⟩
  intro i j heq
  have he : shift i = shift j := hinj (by simpa only [shift, Nat.add_assoc] using heq)
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

end E138
