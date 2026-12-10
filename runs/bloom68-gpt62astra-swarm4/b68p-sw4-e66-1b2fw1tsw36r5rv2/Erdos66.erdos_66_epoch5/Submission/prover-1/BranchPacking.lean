import FormalConjecturesUtil

/-! # Finite box packing and avoidance of multiplicative dilates -/

namespace Erdos66.Branch

/-- Two integers in the same bin of width `t` differ by at most `t - 1`. -/
private theorem close_of_eq_bin {p t : ℕ} {x y : ℤ} (ht : 0 < t)
    (hx : x.natAbs ≤ p) (hy : y.natAbs ≤ p)
    (he : (x + (p : ℤ)).toNat / t = (y + (p : ℤ)).toNat / t) :
    (x - y).natAbs ≤ t - 1 := by
  have h₁ := Nat.mod_add_div (x + (p : ℤ)).toNat t
  have h₂ := Nat.mod_add_div (y + (p : ℤ)).toNat t
  rw [he] at h₁
  have hxmod := Nat.mod_lt (x + (p : ℤ)).toNat ht
  have hymod := Nat.mod_lt (y + (p : ℤ)).toNat ht
  omega

/-- A set of covectors in `[-p,p]^b` satisfying the given separation estimate
satisfies `S.card * r ≤ K * p` with `K` depending only on `b` and `C`. -/
theorem box_packing {b : ℕ} (hb : 0 < b) (C : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ {p r : ℕ}, 0 < r → r ≤ p → ∀ (S : Finset (Fin b → ℤ)),
      (∀ h ∈ S, ∀ i, (h i).natAbs ≤ p) →
      (∀ h ∈ S, ∀ h' ∈ S, h ≠ h' → ∀ t : ℕ, (∀ i, (h i - h' i).natAbs ≤ t) →
        p ^ (b - 1) * r ≤ C * t ^ b) → S.card * r ≤ K * p := by
  classical
  refine ⟨(C + 1) * 3 ^ b, by positivity, ?_⟩
  intro p r hr hrp S hbox hsep
  have hp : 0 < p := hr.trans_le hrp
  have hpow : p ^ (b - 1) * p = p ^ b := by rw [← pow_succ, Nat.sub_add_cancel hb]
  -- Take the least bin width for which even the enlarged constant meets the threshold.
  have htest : p ^ (b - 1) * r ≤ (C + 1) * p ^ b := calc
    p ^ (b - 1) * r ≤ p ^ (b - 1) * p := Nat.mul_le_mul_left _ hrp
    _ = p ^ b := hpow
    _ ≤ (C + 1) * p ^ b := Nat.le_mul_of_pos_left _ (Nat.succ_pos C)
  have hex : ∃ t : ℕ, p ^ (b - 1) * r ≤ (C + 1) * t ^ b := ⟨p, htest⟩
  let t := Nat.find hex
  have htgood : p ^ (b - 1) * r ≤ (C + 1) * t ^ b := Nat.find_spec hex
  have htp : t ≤ p := Nat.find_min' hex htest
  have ht : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, zero_pow hb.ne', mul_zero] at htgood
    exact (Nat.not_le_of_gt (Nat.mul_pos (pow_pos hp _) hr)) htgood
  let L := 2 * p / t + 1
  let bin (x : S) (i : Fin b) : Fin L :=
    ⟨(x.val i + (p : ℤ)).toNat / t, by
      have hx := hbox x x.property i
      have hshift : (x.val i + (p : ℤ)).toNat ≤ 2 * p := by omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hshift)⟩
  have hinj : Function.Injective bin := by
    intro x y he
    apply Subtype.ext
    by_contra hne
    have hclose (i : Fin b) : (x.val i - y.val i).natAbs ≤ t - 1 :=
      close_of_eq_bin ht (hbox x x.property i) (hbox y y.property i)
        (congrArg Fin.val (congrFun he i))
    have hs := hsep x x.property y y.property hne (t - 1) hclose
    exact (Nat.find_min hex (show t - 1 < t by omega))
      (hs.trans (Nat.mul_le_mul_right _ (Nat.le_succ C)))
  have hcard : S.card ≤ L ^ b := by
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective bin hinj
  -- The bins may overhang the interval on the right, but by at most one width.
  have hside : L * t ≤ 3 * p := calc
    L * t = (2 * p / t) * t + t := Nat.succ_mul _ _
    _ ≤ 2 * p + p := Nat.add_le_add (Nat.div_mul_le_self ..) htp
    _ = 3 * p := by omega
  have hvol : S.card * t ^ b ≤ (3 * p) ^ b := calc
    S.card * t ^ b ≤ L ^ b * t ^ b := Nat.mul_le_mul_right _ hcard
    _ = (L * t) ^ b := (mul_pow ..).symm
    _ ≤ (3 * p) ^ b := Nat.pow_le_pow_left hside b
  refine Nat.le_of_mul_le_mul_left (c := p ^ (b - 1)) ?_ (pow_pos hp _)
  calc
    p ^ (b - 1) * (S.card * r) = S.card * (p ^ (b - 1) * r) := by ac_rfl
    _ ≤ S.card * ((C + 1) * t ^ b) := Nat.mul_le_mul_left _ htgood
    _ = (C + 1) * (S.card * t ^ b) := by ac_rfl
    _ ≤ (C + 1) * (3 * p) ^ b := Nat.mul_le_mul_left _ hvol
    _ = p ^ (b - 1) * ((C + 1) * 3 ^ b * p) := by rw [mul_pow, ← hpow]; ac_rfl

/-- If the union bound for the multiplicative dilates of `S^d` is less than
`p^d`, there is a row that no nonzero scalar sends into `S^d`. -/
theorem avoiding_multipliers {p d : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    (h : p * S.card ^ d < p ^ d) :
    ∃ a : Fin d → ZMod p, ∀ z : ZMod p, z ≠ 0 → ∃ j, a j * z ∉ S := by
  classical
  let row (w : ZMod p × (Fin d → S)) : Fin d → ZMod p := fun j ↦ (w.2 j : ZMod p) / w.1
  by_contra! hbad
  have hsurj : Function.Surjective row := by
    intro a
    obtain ⟨z, hz, hall⟩ := hbad a
    refine ⟨(z, fun j ↦ ⟨a j * z, hall j⟩), ?_⟩
    funext j
    exact mul_div_cancel_right₀ _ hz
  apply h.not_ge
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    using Fintype.card_le_of_surjective row hsurj

end Erdos66.Branch
