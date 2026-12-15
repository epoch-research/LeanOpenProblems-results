import Submission.Code
import Submission.Section

/-! # A bounded dictionary of carries for the common digits -/

namespace Erdos66.Book
open Finset

-- Addition of two CRT representatives can produce just one carry.
private lemma atom_carry (B : Book) {j i : ℕ} (hi : i < j) (n x : ℤ) :
    ∃ c ∈ Icc (0:ℤ) 1,
      B.atom j i x + B.atom j i (n-x) - B.atom j i n = B.base j * c := by
  have hd : (B.base j : ℤ) ∣ B.atom j i x + B.atom j i (n-x) - B.atom j i n := by
    rw [base, moduli, Nat.cast_prod]
    refine prod_dvd_of_coprime ?_ ?_
    · intro l _ m _ h
      exact ((Nat.coprime_primes (B.prime l) (B.prime m)).mpr (B.inj.ne h)).isCoprime
    intro l hl
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_add]
    simp only [B.atom_mod j i l hi (mem_range.mp hl)]
    split <;> simp
  obtain ⟨c, hc⟩ := hd
  have hx := B.atom_range hi x
  have hy := B.atom_range hi (n-x)
  have hn := B.atom_range hi n
  have hp : 0 < (B.base j : ℤ) := Nat.cast_pos.mpr (B.base_pos j)
  have hlo : -1 < c := (mul_lt_mul_iff_of_pos_left hp).mp (by rw [← hc, mul_neg_one]; omega)
  have hhi : c < 2 := (mul_lt_mul_iff_of_pos_left hp).mp (by rw [← hc, mul_two]; omega)
  exact ⟨c, mem_Icc.mpr (by omega), hc⟩

/-- At a change of modulus the old section already uses the next representative. -/
theorem part_cross {B : Book} {q : Params} {a b : ℕ} (h : B.Adjacent q a b)
    (hc : B.hi b ≠ B.hi a) {i : ℕ} (hi : i < B.hi a) (x : ℤ) :
    B.part a i x = B.atom (B.hi b) i x := by
  have hb : B.hi b = B.hi a + 1 := by
    have hu := h.hi
    have hr := h.right
    omega
  rw [hb, (B.jump_spec hi x).1]
  simp [part, P, chop, (h.win.cross h.short hc).1]

private lemma delta_cross {B : Book} {q : Params} {a b : ℕ} (h : B.Adjacent q a b)
    (hc : B.hi b ≠ B.hi a) {i : ℕ} (hi : i < B.hi a) (n x : ℤ) :
    ∃ c ∈ Icc (0:ℤ) 1, B.delta a b i n x = B.P b * c := by
  have hi' := hi.trans_le h.hi
  have hd : (B.D (B.hi b) : ℤ) ≤ 2 ^ B.bits b := by
    exact_mod_cast (h.win.cross h.short hc).2
  have hp (y : ℤ) : B.part b i y = B.atom (B.hi b) i y := by
    obtain ⟨_, hj, hj'⟩ := B.jump_spec hi' y
    simp [part, chop, Int.ediv_eq_zero_of_lt hj (hj'.trans_le hd)]
  rw [delta, part_cross h hc hi, hp, hp]
  exact B.atom_carry hi' n x

-- The jump difference is determined by the carries at two consecutive bases.
private lemma jump_carry (B : Book) {j i : ℕ} (hi : i < j) (n x : ℤ) {c : ℤ}
    (hc : B.atom j i x + B.atom j i (n-x) - B.atom j i n = B.base j * c) :
    ∃ d ∈ Icc (0:ℤ) 1,
      c + B.jump j i x + B.jump j i (n-x) - B.jump j i n = B.D j * d := by
  obtain ⟨d, hd, he⟩ := B.atom_carry (Nat.lt_succ_of_lt hi) n x
  have hb : (B.base (j+1) : ℤ) = (B.base j : ℤ) * B.D j := by
    simp only [base, moduli, prod_range_succ, Nat.cast_mul]
  rw [(B.jump_spec hi x).1, (B.jump_spec hi (n-x)).1, (B.jump_spec hi n).1, hb] at he
  refine ⟨d, hd, ?_⟩
  have hp : 0 < (B.base j : ℤ) := Nat.cast_pos.mpr (B.base_pos j)
  apply mul_left_cancel₀ hp.ne'
  linear_combination he - hc

private lemma chop_error (t : ℕ) (x : ℤ) : 0 ≤ x - chop t x ∧ x - chop t x < 2^t := by
  have hp : (0:ℤ) < 2^t := by positivity
  rw [chop, ← Int.emod_def]
  exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩

-- All four rounded terms are multiples of the finer step. In units of this
-- step, the error is bounded in terms of the difference of precisions alone.
private lemma chop_carry {s t r : ℕ} (ht : t ≤ s) (hs : s ≤ t + r)
    {c x y z d : ℤ} (hc : c ∈ Icc 0 1) (he : c + x + y - z = d) :
    ∃ k ∈ Icc (-(2^r + 2 : ℤ)) (2^r + 2),
      chop s x + chop t y - chop t z = 2^t * k + chop t d := by
  have hmx : (2:ℤ)^t ∣ chop s x := dvd_mul_of_dvd_left (pow_dvd_pow _ ht) _
  have hm (u : ℤ) : (2:ℤ)^t ∣ chop t u := dvd_mul_right _ _
  obtain ⟨k, hk⟩ := dvd_sub (dvd_sub (dvd_add hmx (hm y)) (hm z)) (hm d)
  refine ⟨k, ?_, sub_eq_iff_eq_add.mp hk⟩
  have hp : (0:ℤ) < 2^t := by positivity
  have hu : (2:ℤ)^s ≤ 2^t * 2^r := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hs
  have hx := chop_error s x
  have hy := chop_error t y
  have hz := chop_error t z
  have hd := chop_error t d
  obtain ⟨hc₀, hc₁⟩ := mem_Icc.mp hc
  apply mem_Icc.mpr
  constructor <;> apply (mul_le_mul_iff_of_pos_left hp).mp <;>
    simp only [← hk, mul_neg, mul_add, mul_two] <;> omega

/-- One dictionary of bounded size suffices for all common digits of a pair. -/
theorem delta_values (q : Params) :
    ∃ K : ℕ, ∀ {B : Book} {a b : ℕ}, B.Adjacent q a b →
      ∃ V : Finset ℤ, V.card ≤ K ∧
        ∀ i ∈ B.common a b, ∀ n x : ℤ, B.delta a b i n x ∈ V := by
  let C := Icc (0:ℤ) 1
  let M : ℤ := 2^(4*q.R+1) + 2
  let S := C ×ˢ C ×ˢ Icc (-M) M
  refine ⟨max S.card C.card, ?_⟩
  intro B a b h
  by_cases hh : B.hi b = B.hi a
  · let f (p : ℤ × ℤ × ℤ) : ℤ := B.P a *
      (p.1 + 2^B.bits b * p.2.2 + chop (B.bits b) (B.D (B.hi a) * p.2.1))
    refine ⟨S.image f, card_image_le.trans (le_max_left _ _), ?_⟩
    intro i hi n x
    have hi' : i < B.hi a := (mem_Ico.mp hi).2
    obtain ⟨c, hc, he⟩ := B.atom_carry hi' n x
    obtain ⟨d, hd, hj⟩ := B.jump_carry hi' n x he
    obtain ⟨ht, hs⟩ := h.win.step hh
    have hs' : B.bits a ≤ B.bits b + (4*q.R+1) := by
      have := h.dist
      omega
    obtain ⟨k, hk, hk'⟩ := chop_carry ht hs' hc hj
    refine mem_image.mpr ⟨(c,d,k), mem_product.mpr ⟨hc, mem_product.mpr ⟨hd, hk⟩⟩, ?_⟩
    symm
    simp only [f, delta, part, P, hh]
    linear_combination he + (B.base (B.hi a) : ℤ) * hk'
  · refine ⟨C.image (fun c ↦ (B.P b : ℤ) * c), card_image_le.trans (le_max_right _ _), ?_⟩
    intro i hi n x
    obtain ⟨c, hc, he⟩ := delta_cross h hh (mem_Ico.mp hi).2 n x
    exact mem_image.mpr ⟨c, hc, he.symm⟩

end Erdos66.Book
