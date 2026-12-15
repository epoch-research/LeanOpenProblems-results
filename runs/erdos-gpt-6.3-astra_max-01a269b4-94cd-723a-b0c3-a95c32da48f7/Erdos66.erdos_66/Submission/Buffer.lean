import Submission.DesignBase

/-!
# Inserting a free digit

Cyclicize a design on `ZMod k × ZMod p × ZMod p` by inserting a middle digit
of radix `s` between the two digits of radix `p`. The middle digit is also
recorded in the new color.
-/

namespace Erdos66
open Finset

namespace Buffer
noncomputable section

abbrev Old (k p : ℕ) := ZMod k × ZMod p × ZMod p
abbrev Cyc (k p s : ℕ) := ZMod (k * (p * s * p))

variable {k p s : ℕ}

private lemma radix_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) :
    a + m * b < m * n := by
  calc
    _ < m + m * b := Nat.add_lt_add_right ha _
    _ = m * (b + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left m hb

private lemma radix_inj {a b c d m : ℕ} (ha : a < m) (hc : c < m)
    (h : a + m * b = c + m * d) : a = c ∧ b = d := by
  have hac := congrArg (· % m) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at hac
  subst c
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt ha) (Nat.add_left_cancel h)⟩

private def digits (x : Old k p) (f : Fin s) : ℕ :=
  x.2.1.val + p * f.val + p * s * x.2.2.val

private lemma digits_lt [NeZero p] (x : Old k p) (f : Fin s) :
    digits x f < p * s * p :=
  radix_lt (radix_lt x.2.1.val_lt f.isLt) x.2.2.val_lt

private def carry (x y : Old k p) : ℕ :=
  if p ≤ x.2.1.val + y.2.1.val then 1 else 0

private lemma carry_le (x y : Old k p) : carry x y ≤ 1 := by
  unfold carry
  split <;> decide

private lemma val_add_carry [NeZero p] (x y : Old k p) :
    x.2.1.val + y.2.1.val = (x.2.1 + y.2.1).val + p * carry x y := by
  unfold carry
  split
  · rename_i h
    simpa only [mul_one] using ZMod.val_add_val_of_le h
  · rename_i h
    simp only [ZMod.val_add_of_lt (not_le.mp h), mul_zero, add_zero]

private def shift (k p a : ℕ) : Old k p := (0, 0, a)

private lemma shift_zero : shift k p 0 = 0 := by simp [shift]

-- Reduction of the top digit modulo p does not change the packed number.
private lemma cast_high (p s z w : ℕ) :
    (↑(z + p * s * (w : ZMod p).val) : ZMod (p * s * p)) = ↑(z + p * s * w) := by
  rw [ZMod.val_natCast]
  conv_rhs =>
    rw [← Nat.mod_add_div w p, Nat.mul_add, ← Nat.mul_assoc (p * s) p,
      ← Nat.add_assoc, Nat.cast_add, Nat.cast_mul (p * s * p), ZMod.natCast_self, zero_mul, add_zero]

variable [NeZero k] [NeZero p] [NeZero s]

/-- The extra digit `f` is free; the first coordinate is handled by CRT. -/
def pack (hc : Nat.Coprime k (p * s * p)) : Old k p × Fin s ≃ Cyc k p s :=
  Equiv.ofBijective (fun z ↦ (ZMod.chineseRemainder hc).symm (z.1.1, ↑(digits z.1 z.2))) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨x, f⟩ ⟨y, h⟩ he
      obtain ⟨hi, hd⟩ : x.1 = y.1 ∧ (↑(digits x f) : ZMod (p * s * p)) = ↑(digits y h) :=
        Prod.mk.inj ((ZMod.chineseRemainder hc).symm.injective he)
      have hd' := congrArg ZMod.val hd
      rw [ZMod.val_natCast_of_lt (digits_lt x f), ZMod.val_natCast_of_lt (digits_lt y h)] at hd'
      obtain ⟨hl, hb⟩ := radix_inj (radix_lt x.2.1.val_lt f.isLt)
          (radix_lt y.2.1.val_lt h.isLt) hd'
      obtain ⟨ha, hf⟩ := radix_inj x.2.1.val_lt y.2.1.val_lt hl
      exact Prod.ext (Prod.ext hi (Prod.ext (ZMod.val_injective p ha) (ZMod.val_injective p hb)))
        (Fin.ext hf)
    · simp only [Old, Cyc, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      ring)

variable (hc : Nat.Coprime k (p * s * p))

private lemma crt_pack (x : Old k p) (f : Fin s) :
    ZMod.chineseRemainder hc (pack hc (x, f)) = (x.1, ↑(digits x f)) :=
  (ZMod.chineseRemainder hc).apply_symm_apply _

private lemma pack_add (x y : Old k p) (f h m : Fin s) (a : ℕ)
    (hm : f.val + h.val + carry x y = m.val + s * a) :
    pack hc (x, f) + pack hc (y, h) = pack hc (x + y + shift k p a, m) := by
  apply (ZMod.chineseRemainder hc).injective
  rw [map_add, crt_pack, crt_pack, crt_pack]
  refine Prod.ext (by simp [shift]) ?_
  have hlo : (x + y + shift k p a).2.1 = x.2.1 + y.2.1 := by simp [shift]
  have hhi : (x + y + shift k p a).2.2 = ↑(x.2.2.val + y.2.2.val + a) := by
    simp [shift]
  change (↑(digits x f) : ZMod (p * s * p)) + ↑(digits y h) = ↑(digits _ m)
  unfold digits
  rw [← Nat.cast_add, hlo, hhi, cast_high]
  congr 1
  calc
    _ = x.2.1.val + y.2.1.val + p * (f.val + h.val) + p * s * (x.2.2.val + y.2.2.val) := by ring
    _ = (x.2.1 + y.2.1).val + p * (f.val + h.val + carry x y) +
        p * s * (x.2.2.val + y.2.2.val) := by rw [val_add_carry]; ring
    _ = _ := by rw [hm]; ring

/-- The two possible carries from the free digit lead to two old targets. -/
private lemma pack_add_iff (x y z : Old k p) (f h m : Fin s) :
    pack hc (x, f) + pack hc (y, h) = pack hc (z, m) ↔
      (x + y = z ∧ f.val + h.val + carry x y = m.val) ∨
      (x + y = z - shift k p 1 ∧ f.val + h.val + carry x y = m.val + s) := by
  constructor
  · intro he
    by_cases hlt : f.val + h.val + carry x y < s
    · have ha := pack_add hc x y f h ⟨_, hlt⟩ 0 (by simp)
      obtain ⟨hx, hf⟩ := Prod.mk.inj ((pack hc).injective (ha.symm.trans he))
      exact Or.inl ⟨by simpa only [shift_zero, add_zero] using hx, congrArg Fin.val hf⟩
    · have hle : f.val + h.val + carry x y - s < s := by
        have := carry_le x y
        omega
      have ha := pack_add hc x y f h ⟨_, hle⟩ 1 (by simp only [mul_one]; omega)
      obtain ⟨hx, hf⟩ := Prod.mk.inj ((pack hc).injective (ha.symm.trans he))
      exact Or.inr ⟨eq_sub_iff_add_eq.mpr hx, by
        rw [← hf]
        exact (Nat.sub_add_cancel (not_lt.mp hlt)).symm⟩
  · rintro (⟨hx, hf⟩ | ⟨hx, hf⟩)
    · simpa only [shift_zero, add_zero, hx] using pack_add hc x y f h m 0 (by simp [hf])
    · rw [pack_add hc x y f h m 1 (by simpa only [mul_one] using hf), eq_sub_iff_add_eq.mp hx]

private def proj (w : Cyc k p s) : Old k p := ((pack hc).symm w).1
private def mid (w : Cyc k p s) : Fin s := ((pack hc).symm w).2

private lemma pack_proj (w : Cyc k p s) : pack hc (proj hc w, mid hc w) = w :=
  (pack hc).apply_symm_apply w

private lemma proj_pack (z : Old k p) (m : Fin s) : proj hc (pack hc (z, m)) = z := by
  simp [proj]

private lemma mid_pack (z : Old k p) (m : Fin s) : mid hc (pack hc (z, m)) = m := by
  simp [mid]

private lemma split_target (t w : Cyc k p s) :
    (proj hc w + proj hc (t - w) = proj hc t ∧
      (mid hc w).val + (mid hc (t - w)).val + carry (proj hc w) (proj hc (t - w)) =
        (mid hc t).val) ∨
    (proj hc w + proj hc (t - w) = proj hc t - shift k p 1 ∧
      (mid hc w).val + (mid hc (t - w)).val + carry (proj hc w) (proj hc (t - w)) =
        (mid hc t).val + s) := by
  rw [← pack_add_iff hc, pack_proj, pack_proj, pack_proj, add_sub_cancel]

private def lifted (S : Finset (Old k p)) : Finset (Cyc k p s) :=
  (S ×ˢ (univ : Finset (Fin s))).image (pack hc)

private def color (c : Old k p → ℕ) (w : Cyc k p s) : ℕ :=
  Nat.pair (c (proj hc w)) (mid hc w).val

variable {S : Finset (Old k p)} {c : Old k p → ℕ}

private lemma mem_lifted {w : Cyc k p s} : w ∈ lifted hc S ↔ proj hc w ∈ S := by
  constructor
  · intro hw
    obtain ⟨⟨x, f⟩, hx, rfl⟩ := mem_image.mp hw
    rw [proj_pack]
    exact (mem_product.mp hx).1
  · intro hw
    exact mem_image.mpr ⟨(proj hc w, mid hc w), mem_product.mpr ⟨hw, mem_univ _⟩, pack_proj hc w⟩

private lemma card_lifted : #(lifted hc S) = #S * s := by
  rw [lifted, card_image_of_injective _ (pack hc).injective, card_product, card_univ,
    Fintype.card_fin]

private lemma card_color : #((lifted hc S).image (color hc c)) ≤ #(S.image c) * s := by
  let A := S.image c ×ˢ (univ : Finset (Fin s))
  calc
    _ ≤ #(A.image fun q ↦ Nat.pair q.1 q.2.val) := by
      apply card_le_card
      intro i hi
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨(c (proj hc w), mid hc w),
        mem_product.mpr ⟨mem_image_of_mem c ((mem_lifted hc).mp hw), mem_univ _⟩, rfl⟩
    _ ≤ #A := card_image_le
    _ = _ := by rw [card_product, card_univ, Fintype.card_fin]

private lemma proj_rep {w t : Cyc k p s} (hw : w ∈ reps (lifted hc S) t) :
    proj hc w ∈ reps S (proj hc w + proj hc (t - w)) := by
  rw [mem_reps, add_sub_cancel_left]
  simpa only [mem_reps, mem_lifted] using hw

private lemma rep_of_add {x y : Old k p} {f h : Fin s} {t : Cyc k p s}
    (hx : x ∈ S) (hy : y ∈ S) (he : pack hc (x, f) + pack hc (y, h) = t) :
    pack hc (x, f) ∈ reps (lifted hc S) t := by
  rw [mem_reps, ← he, add_sub_cancel_left]
  simpa only [mem_lifted, proj_pack] using And.intro hx hy

/-- For each old representation of the first target, every digit strictly
below `m` works. For the second target, every digit strictly above `m` works. -/
private lemma reps_lower (z : Old k p) (m : Fin s) :
    #(reps S z) * m.val + #(reps S (z - shift k p 1)) * (s - 1 - m.val) ≤
      #(reps (lifted hc S) (pack hc (z, m))) := by
  let A := reps S z ×ˢ Iio m
  let B := reps S (z - shift k p 1) ×ˢ Ioi m
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro q ha hb
    exact lt_asymm (mem_Iio.mp (mem_product.mp ha).2) (mem_Ioi.mp (mem_product.mp hb).2)
  calc
    _ = #(A ∪ B) := by
      rw [card_union_of_disjoint hd, card_product, card_product, Fin.card_Iio, Fin.card_Ioi]
    _ ≤ _ := by
      refine card_le_card_of_injOn (pack hc) ?_ (pack hc).injective.injOn
      rintro ⟨x, f⟩ h
      rcases mem_union.mp h with ha | hb
      · obtain ⟨hx, hf⟩ := mem_product.mp ha
        obtain ⟨hx, hy⟩ := mem_reps.mp hx
        have hfm : f.val < m.val := Fin.lt_def.mp (mem_Iio.mp hf)
        have hle := carry_le x (z - x)
        have hlt : m.val - f.val - carry x (z - x) < s := by omega
        refine rep_of_add hc (h := ⟨_, hlt⟩) hx hy ?_
        rw [pack_add_iff]
        exact Or.inl ⟨add_sub_cancel _ _, by dsimp; omega⟩
      · obtain ⟨hx, hf⟩ := mem_product.mp hb
        obtain ⟨hx, hy⟩ := mem_reps.mp hx
        have hfm : m.val < f.val := Fin.lt_def.mp (mem_Ioi.mp hf)
        have hle := carry_le x (z - shift k p 1 - x)
        have hlt : m.val + s - f.val - carry x (z - shift k p 1 - x) < s := by omega
        refine rep_of_add hc (h := ⟨_, hlt⟩) hx hy ?_
        rw [pack_add_iff]
        exact Or.inr ⟨add_sub_cancel _ _, by dsimp; omega⟩

/-- Conversely, only the shared endpoint `m` can fall outside the strict
intervals used for the lower bound. -/
private lemma reps_upper (z : Old k p) (m : Fin s) :
    #(reps (lifted hc S) (pack hc (z, m))) ≤
      #(reps S z) * (m.val + 1) + #(reps S (z - shift k p 1)) * (s - m.val) := by
  let A := reps S z ×ˢ Iic m
  let B := reps S (z - shift k p 1) ×ˢ Ici m
  calc
    _ ≤ #(A ∪ B) := by
      refine card_le_card_of_injOn (pack hc).symm ?_ (pack hc).symm.injective.injOn
      intro w hw
      have hp := proj_rep hc hw
      have hs := split_target hc (pack hc (z, m)) w
      simp only [proj_pack, mid_pack] at hs
      have hle := carry_le (proj hc w) (proj hc (pack hc (z, m) - w))
      rcases hs with ⟨hz, hm⟩ | ⟨hz, hm⟩
      · rw [hz] at hp
        have hfm : mid hc w ≤ m := by rw [Fin.le_def]; omega
        exact mem_union.mpr (.inl (mem_product.mpr ⟨hp, mem_Iic.mpr hfm⟩))
      · rw [hz] at hp
        have hfm : m ≤ mid hc w := by rw [Fin.le_def]; omega
        exact mem_union.mpr (.inr (mem_product.mpr ⟨hp, mem_Ici.mpr hfm⟩))
    _ ≤ #A + #B := card_union_le _ _
    _ = _ := by rw [card_product, card_product, Fin.card_Iic, Fin.card_Ici]

variable {g e b : ℕ}

private lemma lifted_lo (hr : Regular S c g e b) (t : Cyc k p s) :
    g * s ≤ #(reps (lifted hc S) t) + (e * s + g + e) := by
  obtain ⟨⟨z, m⟩, rfl⟩ := (pack hc).surjective t
  let y := z - shift k p 1
  let n := s - 1 - m.val
  have hsum : m.val + n + 1 = s := by dsimp [n]; omega
  calc
    g * s = g * (m.val + n + 1) := congrArg (g * ·) hsum.symm
    _ = g * m.val + g * n + g := by ring
    _ ≤ (#(reps S z) + e) * m.val + (#(reps S y) + e) * n + g :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (hr.lo z))
        (Nat.mul_le_mul_right _ (hr.lo y))) _
    _ = (#(reps S z) * m.val + #(reps S y) * n) + e * (m.val + n) + g := by ring
    _ ≤ #(reps (lifted hc S) (pack hc (z, m))) + e * s + g :=
      Nat.add_le_add_right (Nat.add_le_add (reps_lower hc z m) (Nat.mul_le_mul_left e (by omega))) _
    _ ≤ _ := by omega

private lemma lifted_hi (hr : Regular S c g e b) (t : Cyc k p s) :
    #(reps (lifted hc S) t) ≤ g * s + (e * s + g + e) := by
  obtain ⟨⟨z, m⟩, rfl⟩ := (pack hc).surjective t
  calc
    _ ≤ _ := reps_upper hc z m
    _ ≤ (g + e) * (m.val + 1) + (g + e) * (s - m.val) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (hr.hi _)) (Nat.mul_le_mul_right _ (hr.hi _))
    _ = (g + e) * (s + 1) := by rw [← Nat.mul_add, show m.val + 1 + (s - m.val) = s + 1 by omega]
    _ = _ := by ring

/-- For coincident pairs of colors, the two middle digits are the same.
Changing the low carry by at most one cannot switch the high carry when `s ≥ 2`. -/
private lemma proj_add_eq (hs : 2 ≤ s) {t u w : Cyc k p s}
    (h₁ : color hc c u = color hc c w) (h₂ : color hc c (t - u) = color hc c (t - w)) :
    proj hc u + proj hc (t - u) = proj hc w + proj hc (t - w) := by
  have hm₁ := (Nat.pair_eq_pair.mp h₁).2
  have hm₂ := (Nat.pair_eq_pair.mp h₂).2
  have hu := carry_le (proj hc u) (proj hc (t - u))
  have hw := carry_le (proj hc w) (proj hc (t - w))
  rcases split_target hc t u with ⟨heu, hfu⟩ | ⟨heu, hfu⟩ <;>
    rcases split_target hc t w with ⟨hew, hfw⟩ | ⟨hew, hfw⟩
  · exact heu.trans hew.symm
  · omega
  · omega
  · exact heu.trans hew.symm

private lemma proj_inj {u w : Cyc k p s} (hl : color hc c u = color hc c w)
    (he : proj hc u = proj hc w) : u = w :=
  (pack hc).symm.injective (Prod.ext he (Fin.ext (Nat.pair_eq_pair.mp hl).2))

private lemma proj_fiber (hs : 2 ≤ s) {t u w : Cyc k p s} (hu : u ∈ reps (lifted hc S) t)
    (h₁ : color hc c u = color hc c w) (h₂ : color hc c (t - u) = color hc c (t - w)) :
    proj hc u ∈ fiber S c (proj hc w + proj hc (t - w))
      (c (proj hc w)) (c (proj hc (t - w))) := by
  rw [mem_fiber, ← proj_add_eq hc hs h₁ h₂, add_sub_cancel_left]
  exact ⟨proj_rep hc hu, (Nat.pair_eq_pair.mp h₁).1, (Nat.pair_eq_pair.mp h₂).1⟩

private lemma proj_bad (hs : 2 ≤ s) {w t : Cyc k p s}
    (hw : w ∈ bad (lifted hc S) (color hc c) t) :
    proj hc w ∈ bad S c (proj hc w + proj hc (t - w)) := by
  obtain ⟨hrep, u, hu, hne, h₁, h₂⟩ := mem_bad.mp hw
  obtain ⟨hu', hu₁, hu₂⟩ := mem_fiber.mp (proj_fiber hc hs hu h₁ h₂)
  refine mem_bad.mpr ⟨proj_rep hc hrep, proj hc u, hu', mt (proj_inj hc h₁) hne, hu₁, ?_⟩
  rw [add_sub_cancel_left]
  exact hu₂

private lemma lifted_exc (hs : 2 ≤ s) (hr : Regular S c g e b) (t : Cyc k p s) :
    #(bad (lifted hc S) (color hc c) t) ≤ 2 * s * b := by
  let A := bad S c (proj hc t)
  let B := bad S c (proj hc t - shift k p 1)
  calc
    _ ≤ #((A ∪ B) ×ˢ (univ : Finset (Fin s))) := by
      refine card_le_card_of_injOn (pack hc).symm ?_ (pack hc).symm.injective.injOn
      intro w hw
      refine mem_product.mpr ⟨mem_union.mpr ?_, mem_univ _⟩
      have hp := proj_bad hc hs hw
      rcases split_target hc t w with ⟨he, _⟩ | ⟨he, _⟩
      · rw [he] at hp
        exact Or.inl hp
      · rw [he] at hp
        exact Or.inr hp
    _ = #(A ∪ B) * s := by rw [card_product, card_univ, Fintype.card_fin]
    _ ≤ (b + b) * s := Nat.mul_le_mul_right _
      ((card_union_le A B).trans (Nat.add_le_add (hr.exc _) (hr.exc _)))
    _ = _ := by ring

private lemma lifted_mult (hs : 2 ≤ s) (hr : Regular S c g e b)
    (t : Cyc k p s) (i j : ℕ) : #(fiber (lifted hc S) (color hc c) t i j) ≤ 2 := by
  by_cases hn : (fiber (lifted hc S) (color hc c) t i j).Nonempty
  · obtain ⟨w, hw⟩ := hn
    obtain ⟨_, hw₁, hw₂⟩ := mem_fiber.mp hw
    refine le_trans ?_ (hr.mult (proj hc w + proj hc (t - w))
      (c (proj hc w)) (c (proj hc (t - w))))
    refine card_le_card_of_injOn (proj hc) ?_ ?_
    · intro u hu
      obtain ⟨hu', hu₁, hu₂⟩ := mem_fiber.mp hu
      exact proj_fiber hc hs hu' (hu₁.trans hw₁.symm) (hu₂.trans hw₂.symm)
    · intro u hu v hv he
      exact proj_inj hc ((mem_fiber.mp hu).2.1.trans (mem_fiber.mp hv).2.1.symm) he
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _

end
end Buffer

open Buffer in
/-- Convert a regular product design to a cyclic design by a buffer of size `s`. -/
theorem cyclic_buffer {k p s : ℕ} [NeZero k] [NeZero p] (hs : 2 ≤ s)
    (hc : Nat.Coprime k (p * s * p)) {S : Finset (ZMod k × ZMod p × ZMod p)}
    {c : ZMod k × ZMod p × ZMod p → ℕ} {g e b : ℕ} (hr : Regular S c g e b) :
    ∃ (T : Finset (ZMod (k * (p * s * p)))) (l : ZMod (k * (p * s * p)) → ℕ),
      T.card = S.card * s ∧ (T.image l).card ≤ (S.image c).card * s ∧
        Regular T l (g * s) (e * s + g + e) (2 * s * b) := by
  let _ : NeZero s := NeZero.of_pos (by omega)
  exact ⟨lifted hc S, color hc c, card_lifted hc, card_color hc,
    lifted_lo hc hr, lifted_hi hc hr, lifted_exc hc hs hr, lifted_mult hc hs hr⟩

end Erdos66
