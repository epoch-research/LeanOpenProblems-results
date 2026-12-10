import Submission.E773.Base

/-! # The signed ternary lattice of the square-trade chart

For distinct odd primes `m,n`, the image of `(L1,L3,L4)` is exactly its
integer relation plane intersected with the common-parity lattice. The
arguments below use just coprimality and oddness, and keep the difference
of squares signed (in particular, no ordering of the primes is needed).
-/

noncomputable section

namespace E773.TernaryLattice
open Finset

/-- The unscaled ternary relation; all the arithmetic is in `ℤ`. -/
def Relation (m n : ℕ) (a b c : ℤ) : Prop :=
  2 * (m : ℤ) * n * a - ((m : ℤ) ^ 2 + (n : ℤ) ^ 2) * b -
    ((m : ℤ) ^ 2 - (n : ℤ) ^ 2) * c = 0

/-- Equality of the three residue classes modulo two, including for negative inputs. -/
def SameParity (a b c : ℤ) : Prop := a % 2 = b % 2 ∧ a % 2 = c % 2

instance (m n : ℕ) (a b c : ℤ) : Decidable (Relation m n a b c) := by
  unfold Relation; infer_instance

instance (a b c : ℤ) : Decidable (SameParity a b c) := by
  unfold SameParity; infer_instance

/-- Every lattice point lies on the stated plane, for arbitrary coefficients. -/
theorem relation_forms (m n : ℕ) (x y : ℤ) :
    Relation m n (L1 m n x y) (L3 m n x y) (L4 m n x y) := by
  unfold Relation L1 L3 L4
  ring

/-- All three forms have the same parity for odd coefficients. -/
theorem sameParity_forms {m n : ℕ} (hom : Odd m) (hon : Odd n) (x y : ℤ) :
    SameParity (L1 m n x y) (L3 m n x y) (L4 m n x y) := by
  obtain ⟨u, hu⟩ := hom
  obtain ⟨v, hv⟩ := hon
  have hm : (m : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
  have hn : (n : ℤ) = 2 * (v : ℤ) + 1 := by exact_mod_cast hv
  constructor
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨((v : ℤ) - u) * x + ((u : ℤ) - v) * y, ?_⟩
    unfold L1 L3; rw [hm, hn]; ring
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨((v : ℤ) - u) * x - ((u : ℤ) + v + 1) * y, ?_⟩
    unfold L1 L4; rw [hm, hn]; ring

/-- Primitivity of the relation: reducing at `n` and `m` and cancelling
`m²` and `n²`, respectively. This does not use parity. -/
theorem primitive_dvd {m n : ℕ} {a b c : ℤ} (hmn : m.Coprime n)
    (h : Relation m n a b c) : (n : ℤ) ∣ b + c ∧ (m : ℤ) ∣ b - c := by
  unfold Relation at h
  constructor
  · apply hmn.isCoprime.symm.pow_right.dvd_of_dvd_mul_left (y := (m : ℤ) ^ 2)
    refine ⟨2 * (m : ℤ) * a - n * (b - c), ?_⟩
    linear_combination -h
  · apply hmn.isCoprime.pow_right.dvd_of_dvd_mul_left (y := (n : ℤ) ^ 2)
    refine ⟨2 * (n : ℤ) * a - m * (b + c), ?_⟩
    linear_combination -h

/-- The two divisions defining the inverse have zero remainder. -/
theorem inverse_dvd {m n : ℕ} {a b c : ℤ} (hmn : m.Coprime n)
    (hom : Odd m) (hon : Odd n) (hp : SameParity a b c) (hr : Relation m n a b c) :
    2 * (n : ℤ) ∣ b + c ∧ 2 * (m : ℤ) ∣ b - c := by
  obtain ⟨hn, hm⟩ := primitive_dvd hmn hr
  have hd : (2 : ℤ) ∣ b - c := Int.modEq_iff_dvd.mp (hp.2.symm.trans hp.1)
  have hs : (2 : ℤ) ∣ b + c := by
    obtain ⟨k, hk⟩ := hd
    exact ⟨k + c, by linarith⟩
  have h2m : IsCoprime (2 : ℤ) m := hom.coprime_two_left.isCoprime
  have h2n : IsCoprime (2 : ℤ) n := hon.coprime_two_left.isCoprime
  exact ⟨h2n.mul_dvd hs hn, h2m.mul_dvd hd hm⟩

/-- The two inverse formulas already follow from the last two coordinates alone. -/
theorem inverse_coords {m n : ℕ} {b c x y : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hb : b = L3 m n x y) (hc : c = L4 m n x y) :
    x = (b + c) / (2 * (n : ℤ)) ∧ y = (b - c) / (2 * (m : ℤ)) := by
  rw [hb, hc]
  unfold L3 L4
  constructor
  · apply Int.eq_ediv_of_mul_eq_left (mul_ne_zero (by decide) (Int.natCast_ne_zero.mpr hn))
    ring
  · apply Int.eq_ediv_of_mul_eq_left (mul_ne_zero (by decide) (Int.natCast_ne_zero.mpr hm))
    ring

/-- Exact integral image for arbitrary coprime odd coefficients. -/
theorem exists_iff_of_coprime {m n : ℕ} {a b c : ℤ} (hmn : m.Coprime n)
    (hom : Odd m) (hon : Odd n) :
    (∃ x y : ℤ, a = L1 m n x y ∧ b = L3 m n x y ∧ c = L4 m n x y) ↔
      SameParity a b c ∧ Relation m n a b c := by
  constructor
  · rintro ⟨x, y, rfl, rfl, rfl⟩
    exact ⟨sameParity_forms hom hon x y, relation_forms m n x y⟩
  · rintro ⟨hp, hr⟩
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := inverse_dvd hmn hom hon hp hr
    have hb : b = L3 m n x y := by unfold L3; linarith only [hx, hy]
    have hc : c = L4 m n x y := by unfold L4; linarith only [hx, hy]
    refine ⟨x, y, ?_, hb, hc⟩
    have hm : (m : ℤ) ≠ 0 := by have := Nat.odd_iff.mp hom; omega
    have hn : (n : ℤ) ≠ 0 := by have := Nat.odd_iff.mp hon; omega
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by decide : (2 : ℤ) ≠ 0) hm) hn)
    rw [hb, hc] at hr
    unfold Relation L3 L4 at hr
    unfold L1
    linear_combination hr

/-- Exact integral image for distinct odd primes. -/
theorem exists_iff {m n : ℕ} {a b c : ℤ} (hm : m.Prime) (hn : n.Prime)
    (hmn : m ≠ n) (hom : Odd m) (hon : Odd n) :
    (∃ x y : ℤ, a = L1 m n x y ∧ b = L3 m n x y ∧ c = L4 m n x y) ↔
      SameParity a b c ∧ Relation m n a b c :=
  exists_iff_of_coprime ((Nat.coprime_primes hm hn).mpr hmn) hom hon

/-- The image criterion with a unique lattice point, not just a preimage. -/
theorem existsUnique_iff {m n : ℕ} {a b c : ℤ} (hm : m.Prime) (hn : n.Prime)
    (hmn : m ≠ n) (hom : Odd m) (hon : Odd n) :
    (∃! p : ℤ × ℤ, a = L1 m n p.1 p.2 ∧ b = L3 m n p.1 p.2 ∧ c = L4 m n p.1 p.2) ↔
      SameParity a b c ∧ Relation m n a b c := by
  constructor
  · rintro ⟨⟨x,y⟩, h, _⟩
    exact (exists_iff hm hn hmn hom hon).mp ⟨x, y, h⟩
  · intro h
    obtain ⟨x, y, ha, hb, hc⟩ := (exists_iff hm hn hmn hom hon).mpr h
    refine ⟨(x, y), ⟨ha, hb, hc⟩, ?_⟩
    rintro ⟨u,v⟩ ⟨_, hub, hvc⟩
    have h₁ := inverse_coords hm.ne_zero hn.ne_zero hub hvc
    have h₂ := inverse_coords hm.ne_zero hn.ne_zero hb hc
    exact Prod.ext (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm)

/-- A wave restricted to a single parity class. -/
def parityPart (r : Fin 2) (f : Wave) : Wave := fun z ↦
  if z % 2 = (r.val : ℤ) then f z else 0

/-- Restriction to a parity class preserves support. -/
theorem parityPart_supported {Y : ℕ} {f : Wave} (r : Fin 2) (hf : Supported Y f) :
    Supported Y (parityPart r f) := by
  intro z hz
  simp [parityPart, hf z hz]

/-- The common-parity filter is the sum of the two disjoint products of parity parts. -/
theorem parity_filter (F H K : Wave) (a b c : ℤ) :
    (if SameParity a b c then F a * H b * K c else 0) =
      ∑ r : Fin 2, parityPart r F a * parityPart r H b * parityPart r K c := by
  rw [Fin.sum_univ_two]
  have h (i : ℤ) : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases h a with ha | ha <;> rcases h b with hb | hb <;> rcases h c with hc | hc <;>
    simp [SameParity, parityPart, ha, hb, hc]

/-- The coordinate map, with roots in the order `L1,L3,L4`. -/
def chart (m n : ℕ) (p : ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (L1 m n p.1 p.2, L3 m n p.1 p.2, L4 m n p.1 p.2)

/-- The inverse formula; it is an actual inverse on the common-parity relation plane. -/
def unchart (m n : ℕ) (q : ℤ × ℤ × ℤ) : ℤ × ℤ :=
  ((q.2.1 + q.2.2) / (2 * (n : ℤ)), (q.2.1 - q.2.2) / (2 * (m : ℤ)))

theorem unchart_chart {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Function.LeftInverse (unchart m n) (chart m n) := by
  intro p
  obtain ⟨hx, hy⟩ := inverse_coords hm hn (x := p.1) (y := p.2) rfl rfl
  exact Prod.ext hx.symm hy.symm

theorem chart_unchart {m n : ℕ} {a b c : ℤ} (hm : m.Prime) (hn : n.Prime)
    (hmn : m ≠ n) (hom : Odd m) (hon : Odd n)
    (hp : SameParity a b c) (hr : Relation m n a b c) :
    chart m n (unchart m n (a,b,c)) = (a,b,c) := by
  obtain ⟨x,y,rfl,rfl,rfl⟩ := (exists_iff hm hn hmn hom hon).mpr ⟨hp,hr⟩
  exact congrArg (chart m n) (unchart_chart hm.ne_zero hn.ne_zero (x,y))

/-- Bounds on the inverse parameters. Of the three forms only `L3` and `L4`
need be in the root box. The scale assumptions are just `Y ≤ 2*m, 2*n`. -/
theorem params_abs_le {Y m n : ℕ} {x y : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hmY : Y ≤ 2 * m) (hnY : Y ≤ 2 * n)
    (hb : L3 m n x y ∈ rootBox Y) (hc : L4 m n x y ∈ rootBox Y) :
    |x| ≤ 2 * (longU Y : ℤ) ∧ |y| ≤ 2 * (longU Y : ℤ) := by
  have hb' : |L3 m n x y| ≤ (rootN Y : ℤ) := abs_le.mpr (mem_Icc.mp (mem_of_mem_erase hb))
  have hc' : |L4 m n x y| ≤ (rootN Y : ℤ) := abs_le.mpr (mem_Icc.mp (mem_of_mem_erase hc))
  have hN : (rootN Y : ℤ) = (Y : ℤ) * longU Y := by exact_mod_cast pow_succ' Y 99
  have bound (t : ℕ) (z : ℤ) (ht : 0 < t) (htY : Y ≤ 2 * t)
      (hz : |2 * (t : ℤ) * z| ≤ 2 * (rootN Y : ℤ)) : |z| ≤ 2 * (longU Y : ℤ) := by
    have ht' : 0 < (t : ℤ) := by exact_mod_cast ht
    have htY' : (Y : ℤ) ≤ 2 * (t : ℤ) := by exact_mod_cast htY
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (t : ℤ))] at hz
    apply (mul_le_mul_iff_right₀ ht').mp
    calc
      (t : ℤ) * |z| ≤ (rootN Y : ℤ) := by linarith only [hz]
      _ = (Y : ℤ) * longU Y := hN
      _ ≤ 2 * (t : ℤ) * longU Y := mul_le_mul_of_nonneg_right htY' (Int.natCast_nonneg _)
      _ = (t : ℤ) * (2 * (longU Y : ℤ)) := by ring
  constructor
  · apply bound n x hn hnY
    calc
      |2 * (n : ℤ) * x| = |L3 m n x y + L4 m n x y| := by unfold L3 L4; ring_nf
      _ ≤ |L3 m n x y| + |L4 m n x y| := abs_add_le ..
      _ ≤ 2 * (rootN Y : ℤ) := by linarith only [hb', hc']
  · apply bound m y hm hmY
    calc
      |2 * (m : ℤ) * y| = |L3 m n x y + -(L4 m n x y)| := by unfold L3 L4; ring_nf
      _ ≤ |L3 m n x y| + |-(L4 m n x y)| := abs_add_le ..
      _ ≤ 2 * (rootN Y : ℤ) := by rw [abs_neg]; linarith only [hb', hc']

/-- The box inclusion version of `params_abs_le`. -/
theorem params_mem_of_bounds {Y m n : ℕ} {x y : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hmY : Y ≤ 2 * m) (hnY : Y ≤ 2 * n)
    (hb : L3 m n x y ∈ rootBox Y) (hc : L4 m n x y ∈ rootBox Y) :
    x ∈ paramBox Y ∧ y ∈ paramBox Y := by
  obtain ⟨hx, hy⟩ := params_abs_le hm hn hmY hnY hb hc
  simpa only [paramBox, intBox, mem_Icc, Nat.cast_mul, Nat.cast_ofNat] using
    And.intro (abs_le.mp hx) (abs_le.mp hy)

/-- Palette primes automatically satisfy the scale hypotheses of `params_mem_of_bounds`. -/
theorem params_mem_of_roots {Y m n : ℕ} {x y : ℤ} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (hb : L3 m n x y ∈ rootBox Y) (hc : L4 m n x y ∈ rootBox Y) :
    x ∈ paramBox Y ∧ y ∈ paramBox Y := by
  obtain ⟨hmp, hmY⟩ := (mem_filter.mp hm).2
  obtain ⟨hnp, hnY⟩ := (mem_filter.mp hn).2
  exact params_mem_of_bounds hmp.pos hnp.pos hmY hnY hb hc

/-- Reindex an arbitrary supported triple weight, even when it does not factor.
The target `A` need only be an additive commutative monoid. -/
theorem sum_chart_weight {A : Type*} [AddCommMonoid A] {Y m n : ℕ}
    (hmn : m.Coprime n) (hom : Odd m) (hon : Odd n) (hmY : Y ≤ 2 * m) (hnY : Y ≤ 2 * n)
    (w : ℤ → ℤ → ℤ → A)
    (hw : ∀ a b c, w a b c ≠ 0 → a ∈ rootBox Y ∧ b ∈ rootBox Y ∧ c ∈ rootBox Y) :
    (∑ x ∈ paramBox Y, ∑ y ∈ paramBox Y, w (L1 m n x y) (L3 m n x y) (L4 m n x y)) =
      ∑ a ∈ rootBox Y, ∑ b ∈ rootBox Y, ∑ c ∈ rootBox Y,
        if SameParity a b c ∧ Relation m n a b c then w a b c else 0 := by
  have hm : 0 < m := by have := Nat.odd_iff.mp hom; omega
  have hn : 0 < n := by have := Nat.odd_iff.mp hon; omega
  let v (q : ℤ × ℤ × ℤ) := w q.1 q.2.1 q.2.2
  let u (q : ℤ × ℤ × ℤ) :=
    if SameParity q.1 q.2.1 q.2.2 ∧ Relation m n q.1 q.2.1 q.2.2 then v q else 0
  suffices h : (∑ p ∈ paramBox Y ×ˢ paramBox Y, v (chart m n p)) =
      ∑ q ∈ rootBox Y ×ˢ (rootBox Y ×ˢ rootBox Y), u q by
    simpa only [sum_product, v, u, chart] using h
  apply sum_bij_ne_zero (fun p _ _ ↦ chart m n p)
  · intro p _ hp
    obtain ⟨ha, hb, hc⟩ := hw _ _ _ hp
    exact mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, hc⟩⟩
  · intro p _ _ p' _ _ he
    exact (unchart_chart hm.ne' hn.ne').injective he
  · rintro ⟨a,b,c⟩ hq hne
    have hcond : SameParity a b c ∧ Relation m n a b c := by
      by_contra h
      exact hne (if_neg h)
    obtain ⟨x,y,ha,hb,hc⟩ := (exists_iff_of_coprime hmn hom hon).mpr hcond
    obtain ⟨hbR, hcR⟩ := mem_product.mp (mem_product.mp hq).2
    have hbox := params_mem_of_bounds hm hn hmY hnY (hb ▸ hbR) (hc ▸ hcR)
    have he : chart m n (x,y) = (a,b,c) := by simp only [chart, ← ha, ← hb, ← hc]
    refine ⟨(x,y), mem_product.mpr hbox, ?_, he⟩
    rw [he]
    simpa only [u, hcond.1, hcond.2, and_self, if_true] using hne
  · intro p _ _
    exact (if_pos ⟨sameParity_forms hom hon p.1 p.2, relation_forms m n p.1 p.2⟩).symm

/-- The finite-sum identity for three supported waves on a pair of distinct odd palette primes. -/
theorem sum_chart {Y m n : ℕ} {F H K : Wave} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (hmn : m ≠ n) (hom : Odd m) (hon : Odd n)
    (hF : Supported Y F) (hH : Supported Y H) (hK : Supported Y K) :
    (∑ x ∈ paramBox Y, ∑ y ∈ paramBox Y,
      F (L1 m n x y) * H (L3 m n x y) * K (L4 m n x y)) =
      ∑ a ∈ rootBox Y, ∑ b ∈ rootBox Y, ∑ c ∈ rootBox Y,
        if SameParity a b c ∧ Relation m n a b c then F a * H b * K c else 0 := by
  obtain ⟨hmp, hmY⟩ := (mem_filter.mp hm).2
  obtain ⟨hnp, hnY⟩ := (mem_filter.mp hn).2
  apply sum_chart_weight ((Nat.coprime_primes hmp hnp).mpr hmn) hom hon hmY hnY
    (fun a b c ↦ F a * H b * K c)
  intro a b c h
  refine ⟨?_, ?_, ?_⟩
  · by_contra ha; exact h (by simp [hF a ha])
  · by_contra hb; exact h (by simp [hH b hb])
  · by_contra hc; exact h (by simp [hK c hc])

/-- Parity-separated form: after restricting all three waves to the same class,
only the relation indicator remains inside the triple sum. -/
theorem sum_chart_parity {Y m n : ℕ} {F H K : Wave} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (hmn : m ≠ n) (hom : Odd m) (hon : Odd n)
    (hF : Supported Y F) (hH : Supported Y H) (hK : Supported Y K) :
    (∑ x ∈ paramBox Y, ∑ y ∈ paramBox Y,
      F (L1 m n x y) * H (L3 m n x y) * K (L4 m n x y)) =
      ∑ r : Fin 2, ∑ a ∈ rootBox Y, ∑ b ∈ rootBox Y, ∑ c ∈ rootBox Y,
        if Relation m n a b c then parityPart r F a * parityPart r H b * parityPart r K c
        else 0 := by
  rw [sum_chart hm hn hmn hom hon hF hH hK]
  have point (a b c : ℤ) :
      (if SameParity a b c ∧ Relation m n a b c then F a * H b * K c else 0) =
        ∑ r : Fin 2, if Relation m n a b c then
          parityPart r F a * parityPart r H b * parityPart r K c else 0 := by
    by_cases hr : Relation m n a b c
    · simpa only [hr, and_true, if_true] using parity_filter F H K a b c
    · simp [hr]
  simp_rw [point]
  simp only [Fin.sum_univ_two, sum_add_distrib]

end E773.TernaryLattice
