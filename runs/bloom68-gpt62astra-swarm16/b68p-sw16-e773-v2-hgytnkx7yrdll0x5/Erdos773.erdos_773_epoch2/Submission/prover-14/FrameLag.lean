import Submission.FrameLagGaussian

/-!
# Nonzero marginal of the three original Pythagorean frame lags

`coeff i m n` uses slots `i = 0, 1, 2` for `m²−n², 2mn, m²+n²`.
The estimates are for **signed**, ordered triples `(m,n,a)` in arbitrary finite
supports. They do not require a box, primitivity, opposite parity, or independence
between the row and its conditional lag.
-/

namespace Erdos773.FrameLag
open Finset

abbrev Row := ℤ × ℤ
abbrev Triple := ℤ × ℤ × ℤ

/-- Signed coefficient, in the order (difference of squares, twice the product, sum of squares). -/
def coeff : Fin 3 → ℤ → ℤ → ℤ
  | 0, m, n => m^2 - n^2
  | 1, m, n => 2*m*n
  | 2, m, n => m^2 + n^2

/-- Both signs of the ordinary positive divisors. -/
def signedDivisors (h : ℤ) : Finset ℤ :=
  (h.natAbs.divisors.image (fun d : ℕ => (d : ℤ))) ∪ (h.natAbs.divisors.image (fun d : ℕ => -(d : ℤ)))

@[simp] theorem mem_signedDivisors {z h : ℤ} (hh : h ≠ 0) : z ∈ signedDivisors h ↔ z ∣ h := by
  constructor
  · intro hz
    rcases mem_union.mp hz with hz | hz <;> obtain ⟨d,hd,rfl⟩ := mem_image.mp hz <;>
      apply Int.natAbs_dvd_natAbs.mp <;> simpa using (Nat.mem_divisors.mp hd).1
  · intro hz
    have hd := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hz, Int.natAbs_ne_zero.mpr hh⟩
    rcases Int.natAbs_eq z with H | H
    · exact mem_union_left _ (mem_image.mpr ⟨_, hd, H.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_, hd, H.symm⟩)

theorem card_signedDivisors_le (h : ℤ) : (signedDivisors h).card ≤ 2 * h.natAbs.divisors.card :=
  (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)

private theorem card_factor_keys_le {h : ℤ} (hh : h ≠ 0) (S : Finset Row) (f : Row → Row)
    (hkeys : ∀ u ∈ S, (f u).1 ∣ h ∧ (f u).2 ∣ h) (hf : Set.InjOn f S) :
    S.card ≤ 4 * h.natAbs.divisors.card^2 := by
  let D := signedDivisors h
  have hcard : S.card ≤ (D ×ˢ D).card := by
    apply card_le_card_of_injOn f _ hf
    intro u hu
    exact mem_product.mpr <| (hkeys u hu).imp (mem_signedDivisors hh).mpr (mem_signedDivisors hh).mpr
  calc S.card ≤ D.card ^ 2 := hcard.trans_eq (by rw [card_product, sq])
       _ ≤ (2 * h.natAbs.divisors.card)^2 := Nat.pow_le_pow_left (card_signedDivisors_le h) 2
       _ = 4 * h.natAbs.divisors.card^2 := by ring

/-- No choice of a slope or quadrant: `m+in` divides its norm, hence also `|h|`. -/
theorem gaussian_dvd_of_sq_add_sq_dvd {m n h : ℤ} (hd : m^2+n^2 ∣ h) :
    (⟨m,n⟩ : GaussianInt) ∣ (h.natAbs : GaussianInt) := by
  let z : GaussianInt := ⟨m,n⟩
  have hn : z.norm = m^2+n^2 := by simp [z, Zsqrtd.norm, sq]
  have hr : z.norm ∣ (h.natAbs : ℤ) := Int.dvd_natAbs.mpr (hn ▸ hd)
  have hG : (z.norm : GaussianInt) ∣ (h.natAbs : GaussianInt) := by
    simpa using map_dvd (Int.castRingHom GaussianInt) hr
  apply Dvd.dvd.trans _ hG
  rw [Zsqrtd.norm_eq_mul_conj]
  exact dvd_mul_right _ _

/-- Distinct integer rows whose signed coefficient divides a fixed nonzero output.
In slot 0 encode by the two signed divisors `m−n, m+n`, in slot 1 by `m,n`,
and in slot 2 by the Gaussian divisor `m+in` of `|h|`. -/
theorem card_rows_le (i : Fin 3) (S : Finset Row) {h : ℤ} (hh : h ≠ 0)
    (hS : ∀ u ∈ S, coeff i u.1 u.2 ∣ h) : S.card ≤ 4 * h.natAbs.divisors.card^2 := by
  fin_cases i
  · let f : Row → Row := fun u => (u.1-u.2,u.1+u.2)
    apply card_factor_keys_le hh S f
    · intro u hu
      have H := hS u hu
      change u.1^2 - u.2^2 ∣ h at H
      rw [sq_sub_sq] at H
      exact ⟨(dvd_mul_left _ _).trans H, (dvd_mul_right _ _).trans H⟩
    · intro u _ v _ huv
      have h₁ : u.1-u.2 = v.1-v.2 := congrArg Prod.fst huv
      have h₂ : u.1+u.2 = v.1+v.2 := congrArg Prod.snd huv
      apply Prod.ext <;> omega
  · apply card_factor_keys_le hh S id _ (Function.injective_id.injOn)
    intro u hu
    have H := hS u hu
    change 2*u.1*u.2 ∣ h at H
    exact ⟨((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans H, (dvd_mul_left _ _).trans H⟩
  · obtain ⟨D,hD,hcov⟩ := exists_gaussian_divisor_cover h.natAbs (Int.natAbs_ne_zero.mpr hh)
    refine (card_le_card_of_injOn (t := D) (fun u : Row => (⟨u.1,u.2⟩ : GaussianInt)) ?_ ?_).trans hD
    · exact fun u hu => hcov _ (gaussian_dvd_of_sq_add_sq_dvd (hS u hu))
    · exact fun _ _ _ _ H => Prod.ext (congrArg Zsqrtd.re H) (congrArg Zsqrtd.im H)

private lemma card_factor_eq_le {d : ℤ} (hd : d ≠ 0) (S : Finset Row) (f : Row → Row)
    (hprod : ∀ u ∈ S, (f u).1 * (f u).2 = d) (hf : Set.InjOn f S) :
    S.card ≤ 2 * d.natAbs.divisors.card := by
  refine (card_le_card_of_injOn (t := signedDivisors d) (fun u : Row => (f u).1) ?_ ?_).trans
    (card_signedDivisors_le d)
  · exact fun u hu => (mem_signedDivisors hd).mpr ⟨(f u).2,(hprod u hu).symm⟩
  · intro x hx y hy hxy
    have h₁ := hprod x hx
    have h₂ := hprod y hy
    apply hf hx hy (Prod.ext hxy (mul_left_cancel₀ (left_ne_zero_of_mul (h₁ ▸ hd)) ?_))
    change (f x).1 = (f y).1 at hxy
    rw [h₁, hxy, h₂]

/-- At a fixed nonzero *signed coefficient* (as opposed to a fixed output lag) only
one power of the divisor count is needed. Includes negative inputs and solutions on the axes. -/
theorem card_coeff_eq_le (i : Fin 3) (S : Finset Row) {d : ℤ} (hd : d ≠ 0)
    (hS : ∀ u ∈ S, coeff i u.1 u.2 = d) : S.card ≤ 4 * d.natAbs.divisors.card := by
  have h₂₄ := Nat.mul_le_mul_right d.natAbs.divisors.card (by decide : 2 ≤ 4)
  fin_cases i
  · let f : Row → Row := fun u => (u.1+u.2,u.1-u.2)
    refine (card_factor_eq_le hd S f ?_ ?_).trans h₂₄
    · intro u hu
      change (u.1+u.2)*(u.1-u.2) = d
      rw [← sq_sub_sq]
      exact hS u hu
    · intro u _ v _ huv
      have h₁ : u.1+u.2 = v.1+v.2 := congrArg Prod.fst huv
      have h₂ : u.1-u.2 = v.1-v.2 := congrArg Prod.snd huv
      apply Prod.ext <;> omega
  · let f : Row → Row := fun u => (2*u.1,u.2)
    refine (card_factor_eq_le hd S f hS ?_).trans h₂₄
    intro u _ v _ huv
    have h₁ : 2*u.1 = 2*v.1 := congrArg Prod.fst huv
    have h₂ := congrArg Prod.snd huv
    exact Prod.ext (by omega) h₂
  · obtain ⟨D,hD,hcov⟩ := exists_gaussian_norm_cover d.natAbs (Int.natAbs_ne_zero.mpr hd)
    refine (card_le_card_of_injOn (t := D) (fun u : Row => (⟨u.1,u.2⟩ : GaussianInt)) ?_ ?_).trans hD
    · intro u hu
      have H : u.1^2+u.2^2 = d := hS u hu
      exact hcov _ (congrArg Int.natAbs (show (⟨u.1,u.2⟩ : GaussianInt).norm = d by
        simpa [Zsqrtd.norm, sq] using H))
    · exact fun _ _ _ _ H => Prod.ext (congrArg Zsqrtd.re H) (congrArg Zsqrtd.im H)

/-- The classical `r₂(d) ≤ 4τ(d)` in finite-mask form for signed, ordered representations. -/
theorem card_sq_add_sq_le (S : Finset Row) {d : ℕ} (hd : d ≠ 0)
    (hS : ∀ u ∈ S, u.1^2 + u.2^2 = (d : ℤ)) : S.card ≤ 4 * d.divisors.card := by
  simpa only [Int.natAbs_natCast] using card_coeff_eq_le 2 S (d := d) (by exact_mod_cast hd) hS

/-- The two signed row parameters of a candidate `(m,n,a)`. -/
def row (x : Triple) : Row := (x.1,x.2.1)

/-- The actual signed output, not its magnitude. -/
def lag (i : Fin 3) (x : Triple) : ℤ := coeff i x.1 x.2.1 * x.2.2

/-- Select one output from an arbitrary candidate support (which may already be masked). -/
def fiber (i : Fin 3) (h : ℤ) (t : Finset Triple) : Finset Triple := t.filter (lag i · = h)

@[simp] theorem mem_fiber {i : Fin 3} {h : ℤ} {t : Finset Triple} {x : Triple} :
    x ∈ fiber i h t ↔ x ∈ t ∧ lag i x = h := mem_filter

/-- For a given row the signed lag factor `a` is determined by the nonzero output. -/
theorem row_injOn_of_lag_eq (i : Fin 3) {t : Finset Triple} {h : ℤ} (hh : h ≠ 0)
    (ht : ∀ x ∈ t, lag i x = h) : Set.InjOn row t := by
  rintro ⟨m,n,a⟩ hx ⟨m',n',b⟩ hy hrow
  change (m,n) = (m',n') at hrow
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hrow
  have ha : coeff i m n * a = h := ht _ hx
  have hb : coeff i m n * b = h := ht _ hy
  rw [mul_left_cancel₀ (left_ne_zero_of_mul (ha ▸ hh)) (ha.trans hb.symm)]

/-- The nonzero multiplicity theorem for any set already supported on the fiber.
In particular one can include arbitrary box, parity, and primitive-row predicates in `t`. -/
theorem card_triples_le (i : Fin 3) (t : Finset Triple) {h : ℤ} (hh : h ≠ 0)
    (ht : ∀ x ∈ t, lag i x = h) : t.card ≤ 4 * h.natAbs.divisors.card^2 := by
  rw [← card_image_of_injOn (row_injOn_of_lag_eq i hh ht)]
  apply card_rows_le i _ hh
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  exact ⟨x.2.2, (ht x hx).symm⟩

/-- Fixed-`d` refinement before summing over the signed coefficient divisors of `h`. -/
theorem card_triples_le_at_coeff (i : Fin 3) (t : Finset Triple) {h d : ℤ} (hh : h ≠ 0) (hd : d ≠ 0)
    (ht : ∀ x ∈ t, lag i x = h ∧ coeff i x.1 x.2.1 = d) : t.card ≤ 4 * d.natAbs.divisors.card := by
  rw [← card_image_of_injOn (row_injOn_of_lag_eq i hh (fun x hx => (ht x hx).1))]
  apply card_coeff_eq_le i _ hd
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  exact (ht x hx).2

/-- Uniform nonzero lag multiplicity on an arbitrary finite candidate set. -/
theorem card_fiber_le (i : Fin 3) (t : Finset Triple) {h : ℤ} (hh : h ≠ 0) :
    (fiber i h t).card ≤ 4 * h.natAbs.divisors.card^2 :=
  card_triples_le i _ hh (fun _ hx => (mem_fiber.mp hx).2)

/-- Ordinary maximal divisor count on `[1,H]`, using no asymptotic assumptions. -/
def maxTau (H : ℕ) : ℕ := (Icc 1 H).sup (fun n => n.divisors.card)

theorem card_divisors_le_maxTau {h : ℤ} {H : ℕ} (hh : h ≠ 0) (hH : h.natAbs ≤ H) :
    h.natAbs.divisors.card ≤ maxTau H :=
  le_sup (f := fun n : ℕ => n.divisors.card) (mem_Icc.mpr ⟨Int.natAbs_pos.mpr hh,hH⟩)

theorem card_fiber_le_maxTau (i : Fin 3) (t : Finset Triple) {h : ℤ} {H : ℕ}
    (hh : h ≠ 0) (hH : h.natAbs ≤ H) : (fiber i h t).card ≤ 4 * (maxTau H)^2 :=
  (card_fiber_le i t hh).trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (card_divisors_le_maxTau hh hH) 2))

/-- One pointwise atom cap times the number of triples; valid also for a masked joint law. -/
theorem sum_fiber_le_of_cap (i : Fin 3) (t : Finset Triple) {h : ℤ} (hh : h ≠ 0)
    (w : Triple → ℝ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ x ∈ fiber i h t, w x ≤ C) :
    ∑ x ∈ fiber i h t, w x ≤ 4 * (h.natAbs.divisors.card : ℝ)^2 * C := by
  calc ∑ x ∈ fiber i h t, w x ≤ ((fiber i h t).card : ℝ) * C := by
         simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ w C hw
       _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_fiber_le i t hh) hC

theorem sum_fiber_le_maxTau (i : Fin 3) (t : Finset Triple) {h : ℤ} {H : ℕ} (hh : h ≠ 0)
    (hH : h.natAbs ≤ H) (w : Triple → ℝ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ x ∈ fiber i h t, w x ≤ C) :
    ∑ x ∈ fiber i h t, w x ≤ 4 * (maxTau H : ℝ)^2 * C := by
  apply (sum_fiber_le_of_cap i t hh w hC hw).trans (mul_le_mul_of_nonneg_right _ hC)
  exact_mod_cast Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (card_divisors_le_maxTau hh hH) 2)

/-- A conditional lag atom can depend on the full row. The product cap is `P*Q`, paid once. -/
theorem sum_prod_le (i : Fin 3) (t : Finset Triple) {h : ℤ} (hh : h ≠ 0)
    (p : Row → ℝ) (q : Row → ℤ → ℝ) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : ∀ x ∈ t, p (row x) ≤ P) (hq : ∀ x ∈ t, 0 ≤ q (row x) x.2.2 ∧ q (row x) x.2.2 ≤ Q) :
    ∑ x ∈ fiber i h t, p (row x) * q (row x) x.2.2 ≤ 4 * (h.natAbs.divisors.card : ℝ)^2 * (P*Q) := by
  apply sum_fiber_le_of_cap i t hh _ (mul_nonneg hP hQ)
  intro x hx
  have ht := (mem_fiber.mp hx).1
  exact mul_le_mul (hp x ht) (hq x ht).2 (hq x ht).1 hP

/-- The `K/D` and `K/H₀` form of the nonzero marginal, where `D*H₀=N`. -/
theorem nonzero_marginal (i : Fin 3) (t : Finset Triple) {h : ℤ} (hh : h ≠ 0)
    (p : Row → ℝ) (q : Row → ℤ → ℝ) {K D H₀ N : ℝ} (hK : 0 ≤ K) (hD : 0 < D)
    (hH₀ : 0 < H₀) (hN : D*H₀ = N) (hp : ∀ x ∈ t, p (row x) ≤ K/D)
    (hq : ∀ x ∈ t, 0 ≤ q (row x) x.2.2 ∧ q (row x) x.2.2 ≤ K/H₀) :
    ∑ x ∈ fiber i h t, p (row x) * q (row x) x.2.2 ≤ 4 * (h.natAbs.divisors.card : ℝ)^2 * K^2 / N := by
  apply (sum_prod_le i t hh p q (div_nonneg hK hD.le) (div_nonneg hK hH₀.le) hp hq).trans_eq
  rw [← hN, div_mul_div_comm]
  ring

/-- Enumerate arbitrary row-dependent conditional supports without multiplicity. -/
def triplesOf (U : Finset Row) (A : Row → Finset ℤ) : Finset Triple :=
  (U.sigma A).map ((Equiv.sigmaEquivProd Row ℤ).trans (Equiv.prodAssoc ℤ ℤ ℤ)).toEmbedding

@[simp] theorem mem_triplesOf {U : Finset Row} {A : Row → Finset ℤ} {x : Triple} :
    x ∈ triplesOf U A ↔ row x ∈ U ∧ x.2.2 ∈ A (row x) := by
  let e := (Equiv.sigmaEquivProd Row ℤ).trans (Equiv.prodAssoc ℤ ℤ ℤ)
  change x ∈ map e.toEmbedding (U.sigma A) ↔ _
  rw [mem_map_equiv]
  exact mem_sigma

/-- Exact conversion between a fiber sum and the nested row/conditional-lag sum. -/
theorem sum_fiber_triplesOf (i : Fin 3) (h : ℤ) (U : Finset Row) (A : Row → Finset ℤ)
    (w : Triple → ℝ) : ∑ x ∈ fiber i h (triplesOf U A), w x =
      ∑ u ∈ U, ∑ a ∈ A u with coeff i u.1 u.2 * a = h, w (u.1,u.2,a) := by
  unfold fiber triplesOf
  rw [sum_filter, sum_map, sum_sigma]
  apply sum_congr rfl
  intro u _
  rw [sum_filter]
  rfl

/-- Direct nested-sum transfer for a row law and a conditional lag law. Only a pointwise
*product* cap on the actual support is used, and the conditional support may vary with the row. -/
theorem row_lag_sum_le_of_cap (i : Fin 3) {h : ℤ} (hh : h ≠ 0) (U : Finset Row) (A : Row → Finset ℤ)
    (p : Row → ℝ) (q : Row → ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hpq : ∀ u ∈ U, ∀ a ∈ A u, p u * q u a ≤ C) :
    ∑ u ∈ U, p u * (∑ a ∈ A u with coeff i u.1 u.2 * a = h, q u a) ≤
      4 * (h.natAbs.divisors.card : ℝ)^2 * C := by
  let w : Triple → ℝ := fun x => p (row x) * q (row x) x.2.2
  have H := sum_fiber_le_of_cap i (triplesOf U A) hh w hC (by
    intro x hx
    obtain ⟨hu,ha⟩ := mem_triplesOf.mp (mem_fiber.mp hx).1
    exact hpq _ hu _ ha)
  rw [sum_fiber_triplesOf] at H
  simpa only [w, row, mul_sum] using H

end Erdos773.FrameLag
