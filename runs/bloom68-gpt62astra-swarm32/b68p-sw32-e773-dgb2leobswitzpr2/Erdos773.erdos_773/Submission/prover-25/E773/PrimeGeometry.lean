import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Sym.Card

/-!
# Gaussian prime rotation directions

The direction of two ordered representations is the dot product together with
the absolute value of the determinant. Its squared norm records the product of
the represented numbers. For distinct prime norms this product is squarefree,
so the direction is already primitive: no gcd division loses the prime labels.
-/

namespace Erdos773.PrimeBand

/-- A positive representation of `p` in the open octant `0 < y < x`. -/
structure OrderedRoot (p : ℕ) where
  x : ℕ
  y : ℕ
  y_pos : 0 < y
  y_lt_x : y < x
  norm_eq : x ^ 2 + y ^ 2 = p

theorem OrderedRoot.x_pos {p : ℕ} (a : OrderedRoot p) : 0 < a.x :=
  a.y_pos.trans a.y_lt_x

theorem OrderedRoot.five_le {p : ℕ} (a : OrderedRoot p) : 5 ≤ p := by
  have hy : 1 ≤ a.y := a.y_pos
  have hx : 2 ≤ a.x := hy.trans_lt a.y_lt_x
  calc
    5 = 2 ^ 2 + 1 ^ 2 := rfl
    _ ≤ a.x ^ 2 + a.y ^ 2 := Nat.add_le_add (Nat.pow_le_pow_left hx 2) (Nat.pow_le_pow_left hy 2)
    _ = p := a.norm_eq

theorem OrderedRoot.odd_of_prime {p : ℕ} (a : OrderedRoot p) (hp : p.Prime) : Odd p :=
  hp.odd_of_ne_two (by have := a.five_le; omega)

/-- Fermat's two-square representation, excluding the axes by primality and the
diagonal by parity. The ordering is a convention, not a uniqueness assumption. -/
theorem exists_ordered_root {p : ℕ} (hp : p.Prime) (h1 : (p : ZMod 4) = 1) :
    ∃ x y : ℕ, 0 < y ∧ y < x ∧ x ^ 2 + y ^ 2 = p := by
  have h4 : p % 4 = 1 := (ZMod.natCast_eq_natCast_iff' p 1 4).mp h1
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hns := (Nat.prime_iff.mp hp).not_isSquare
  have ha : 0 < a := Nat.pos_of_ne_zero fun hz =>
    hns ⟨b, by simpa [hz, sq] using hab.symm⟩
  have hb : 0 < b := Nat.pos_of_ne_zero fun hz =>
    hns ⟨a, by simpa [hz, sq] using hab.symm⟩
  rcases lt_trichotomy b a with h | h | h
  · exact ⟨a, b, hb, h, hab⟩
  · rw [h] at hab; omega
  · exact ⟨b, a, ha, h, by rwa [add_comm]⟩

/-- One choice per prime; the direction lemmas below accept *any* ordered roots. -/
noncomputable def chooseRoot (p : ℕ) (hp : p.Prime) (h1 : (p : ZMod 4) = 1) : OrderedRoot p :=
  Classical.choice (by
    obtain ⟨x, y, hy, hxy, h⟩ := exists_ordered_root hp h1
    exact ⟨⟨x, y, hy, hxy, h⟩⟩)

/-- Any representation of a squarefree number as a sum of two squares is primitive. -/
theorem coprime_of_squarefree_norm {d e : ℕ} (hs : Squarefree (d ^ 2 + e ^ 2)) :
    d.Coprime e := by
  apply Nat.isUnit_iff.mp (hs _ ?_)
  rw [sq, sq]
  exact dvd_add (mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..))
    (mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..))

theorem OrderedRoot.coprime {p : ℕ} (a : OrderedRoot p) (hp : p.Prime) :
    a.x.Coprime a.y :=
  coprime_of_squarefree_norm (by rw [a.norm_eq]; exact (Nat.prime_iff.mp hp).squarefree)

/-- Real part of the product of one root with the conjugate of the other. -/
def rotRe (x y u v : ℕ) : ℕ := x * u + y * v

/-- Absolute imaginary part, independent of which of the two roots is conjugated. -/
def rotImAbs (x y u v : ℕ) : ℕ := Nat.dist (x * v) (y * u)

/-- The two-square identity including the absolute value, without sign/size hypotheses. -/
theorem rotation_norm (x y u v : ℕ) :
    rotRe x y u v ^ 2 + rotImAbs x y u v ^ 2 = (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) := by
  unfold rotRe rotImAbs
  rcases le_total (x * v) (y * u) with h | h
  · rw [Nat.dist_eq_sub_of_le h]; zify [h]; ring
  · rw [Nat.dist_eq_sub_of_le_right h]; zify [h]; ring

/-- Each cross term is less than `x*u`, hence so is their absolute difference. -/
theorem rotImAbs_lt_rotRe {x y u v : ℕ} (hyx : y < x) (hvu : v < u) :
    rotImAbs x y u v < rotRe x y u v := by
  have h₁ := Nat.mul_lt_mul_of_pos_left hvu (Nat.zero_lt_of_lt hyx)
  have h₂ := Nat.mul_lt_mul_of_pos_right hyx (Nat.zero_lt_of_lt hvu)
  unfold rotImAbs Nat.dist rotRe
  omega

/-- The absolute, ordered rotation coordinates `(d,e)`. -/
def direction {p q : ℕ} (a : OrderedRoot p) (b : OrderedRoot q) : ℕ × ℕ :=
  (rotRe a.x a.y b.x b.y, rotImAbs a.x a.y b.x b.y)

theorem direction_swap {p q : ℕ} (a : OrderedRoot p) (b : OrderedRoot q) :
    direction b a = direction a b := by
  unfold direction rotRe rotImAbs
  rw [mul_comm b.x a.x, mul_comm b.y a.y, mul_comm b.x a.y, mul_comm b.y a.x, Nat.dist_comm]

theorem direction_norm {p q : ℕ} (a : OrderedRoot p) (b : OrderedRoot q) :
    (direction a b).1 ^ 2 + (direction a b).2 ^ 2 = p * q := by
  change rotRe .. ^ 2 + rotImAbs .. ^ 2 = _
  rw [rotation_norm, a.norm_eq, b.norm_eq]

theorem direction_snd_lt_fst {p q : ℕ} (a : OrderedRoot p) (b : OrderedRoot q) :
    (direction a b).2 < (direction a b).1 := rotImAbs_lt_rotRe a.y_lt_x b.y_lt_x

/-- A squarefree norm different from `1` has no representation on an axis. -/
theorem pos_of_squarefree_norm {d e : ℕ} (hs : Squarefree (d ^ 2 + e ^ 2))
    (h1 : d ^ 2 + e ^ 2 ≠ 1) : 0 < e := by
  apply Nat.pos_of_ne_zero
  rintro rfl
  have hd := (Nat.coprime_zero_right d).mp (coprime_of_squarefree_norm hs)
  simp [hd] at h1

theorem squarefree_prime_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Squarefree (p * q) :=
  Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp hq).mpr hne,
    (Nat.prime_iff.mp hp).squarefree, (Nat.prime_iff.mp hq).squarefree⟩

theorem direction_snd_pos {p q : ℕ} (a : OrderedRoot p) (b : OrderedRoot q)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : 0 < (direction a b).2 := by
  apply pos_of_squarefree_norm (d := (direction a b).1)
  · rw [direction_norm]; exact squarefree_prime_product hp hq hne
  · rw [direction_norm]; exact fun h => hp.not_dvd_one (h ▸ Nat.dvd_mul_right p q)

/-- Conversion of the absolute determinant to an integer formula, for signed rotations. -/
theorem rotImAbs_eq_natAbs (x y u v : ℕ) :
    rotImAbs x y u v = ((x : ℤ) * v - (y : ℤ) * u).natAbs := by
  have H (a b : ℕ) : Nat.dist a b = ((a : ℤ) - b).natAbs := by
    rcases le_total a b with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      apply Int.ofNat_inj.mp
      rw [Int.natCast_natAbs, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
      ring
    · rw [Nat.dist_eq_sub_of_le_right h]
      apply Int.ofNat_inj.mp
      rw [Int.natCast_natAbs, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  simpa only [rotImAbs, Nat.cast_mul] using H (x * v) (y * u)

/-- No normalization by a gcd is necessary for distinct prime labels. -/
theorem direction_coprime {p q : ℕ} (a : OrderedRoot p) (b : OrderedRoot q)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : (direction a b).1.Coprime (direction a b).2 :=
  coprime_of_squarefree_norm (by rw [direction_norm]; exact squarefree_prime_product hp hq hne)

theorem direction_gcd {p q : ℕ} (a : OrderedRoot p) (b : OrderedRoot q)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : Nat.gcd (direction a b).1 (direction a b).2 = 1 :=
  (direction_coprime a b hp hq hne).gcd_eq_one

/-- Squared norm of the direction; the hypotenuse of the associated triple. -/
def minorD (d e : ℕ) : ℕ := d ^ 2 + e ^ 2

/-- Odd leg of the primitive triple (when the norm is odd and `e ≤ d`). -/
def minorU (d e : ℕ) : ℕ := d ^ 2 - e ^ 2

/-- Even leg of the primitive triple. -/
def minorV (d e : ℕ) : ℕ := 2 * d * e

theorem minorU_pos {d e : ℕ} (h : e < d) : 0 < minorU d e :=
  Nat.sub_pos_of_lt (Nat.pow_lt_pow_left h (by decide))

theorem minorV_pos {d e : ℕ} (hd : 0 < d) (he : 0 < e) : 0 < minorV d e := by
  unfold minorV; positivity

theorem minorU_lt_minorD {d e : ℕ} (he : 0 < e) : minorU d e < minorD d e := by
  have hp := pow_pos he 2
  unfold minorD minorU
  omega

theorem minorV_lt_minorD {d e : ℕ} (h : e < d) : minorV d e < minorD d e := by
  unfold minorD minorV
  zify at h ⊢
  nlinarith [sq_pos_of_pos (sub_pos.mpr h)]

theorem minors_pythagorean {d e : ℕ} (hed : e ≤ d) :
    minorU d e ^ 2 + minorV d e ^ 2 = minorD d e ^ 2 := by
  have hle := Nat.pow_le_pow_left hed 2
  unfold minorU minorV minorD
  zify [hle]; ring

theorem opposite_parity_of_odd_norm {d e : ℕ} (ho : Odd (minorD d e)) : d % 2 ≠ e % 2 := by
  intro h
  have hh := Nat.odd_iff.mp ho
  rw [minorD, Nat.add_mod, Nat.pow_mod d, Nat.pow_mod e, h] at hh
  rcases Nat.mod_two_eq_zero_or_one e with h₀ | h₁ <;> simp [*] at hh

/-- For any coprime parameters with odd norm, not necessarily arising from primes,
all three unsigned minors are pairwise coprime. -/
theorem coprime_minors {d e : ℕ} (hed : e ≤ d) (hc : d.Coprime e) (ho : Odd (minorD d e)) :
    (minorD d e).Coprime (minorU d e) ∧ (minorD d e).Coprime (minorV d e) ∧
      (minorU d e).Coprime (minorV d e) := by
  unfold minorD minorU minorV at *
  have hle := Nat.pow_le_pow_left hed 2
  have hs := (hc.pow_left 2).pow_right 2
  have hUe := (Nat.coprime_sub_self_left hle).mpr hs
  have hUd := (Nat.coprime_self_sub_left hle).mpr hs.symm
  have hDe := Nat.coprime_add_self_left.mpr hs
  have hDd := Nat.coprime_self_add_left.mpr hs.symm
  have hsplit : d ^ 2 + e ^ 2 = (d ^ 2 - e ^ 2) + 2 * e ^ 2 := by omega
  have h2D := ho.coprime_two_right
  have h2U := h2D
  rw [hsplit, Nat.coprime_add_mul_left_left] at h2U
  have hdp : d ∣ d ^ 2 := dvd_pow_self _ (by decide)
  have hep : e ∣ e ^ 2 := dvd_pow_self _ (by decide)
  refine ⟨?_, (h2D.mul_right (hDd.of_dvd_right hdp)).mul_right (hDe.of_dvd_right hep),
    (h2U.mul_right (hUd.of_dvd_right hdp)).mul_right (hUe.of_dvd_right hep)⟩
  rw [hsplit]
  exact Nat.coprime_self_add_left.mpr (h2U.mul_right hUe).symm

theorem direction_norm_odd {p q : ℕ} (a : OrderedRoot p) (b : OrderedRoot q)
    (hp : p.Prime) (hq : q.Prime) : Odd (minorD (direction a b).1 (direction a b).2) := by
  rw [minorD, direction_norm]
  exact (a.odd_of_prime hp).mul (b.odd_of_prime hq)

/-- Single certificate suitable for passing an arbitrary prime rotation to a counting lemma. -/
structure DirectionSpec (p q : ℕ) (de : ℕ × ℕ) : Prop where
  snd_pos : 0 < de.2
  snd_lt_fst : de.2 < de.1
  norm_eq : minorD de.1 de.2 = p * q
  coprime : de.1.Coprime de.2
  norm_odd : Odd (minorD de.1 de.2)
  coprime_DU : (minorD de.1 de.2).Coprime (minorU de.1 de.2)
  coprime_DV : (minorD de.1 de.2).Coprime (minorV de.1 de.2)
  coprime_UV : (minorU de.1 de.2).Coprime (minorV de.1 de.2)

theorem direction_spec {p q : ℕ} (a : OrderedRoot p) (b : OrderedRoot q)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : DirectionSpec p q (direction a b) := by
  have hlt := direction_snd_lt_fst a b
  have hco := direction_coprime a b hp hq hne
  have ho := direction_norm_odd a b hp hq
  obtain ⟨hDU, hDV, hUV⟩ := coprime_minors hlt.le hco ho
  exact ⟨direction_snd_pos a b hp hq hne, hlt, direction_norm a b, hco, ho, hDU, hDV, hUV⟩

/-- The prime labels are explicitly recoverable as the prime factors of the norm. -/
theorem direction_primeFactors {p q : ℕ} (a : OrderedRoot p) (b : OrderedRoot q)
    (hp : p.Prime) (hq : q.Prime) :
    (minorD (direction a b).1 (direction a b).2).primeFactors = {p, q} := by
  rw [minorD, direction_norm, Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
    hp.primeFactors, hq.primeFactors, Finset.singleton_union]

/-- Unique unordered factorization into two primes, also valid for repetitions. -/
theorem prime_product_eq_iff {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) :
    p * q = r * s ↔ (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  constructor
  · intro h
    apply Set.pair_eq_pair_iff.mp
    have hh := congrArg (fun n : ℕ => (n.primeFactors : Set ℕ)) h
    simpa [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, Nat.primeFactors_mul hr.ne_zero hs.ne_zero,
      hp.primeFactors, hq.primeFactors, hr.primeFactors, hs.primeFactors] using hh
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact mul_comm _ _

/-- There is no compatibility hypothesis on the four choices of ordered representations. -/
theorem primes_eq_or_swap_of_direction_eq {p q r s : ℕ}
    (a : OrderedRoot p) (b : OrderedRoot q) (c : OrderedRoot r) (f : OrderedRoot s)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (he : direction a b = direction c f) : (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  apply (prime_product_eq_iff hp hq hr hs).mp
  rw [← direction_norm a b, ← direction_norm c f, he]

/-- Uniqueness of primitive coordinates on a rational ray, in cross-multiplied form.
It works also for the primitive coordinate axes. -/
theorem primitive_eq_of_parallel {d e u v : ℕ} (hc : d.Coprime e) (hc' : u.Coprime v)
    (h : d * v = e * u) : d = u ∧ e = v := by
  have fst {a b x y : ℕ} (hab : a.Coprime b) (hxy : x.Coprime y) (he : a * y = b * x) :
      a = x := by
    apply Nat.dvd_antisymm
    · exact hab.dvd_of_dvd_mul_left ⟨y, he.symm⟩
    · exact hxy.dvd_of_dvd_mul_left ⟨b, by simpa only [mul_comm y a, mul_comm x b] using he⟩
  exact ⟨fst hc hc' h, fst hc.symm hc'.symm h.symm⟩

/-- Thus even parallelism (rather than equality of coordinates) suffices for distinct primes. -/
theorem primes_eq_or_swap_of_parallel {p q r s : ℕ}
    (a : OrderedRoot p) (b : OrderedRoot q) (c : OrderedRoot r) (f : OrderedRoot s)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p ≠ q) (hrs : r ≠ s)
    (h : (direction a b).1 * (direction c f).2 = (direction a b).2 * (direction c f).1) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  obtain ⟨h₁, h₂⟩ := primitive_eq_of_parallel (direction_coprime a b hp hq hpq)
    (direction_coprime c f hr hs hrs) h
  exact primes_eq_or_swap_of_direction_eq a b c f hp hq hr hs (Prod.ext h₁ h₂)

section Families

variable {ι : Type*} {p : ι → ℕ}

/-- Direction of an ordered pair of indices, for any assignment of representatives. -/
def pairDirection (a : ∀ i, OrderedRoot (p i)) (ij : ι × ι) : ℕ × ℕ :=
  direction (a ij.1) (a ij.2)

/-- Swap invariance descends `pairDirection` to unordered pairs (including the diagonal). -/
def unorderedDirection (a : ∀ i, OrderedRoot (p i)) : Sym2 ι → ℕ × ℕ :=
  Sym2.lift ⟨fun i j => direction (a i) (a j), fun i j => direction_swap (a j) (a i)⟩

@[simp] theorem unorderedDirection_mk (a : ∀ i, OrderedRoot (p i)) (i j : ι) :
    unorderedDirection a (Sym2.mk i j) = direction (a i) (a j) := rfl

/-- No two distinct unordered pairs of prime labels give the same direction. -/
theorem unorderedDirection_injective (a : ∀ i, OrderedRoot (p i))
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) : Function.Injective (unorderedDirection a) := by
  intro I J
  refine Sym2.inductionOn I fun i j => ?_
  refine Sym2.inductionOn J fun k l he => ?_
  rcases primes_eq_or_swap_of_direction_eq (a i) (a j) (a k) (a l) (hp i) (hp j) (hp k) (hp l) he with h | h
  · exact Sym2.eq_iff.mpr (Or.inl ⟨hinj h.1, hinj h.2⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨hinj h.1, hinj h.2⟩)

theorem pairDirection_eq_iff (a : ∀ i, OrderedRoot (p i)) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {ij kl : ι × ι} :
    pairDirection a ij = pairDirection a kl ↔ ij = kl ∨ ij = kl.swap := by
  change unorderedDirection a (Sym2.mk ij.1 ij.2) = unorderedDirection a (Sym2.mk kl.1 kl.2) ↔ _
  rw [(unorderedDirection_injective a hp hinj).eq_iff, Sym2.mk_eq_mk_iff]

/-- If we orient each pair by increasing prime label, the ordered directions are injective. -/
theorem pairDirection_injOn_lt (a : ∀ i, OrderedRoot (p i)) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) : Set.InjOn (pairDirection a) {ij | p ij.1 < p ij.2} := by
  intro ij hij kl hkl he
  rcases (pairDirection_eq_iff a hp hinj).mp he with h | h
  · exact h
  · subst ij
    exact (Nat.lt_asymm hkl hij).elim

/-- Exact finite fiber at a represented direction, even when the finite collection is asymmetric. -/
theorem pairDirection_fiber_eq_inter [DecidableEq ι] (a : ∀ i, OrderedRoot (p i))
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (s : Finset (ι × ι)) (kl : ι × ι) :
    s.filter (fun ij => pairDirection a ij = pairDirection a kl) = s ∩ {kl, kl.swap} := by
  ext ij
  simp only [Finset.mem_filter, pairDirection_eq_iff a hp hinj, Finset.mem_inter, Finset.mem_insert,
    Finset.mem_singleton]

theorem pairDirection_fiber_card_le_two (a : ∀ i, OrderedRoot (p i)) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (s : Finset (ι × ι)) (w : ℕ × ℕ) :
    (s.filter fun ij => pairDirection a ij = w).card ≤ 2 := by
  classical
  by_cases hx : (s.filter fun ij => pairDirection a ij = w).Nonempty
  · obtain ⟨kl, hk⟩ := hx
    have hw : pairDirection a kl = w := (Finset.mem_filter.mp hk).2
    rw [← hw, pairDirection_fiber_eq_inter a hp hinj]
    exact (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
  · simp [Finset.not_nonempty_iff_eq_empty.mp hx]

/-- In a full off-diagonal ensemble the two orientations both occur. -/
theorem offDiag_fiber_card (a : ∀ i, OrderedRoot (p i)) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (s : Finset ι) {ij : ι × ι} (hij : ij ∈ s.offDiag) :
    (s.offDiag.filter fun kl => pairDirection a kl = pairDirection a ij).card = 2 := by
  classical
  obtain ⟨hi, hj, hne⟩ := Finset.mem_offDiag.mp hij
  have hsub : {ij, ij.swap} ⊆ s.offDiag :=
    Finset.insert_subset_iff.mpr ⟨hij, Finset.singleton_subset_iff.mpr (Finset.mem_offDiag.mpr ⟨hj, hi, hne.symm⟩)⟩
  rw [pairDirection_fiber_eq_inter a hp hinj, Finset.inter_eq_right.mpr hsub]
  exact Finset.card_pair fun h => hne (congrArg Prod.fst h)

/-- Exactly `choose n 2` distinct positive primitive directions on `n` different prime labels. -/
theorem offDiag_image_card (a : ∀ i, OrderedRoot (p i)) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (s : Finset ι) :
    (s.offDiag.image (pairDirection a)).card = s.card.choose 2 := by
  classical
  calc
    _ = ((s.offDiag.image Sym2.mk.uncurry).image (unorderedDirection a)).card := by
      rw [Finset.image_image]; rfl
    _ = (s.offDiag.image Sym2.mk.uncurry).card :=
      Finset.card_image_of_injective _ (unorderedDirection_injective a hp hinj)
    _ = s.card.choose 2 := Sym2.card_image_offDiag s

end Families

/-- Norm and height bounds for direction coordinates from any common band of prime labels.
In particular, `[L,H]` for the labels gives `L/2 < d ≤ H` without any angular assumption. -/
theorem DirectionSpec.band_bounds {p q L H : ℕ} {w : ℕ × ℕ} (h : DirectionSpec p q w)
    (hLp : L ≤ p) (hLq : L ≤ q) (hpH : p ≤ H) (hqH : q ≤ H) :
    L ^ 2 ≤ minorD w.1 w.2 ∧ minorD w.1 w.2 ≤ H ^ 2 ∧ L < 2 * w.1 ∧ w.1 ≤ H := by
  have hlo : L ^ 2 ≤ minorD w.1 w.2 := by rw [h.norm_eq, sq]; exact Nat.mul_le_mul hLp hLq
  have hhi : minorD w.1 w.2 ≤ H ^ 2 := by rw [h.norm_eq, sq]; exact Nat.mul_le_mul hpH hqH
  have he := Nat.pow_lt_pow_left h.snd_lt_fst (by decide : 2 ≠ 0)
  have hg : minorD w.1 w.2 < (2 * w.1) ^ 2 := by
    rw [minorD, mul_pow]; omega
  have hd : w.1 ^ 2 ≤ minorD w.1 w.2 := Nat.le_add_right ..
  exact ⟨hlo, hhi, (Nat.pow_lt_pow_iff_left (by decide)).mp (hlo.trans_lt hg),
    (Nat.pow_le_pow_iff_left (by decide)).mp (hd.trans hhi)⟩

/-- The ensemble for a finite set `P`; no decidable search or canonical representation is needed. -/
def directionsOfRoots (P : Finset ℕ) (a : ∀ i : P, OrderedRoot (i : ℕ)) : Finset (ℕ × ℕ) :=
  P.attach.offDiag.image (pairDirection a)

theorem card_directionsOfRoots (P : Finset ℕ) (a : ∀ i : P, OrderedRoot (i : ℕ))
    (hp : ∀ p ∈ P, Nat.Prime p) : (directionsOfRoots P a).card = P.card.choose 2 := by
  simpa only [directionsOfRoots, Finset.card_attach] using
    offDiag_image_card a (fun i => hp i i.property) Subtype.val_injective P.attach

theorem mem_directionsOfRoots_iff (P : Finset ℕ) (a : ∀ i : P, OrderedRoot (i : ℕ)) {w : ℕ × ℕ} :
    w ∈ directionsOfRoots P a ↔ ∃ i j : P, (i : ℕ) < (j : ℕ) ∧ direction (a i) (a j) = w := by
  constructor
  · intro hw
    obtain ⟨⟨i, j⟩, hij, he⟩ := Finset.mem_image.mp hw
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => (Finset.mem_offDiag.mp hij).2.2 (Subtype.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, he⟩
    · exact ⟨j, i, h, (direction_swap (a i) (a j)).trans he⟩
  · rintro ⟨i, j, h, he⟩
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_offDiag.mpr
      ⟨P.mem_attach i, P.mem_attach j, fun hij => h.ne (congrArg Subtype.val hij)⟩, he⟩

/-- On a fixed family, even the norm alone separates the directions. -/
theorem norm_injOn_directionsOfRoots (P : Finset ℕ) (a : ∀ i : P, OrderedRoot (i : ℕ))
    (hp : ∀ p ∈ P, Nat.Prime p) : Set.InjOn (fun w : ℕ × ℕ => minorD w.1 w.2) (directionsOfRoots P a) := by
  intro w hw w' hw' h
  obtain ⟨i, j, hij, rfl⟩ := (mem_directionsOfRoots_iff P a).mp hw
  obtain ⟨k, l, hkl, rfl⟩ := (mem_directionsOfRoots_iff P a).mp hw'
  change (direction _ _).1 ^ 2 + (direction _ _).2 ^ 2 = (direction _ _).1 ^ 2 + (direction _ _).2 ^ 2 at h
  rw [direction_norm, direction_norm] at h
  rcases (prime_product_eq_iff (hp i i.property) (hp j j.property) (hp k k.property) (hp l l.property)).mp h with h' | h'
  · rw [show i = k from Subtype.ext h'.1, show j = l from Subtype.ext h'.2]
  · obtain ⟨hil, hjk⟩ := h'
    omega

/-- Ready-to-use finite output of any independent split-prime supply lemma. The
set has exact cardinality, distinct squared norms, and all the arithmetic certificates. -/
theorem exists_prime_directions (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (h1 : ∀ p ∈ P, (p : ZMod 4) = 1) :
    ∃ S : Finset (ℕ × ℕ), S.card = P.card.choose 2 ∧
      Set.InjOn (fun w : ℕ × ℕ => minorD w.1 w.2) (S : Set (ℕ × ℕ)) ∧
      ∀ w ∈ S, ∃ p ∈ P, ∃ q ∈ P, p < q ∧ DirectionSpec p q w := by
  let a (i : P) : OrderedRoot (i : ℕ) := chooseRoot i (hp i i.property) (h1 i i.property)
  refine ⟨directionsOfRoots P a, card_directionsOfRoots P a hp, norm_injOn_directionsOfRoots P a hp, ?_⟩
  intro w hw
  obtain ⟨i, j, hij, rfl⟩ := (mem_directionsOfRoots_iff P a).mp hw
  exact ⟨i, i.property, j, j.property, hij, direction_spec (a i) (a j) (hp i i.property) (hp j j.property) hij.ne⟩

end Erdos773.PrimeBand
