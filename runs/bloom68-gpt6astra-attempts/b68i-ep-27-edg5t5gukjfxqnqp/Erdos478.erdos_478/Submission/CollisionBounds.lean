import Submission.Moments

/-!
# A finite block bound for collision energy

For an arbitrary map on `range n`, Cauchy–Schwarz applied to the fibers of
`x ↦ x / H` bounds its energy by `(n / H + 1)` times the energy of the
refined map `x ↦ (x / H, f x)`. Equal-value pairs in a single block have
positive gap less than `H`, so their number is bounded by the sum of the
short-gap collision counts.

This is a generic finite combinatorial estimate. It can be combined with
separate bounds for factorial gap counts, but neither those bounds nor any
factorial-residue density limit or resolution of the main conjecture is
asserted here.
-/

set_option autoImplicit false

namespace Factorial478BlockEnergy

open Finset Factorial478Moments
open scoped BigOperators

variable {ι α κ : Type*} [DecidableEq α] [DecidableEq κ]

private theorem sq_eq_add_two_mul_choose_two (m : ℕ) :
    m ^ 2 = m + 2 * m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith

/-- Ordered collision energy is the diagonal plus twice the unordered
second collision moment. -/
theorem sum_sq_multiplicity_eq_card_add_two_collisionMoment
    (s : Finset ι) (f : ι → α) :
    (∑ a ∈ s.image f, multiplicity s f a ^ 2) =
      s.card + 2 * collisionMoment s f 2 := by
  calc
    _ = ∑ a ∈ s.image f,
        (multiplicity s f a + 2 * (multiplicity s f a).choose 2) := by
      apply sum_congr rfl
      intro a ha
      exact sq_eq_add_two_mul_choose_two _
    _ = collisionMoment s f 1 + 2 * collisionMoment s f 2 := by
      simp only [collisionMoment, Nat.choose_one_right, sum_add_distrib, mul_sum]
    _ = _ := by rw [collisionMoment_one]

/-- Refining a finite map by a label in `t` costs at most `t.card` in
collision energy. Empty label/value fibers contribute zero. -/
theorem sum_sq_multiplicity_le_card_mul_refinement
    (s : Finset ι) (f : ι → α) (b : ι → κ) (t : Finset κ)
    (hb : ∀ x ∈ s, b x ∈ t) :
    (∑ a ∈ s.image f, multiplicity s f a ^ 2) ≤
      t.card * ∑ v ∈ s.image (fun x => (b x, f x)),
        multiplicity s (fun x => (b x, f x)) v ^ 2 := by
  classical
  let g : ι → κ × α := fun x => (b x, f x)
  have hsplit (a : α) :
      multiplicity s f a = ∑ c ∈ t, multiplicity s g (c, a) := by
    have hmap : (s.filter (fun x => f x = a) : Set ι).MapsTo b t := by
      intro x hx
      exact hb x (mem_filter.mp hx).1
    rw [Factorial478Moments.multiplicity, card_eq_sum_card_fiberwise hmap]
    simp only [Factorial478Moments.multiplicity, g, filter_filter, Prod.mk.injEq, and_comm]
  have hsub : s.image g ⊆ t ×ˢ s.image f := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨hb x hx, mem_image_of_mem f hx⟩
  have hsum :
      (∑ a ∈ s.image f, ∑ c ∈ t, multiplicity s g (c, a) ^ 2) =
        ∑ v ∈ s.image g, multiplicity s g v ^ 2 := by
    rw [sum_comm, ← sum_product']
    symm
    apply sum_subset hsub
    intro v hv hnot
    have hz : multiplicity s g v = 0 := by
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro x hx heq
      exact hnot (mem_image.mpr ⟨x, hx, heq⟩)
    rw [hz]
    rfl
  calc
    _ ≤ ∑ a ∈ s.image f, t.card * ∑ c ∈ t, multiplicity s g (c, a) ^ 2 := by
      apply sum_le_sum
      intro a ha
      rw [hsplit a]
      exact sq_sum_le_card_mul_sum_sq
    _ = t.card * ∑ a ∈ s.image f, ∑ c ∈ t, multiplicity s g (c, a) ^ 2 := by
      rw [mul_sum]
    _ = _ := by rw [hsum]

/-- Two indices in the same positive-width quotient block differ by less
than the block width. -/
theorem gap_lt_of_div_eq {x h H : ℕ} (hH : 0 < H)
    (heq : x / H = (x + h) / H) : h < H := by
  have hx := Nat.mod_add_div x H
  have hy := Nat.mod_add_div (x + h) H
  have hmod := Nat.mod_lt (x + h) hH
  rw [heq] at hx
  omega

/-- The unordered collisions of the block-refined map are bounded by the
original map's collisions at positive gaps strictly less than `H`.
This also applies when `H > n`; the additional gap counts are empty. -/
theorem collisionMoment_div_refinement_le_short_gaps
    (n H : ℕ) (hH : 0 < H) (f : ℕ → α) :
    collisionMoment (range n) (fun x => (x / H, f x)) 2 ≤
      ∑ h ∈ Ico 1 H,
        ((range (n - h)).filter (fun x => f x = f (x + h))).card := by
  rw [collisionMoment_range_two_eq_sum_gaps]
  calc
    _ ≤ ∑ h ∈ Ico 1 H,
        ((range (n - h)).filter
          (fun x => (x / H, f x) = ((x + h) / H, f (x + h)))).card := by
      apply sum_le_sum_of_ne_zero
      intro h hh hne
      obtain ⟨x, hx⟩ := card_ne_zero.mp hne
      have heq := congrArg Prod.fst (mem_filter.mp hx).2
      exact mem_Ico.mpr ⟨(mem_Ico.mp hh).1, gap_lt_of_div_eq hH heq⟩
    _ ≤ _ := by
      apply sum_le_sum
      intro h hh
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,
        congrArg Prod.snd (mem_filter.mp hx).2⟩

/-- **Finite block-energy bound.** No arithmetic property of `f` is assumed.
All operations and both sides of the inequality are in `ℕ`. -/
theorem energy_le_block_mul_short_gaps
    (n H : ℕ) (hH : 0 < H) (f : ℕ → α) :
    (∑ a ∈ (range n).image f, multiplicity (range n) f a ^ 2) ≤
      (n / H + 1) * (n + 2 * ∑ h ∈ Ico 1 H,
        ((range (n - h)).filter (fun x => f x = f (x + h))).card) := by
  have hb : ∀ x ∈ range n, x / H ∈ range (n / H + 1) := by
    intro x hx
    exact mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (mem_range.mp hx))))
  calc
    _ ≤ (n / H + 1) *
        ∑ v ∈ (range n).image (fun x => (x / H, f x)),
          multiplicity (range n) (fun x => (x / H, f x)) v ^ 2 := by
      simpa only [card_range] using
        sum_sq_multiplicity_le_card_mul_refinement
          (range n) f (fun x => x / H) (range (n / H + 1)) hb
    _ = (n / H + 1) *
        (n + 2 * collisionMoment (range n) (fun x => (x / H, f x)) 2) := by
      rw [sum_sq_multiplicity_eq_card_add_two_collisionMoment, card_range]
    _ ≤ _ := Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2
        (collisionMoment_div_refinement_le_short_gaps n H hH f)) n)

end Factorial478BlockEnergy


/-!
# Unconditional bounds for actual factorial collisions

Positive-gap collisions are roots of a monic polynomial of the gap degree.
Together with the finite block inequality, this gives an unconditional
`O(p^(3/2))` collision-energy bound. This does not give the conjectural
linear collision asymptotics or determine the limiting image density.
-/

set_option autoImplicit false

namespace Factorial478GapBounds

open Finset Filter Factorial478Moments Factorial478BlockEnergy
open scoped BigOperators

/-- The gap polynomial has its expected degree, including the zero gap. -/
theorem gapPolynomial_natDegree (p h : ℕ) [Fact p.Prime] :
    (gapPolynomial p h).natDegree = h := by
  unfold gapPolynomial
  rw [show (1 : Polynomial (ZMod p)) = Polynomial.C 1 by simp,
    Polynomial.natDegree_sub_C]
  rw [Polynomial.natDegree_prod_of_monic _ _
    (fun _ _ => Polynomial.monic_X_add_C _)]
  simp only [Polynomial.natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]

/-- In positive degree the gap polynomial is not the zero polynomial. -/
theorem gapPolynomial_ne_zero (p h : ℕ) [Fact p.Prime] (hh : 0 < h) :
    gapPolynomial p h ≠ 0 := by
  intro hz
  have hd := gapPolynomial_natDegree p h
  rw [hz, Polynomial.natDegree_zero] at hd
  omega

/-- There are at most `h` distinct roots of a positive-gap equation. -/
theorem gapRootCount_le (p h : ℕ) [Fact p.Prime] (hh : 0 < h) :
    gapRootCount p h ≤ h := by
  calc
    gapRootCount p h ≤ (gapPolynomial p h).natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro x hx
      apply (Polynomial.mem_roots (gapPolynomial_ne_zero p h hh)).mpr
      change (gapPolynomial p h).eval x = 0
      rw [gapPolynomial_eval]
      exact sub_eq_zero.mpr (mem_filter.mp hx).2
    _ = h := gapPolynomial_natDegree p h

/-- The exact gap parametrization also bounds the count by the number of
nonwrapped starts. -/
theorem gapRootCount_le_sub (p h : ℕ) [Fact p.Prime] :
    gapRootCount p h ≤ p - h := by
  rw [← factorial_gap_count_eq_rootCount]
  exact (card_filter_le _ _).trans_eq (card_range _)

/-- A direct bound on actual factorial collisions with a prescribed gap. -/
theorem factorial_gap_count_le (p h : ℕ) [Fact p.Prime] (hh : 0 < h) :
    ((range (p - h)).filter
      (fun x => x.factorial % p = (x + h).factorial % p)).card ≤ h := by
  rw [factorial_gap_count_eq_rootCount]
  exact gapRootCount_le p h hh

/-- Twice the sum of the positive gaps smaller than `H`. -/
private theorem two_mul_sum_Ico_id (H : ℕ) :
    2 * ∑ h ∈ Ico 1 H, h = H * (H - 1) := by
  have heq : (∑ h ∈ Ico 1 H, h) = ∑ h ∈ range H, h := by
    apply sum_subset
    · intro x hx
      exact mem_range.mpr (mem_Ico.mp hx).2
    · intro x hx hn
      have hz : x = 0 := by
        have hlt := mem_range.mp hx
        simp only [mem_Ico, not_and, not_lt] at hn
        omega
      exact hz
  rw [heq, mul_comm, sum_range_id_mul_two]

/-- An aggregate short-return bound, uniform in both the prime and cutoff. -/
theorem two_mul_short_gap_sum_le (p H : ℕ) [Fact p.Prime] :
    2 * (∑ h ∈ Ico 1 H, gapRootCount p h) ≤ H * (H - 1) := by
  calc
    _ ≤ 2 * ∑ h ∈ Ico 1 H, h := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro h hh
      exact gapRootCount_le p h (mem_Ico.mp hh).1
    _ = _ := two_mul_sum_Ico_id H

/-- Ordered collision energy, with all `p` indices `0,...,p-1` retained. -/
def factorialEnergy (p : ℕ) : ℕ :=
  ∑ a ∈ (range p).image (fun n => n.factorial % p),
    multiplicity (range p) (fun n => n.factorial % p) a ^ 2

/-- The diagonal contributes `p`, and each unordered collision contributes twice. -/
theorem factorialEnergy_eq (p : ℕ) :
    factorialEnergy p = p + 2 * factorialMoment p 2 := by
  simpa only [factorialEnergy, factorialMoment, card_range] using
    sum_sq_multiplicity_eq_card_add_two_collisionMoment
      (range p) (fun n => n.factorial % p)

/-- The unconditional, finite block estimate for the actual factorial map. -/
theorem factorialEnergy_le_block (p H : ℕ) [Fact p.Prime] (hH : 0 < H) :
    factorialEnergy p ≤ (p / H + 1) * (p + H * (H - 1)) := by
  calc
    _ ≤ (p / H + 1) * (p + 2 * ∑ h ∈ Ico 1 H,
        ((range (p - h)).filter
          (fun x => x.factorial % p = (x + h).factorial % p)).card) :=
      energy_le_block_mul_short_gaps p H hH (fun n => n.factorial % p)
    _ = (p / H + 1) * (p + 2 * ∑ h ∈ Ico 1 H, gapRootCount p h) := by
      simp_rw [factorial_gap_count_eq_rootCount]
    _ ≤ _ := Nat.mul_le_mul_left _
      (Nat.add_le_add_left (two_mul_short_gap_sum_le p H) _)

/-- Choosing an integer square-root block width gives an explicit
`O(p^(3/2))` bound without any asymptotic hypothesis. -/
theorem factorialEnergy_le_sqrt (p : ℕ) [Fact p.Prime] :
    factorialEnergy p ≤ (p.sqrt + 1) * (p + p.sqrt * (p.sqrt + 1)) := by
  have hdiv : p / (p.sqrt + 1) + 1 ≤ p.sqrt + 1 := by
    have hlt : p / (p.sqrt + 1) < p.sqrt + 1 :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (Nat.lt_succ_sqrt p)
    omega
  have he := factorialEnergy_le_block p (p.sqrt + 1) (Nat.succ_pos _)
  simp only [Nat.add_sub_cancel] at he
  have he' : factorialEnergy p ≤ (p / (p.sqrt + 1) + 1) *
      (p + p.sqrt * (p.sqrt + 1)) := by
    simpa only [mul_comm] using he
  exact he'.trans (Nat.mul_le_mul_right _ hdiv)

/-- A real-valued form of the square-root block bound, with an explicit
lower-order error. -/
theorem factorialEnergy_le_real_sqrt (p : ℕ) [Fact p.Prime] :
    (factorialEnergy p : ℝ) ≤
      (Real.sqrt p + 1) * (2 * p + Real.sqrt p) := by
  have he : (factorialEnergy p : ℝ) ≤
      ((p.sqrt : ℝ) + 1) * (p + (p.sqrt : ℝ) * ((p.sqrt : ℝ) + 1)) := by
    exact_mod_cast factorialEnergy_le_sqrt p
  have hs : (p.sqrt : ℝ) ≤ Real.sqrt p := Real.nat_sqrt_le_real_sqrt
  have hs2 : (p.sqrt : ℝ) ^ 2 ≤ p := by exact_mod_cast Nat.sqrt_le' p
  exact he.trans (mul_le_mul (by linarith)
    (by nlinarith) (by positivity) (by positivity))

/-- In particular the ordered energy is bounded by `6 p sqrt(p)` at every prime. -/
theorem factorialEnergy_le_six_mul (p : ℕ) [Fact p.Prime] :
    (factorialEnergy p : ℝ) ≤ 6 * p * Real.sqrt p := by
  have hp : (1 : ℝ) ≤ p := by
    exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hr : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr hp
  have hrsq : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  have h1 : (p : ℝ) ≤ p * Real.sqrt p := by nlinarith
  have h2 : Real.sqrt p ≤ p * Real.sqrt p := by nlinarith
  have he := factorialEnergy_le_real_sqrt p
  nlinarith

/-- Two independent uniform factorial indices collide with probability at most
`6 / sqrt(p)`. The estimate tends to zero but is much weaker than the
conjectural probability asymptotic `2 / p`. -/
theorem factorialEnergy_div_sq_le (p : ℕ) [Fact p.Prime] :
    (factorialEnergy p : ℝ) / (p : ℝ) ^ 2 ≤ 6 / Real.sqrt p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hrsq : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp.le
  rw [div_le_div_iff₀ (sq_pos_of_pos hp) hr]
  calc
    _ ≤ (6 * p * Real.sqrt p) * Real.sqrt p :=
      mul_le_mul_of_nonneg_right (factorialEnergy_le_six_mul p) hr.le
    _ = (6 * p) * (Real.sqrt p) ^ 2 := by ring
    _ = 6 * (p : ℝ) ^ 2 := by rw [hrsq]; ring

/-- An unconditional vanishing-probability result along the prime filter.
It does not identify the normalized image cardinality. -/
theorem tendsto_factorialEnergy_div_sq_zero :
    Tendsto (fun p : ℕ => (factorialEnergy p : ℝ) / (p : ℝ) ^ 2)
      (atTop ⊓ principal {p : ℕ | p.Prime}) (nhds 0) := by
  have hb : Tendsto (fun p : ℕ => (6 : ℝ) / Real.sqrt p) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hprime : ∀ᶠ p in (atTop ⊓ principal {p : ℕ | p.Prime}), p.Prime :=
    Eventually.filter_mono inf_le_right (by simp)
  apply squeeze_zero' (Eventually.of_forall (fun p => by positivity)) ?_
    (hb.mono_left inf_le_left)
  filter_upwards [hprime] with p hp
  let : Fact p.Prime := ⟨hp⟩
  exact factorialEnergy_div_sq_le p

/-- The unordered second collision moment is also subquadratic. This is not
the still-unproved linear asymptotic `C₂(p) ~ p/2`. -/
theorem tendsto_factorialMoment_two_div_sq_zero :
    Tendsto (fun p : ℕ => (factorialMoment p 2 : ℝ) / (p : ℝ) ^ 2)
      (atTop ⊓ principal {p : ℕ | p.Prime}) (nhds 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun p => by positivity)) ?_
    tendsto_factorialEnergy_div_sq_zero
  apply Eventually.of_forall
  intro p
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have he := factorialEnergy_eq p
  exact_mod_cast (show factorialMoment p 2 ≤ factorialEnergy p by omega)

end Factorial478GapBounds
