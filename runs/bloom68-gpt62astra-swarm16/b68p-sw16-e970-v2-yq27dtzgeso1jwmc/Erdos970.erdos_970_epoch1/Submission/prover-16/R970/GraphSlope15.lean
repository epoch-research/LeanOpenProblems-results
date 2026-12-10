import Mathlib

/-!
# Finite arithmetic on a rational graph

For the reduced rational `a/b`, the physical graph equation is `b*x = a + k*P`.
We first parameterize each `k`-fibre by `P = P₀ + b*h`, `x = X₀ + k*h` over
`ℤ`. We then work modulo a prime `p`: a physical hit is transferred only when
`p ∤ P`. The *synthetic* right-hand sides, by contrast, are defined for the
entire period (in particular, inversion in `ZMod p` sends zero to zero).

* `prime_graph_hit_iff` is the transfer at a genuine graph point.
* `sum_rhs_eq_common` and `siteWordEquiv` are the two complete-period laws.
  The first needs an admissible `k`; the second varies over *all* `k`.
* `holds_single_bin` / `exists_holds_iff` classify simultaneous fibre tests;
  `fixed_single_bin` / `exists_fixedHolds_iff` do the same for the second stage.
* `fibre_discrepancy`, `card_fibre_le`, and `card_admissibleKs_le` give the
  interval error, the fibre length bound, and the bound on the number of fibres.

Use `open scoped Erdos970.GraphSlope` for the primality instance on `Nat.Primes`
when forming sums over `Word S` in a client.
-/

namespace Erdos970.GraphSlope

open Finset

/-! ## Exact integer coordinates -/

/-- The least nonnegative representative of `-a/k` modulo a positive `b`, for
`k` coprime to `b`. In particular this is zero for `b = 1`. -/
def baseP (a b k : ℤ) : ℤ := (-a * Int.gcdA k b) % b

/-- Integer quotient *before* reduction at a small prime, including at primes dividing `b`. -/
def baseX (a b k : ℤ) : ℤ := (a + k * baseP a b k) / b

/-- Slope in the `k`-progression. -/
def slope (a b k h : ℤ) : ℤ := baseP a b k + b * h

/-- Ordinate in the `k`-progression. -/
def point (a b k h : ℤ) : ℤ := baseX a b k + k * h

@[simp] theorem baseP_one (a k : ℤ) : baseP a 1 k = 0 := by simp [baseP]

theorem baseP_mem {a b k : ℤ} (hb : 0 < b) : 0 ≤ baseP a b k ∧ baseP a b k < b :=
  ⟨Int.emod_nonneg _ hb.ne', Int.emod_lt_of_pos _ hb⟩

theorem baseP_dvd (a : ℤ) {b k : ℤ} (hk : IsCoprime k b) : b ∣ a + k * baseP a b k := by
  have hg := Int.gcd_eq_gcd_ab k b
  rw [Int.isCoprime_iff_gcd_eq_one.mp hk, Nat.cast_one] at hg
  refine ⟨a * k.gcdB b - k * ((-a * k.gcdA b) / b), ?_⟩
  unfold baseP
  linear_combination k * Int.emod_add_mul_ediv (-a * k.gcdA b) b + a * hg

theorem base_eq (a : ℤ) {b k : ℤ} (hk : IsCoprime k b) :
    b * baseX a b k = a + k * baseP a b k := Int.mul_ediv_cancel_of_dvd (baseP_dvd a hk)

theorem graph_eq (a : ℤ) {b k : ℤ} (hk : IsCoprime k b) (h : ℤ) :
    b * point a b k h = a + k * slope a b k h := by
  unfold point slope
  linear_combination base_eq a hk

theorem point_eq_quotient (a : ℤ) {b k : ℤ} (hb : b ≠ 0) (hk : IsCoprime k b) (h : ℤ) :
    point a b k h = (a + k * slope a b k h) / b := by
  rw [← graph_eq a hk, Int.mul_ediv_cancel_left _ hb]

/-- Reducedness forces *both* `k` and `P` to be units modulo the denominator. -/
theorem coprime_of_graph {a b k P x : ℤ} (hab : IsCoprime a b) (hx : b*x = a + k*P) :
    IsCoprime k b ∧ IsCoprime P b := by
  obtain ⟨s, t, hst⟩ := hab
  apply (IsCoprime.mul_left_iff (x := k) (y := P)).mp
  refine ⟨-s, t + s*x, ?_⟩
  linear_combination hst + s * hx

/-- For each admissible `k` the integrality test on `P` is exactly one progression. -/
theorem integral_iff_dvd_sub (a : ℤ) {b k : ℤ} (hk : IsCoprime k b) (P : ℤ) :
    b ∣ a + k * P ↔ b ∣ P - baseP a b k := by
  have h0 := baseP_dvd a hk
  constructor
  · intro h
    apply hk.symm.dvd_of_dvd_mul_left
    convert dvd_sub h h0 using 1; ring
  · intro h
    rw [show a + k*P = (a+k*baseP a b k) + k*(P-baseP a b k) by ring]
    exact dvd_add h0 (dvd_mul_of_dvd_right h k)

private theorem recover_k {a b k P x : ℤ} (hP : P ≠ 0) (hx : b*x = a + k*P) :
    (b*x-a) / P = k := by
  rw [show b*x-a = k*P by linarith only [hx], Int.mul_ediv_cancel _ hP]

/-- Arithmetic inverse to `(k,h) ↦ (slope,point)`. No squarefreeness or
primality of `P` is required. -/
theorem graph_coordinates {a b P x : ℤ} (hab : IsCoprime a b) (hb : b ≠ 0)
    (hd : P ∣ b*x - a) :
    let k := (b*x-a) / P
    let h := (P-baseP a b k) / b
    IsCoprime k b ∧ P = slope a b k h ∧ x = point a b k h := by
  dsimp only
  set k := (b*x-a) / P
  have he : b*x = a + k*P := by linarith only [Int.ediv_mul_cancel hd]
  have hk := (coprime_of_graph hab he).1
  have hd' := (integral_iff_dvd_sub a hk P).mp (show b ∣ a + k*P from ⟨x, he.symm⟩)
  have hP : P = slope a b k ((P - baseP a b k) / b) := by
    unfold slope
    rw [Int.mul_ediv_cancel_of_dvd hd']; ring
  refine ⟨hk, hP, mul_left_cancel₀ hb ?_⟩
  rw [he, graph_eq a hk, ← hP]

/-- A genuine graph point with nonzero slope has exactly one admissible pair
of integer coordinates; conversely every such pair gives a graph point. -/
theorem graph_iff_unique_coordinates {a b P x : ℤ} (hab : IsCoprime a b) (hb : b ≠ 0)
    (hP : P ≠ 0) :
    P ∣ b*x - a ↔ ∃! t : ℤ × ℤ, IsCoprime t.1 b ∧ P = slope a b t.1 t.2 ∧
      x = point a b t.1 t.2 := by
  constructor
  · intro hd
    let k := (b*x-a)/P
    let h := (P-baseP a b k)/b
    refine ⟨(k,h), graph_coordinates hab hb hd, ?_⟩
    rintro ⟨k',h'⟩ ⟨hk', hp', hx'⟩
    dsimp only at hk' hp' hx'
    have he : b*x = a + k'*P := by rw [hx', hp', graph_eq a hk']
    have hkk : k = k' := recover_k hP he
    subst k'
    refine Prod.ext (by rfl) ?_
    change h' = (P - baseP a b k) / b
    rw [hp']; simp [slope, Int.mul_ediv_cancel_left _ hb]
  · rintro ⟨⟨k,h⟩, ⟨hk, hp, hx⟩, _⟩
    refine ⟨k, ?_⟩
    dsimp only at hk hp hx
    rw [hx, hp, graph_eq a hk]; ring

/-- Canonical physical representative of `a/b` modulo a positive slope `P`. -/
def graphX (a b P : ℤ) : ℤ := baseP (-a) P b

theorem graphX_dvd (a : ℤ) {b P : ℤ} (hbP : IsCoprime b P) : P ∣ b * graphX a b P - a := by
  simpa only [graphX, sub_eq_neg_add] using baseP_dvd (-a) hbP

/-- Existence and uniqueness of the representative in `[0,P)`. -/
theorem graphX_unique {a b P x : ℤ} (hP : 0 < P) (hbP : IsCoprime b P) :
    0 ≤ x ∧ x < P ∧ P ∣ b*x - a ↔ x = graphX a b P := by
  obtain ⟨hx₀,hxP⟩ := baseP_mem (a := -a) (k := b) hP
  constructor
  · rintro ⟨hx,hlt,hd⟩
    have hm := Int.modEq_iff_dvd.mpr ((integral_iff_dvd_sub (-a) hbP x).mp
      (by simpa only [sub_eq_neg_add] using hd))
    exact (show baseP (-a) P b = x by
      simpa only [Int.ModEq, Int.emod_eq_of_lt hx₀ hxP, Int.emod_eq_of_lt hx hlt] using hm).symm
  · rintro rfl; exact ⟨hx₀,hxP,graphX_dvd a hbP⟩

/-- On a genuine prime slope `P ∤ b`, `graphX` really is the modular quotient
`a/b` in `ZMod P`. -/
theorem graphX_cast {P : ℕ} [Fact P.Prime] {a b : ℤ} (hb : ¬ (P : ℤ) ∣ b) :
    (graphX a b P : ZMod P) = (a : ZMod P) / (b : ZMod P) := by
  have hp : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hbP := (hp.irreducible.coprime_iff_not_dvd.mpr hb).symm
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mpr (graphX_dvd a hbP)
  rw [Int.cast_sub, Int.cast_mul, sub_eq_zero] at he
  rw [eq_div_iff (mt (ZMod.intCast_zmod_eq_zero_iff_dvd b P).mp hb), mul_comm]
  exact he

/-! ## Physical and synthetic hit tests -/

/-- Local coefficient of `j`: never zero at any prime. -/
def step (p : ℕ) (b : ℤ) : ZMod p := if (b : ZMod p) = 0 then 1 else b

theorem step_ne_zero (p : ℕ) [Fact p.Prime] (b : ℤ) : step p b ≠ 0 := by
  by_cases h : (b : ZMod p) = 0 <;> simp [step, h]

/-- The right-hand side on a whole `h`-period. The prime-to-`b` branch
uses the *total* inverse, with inverse of zero equal to zero. -/
def rhs (p : ℕ) (a b k : ℤ) (c h : ZMod p) : ZMod p :=
  if (b : ZMod p) = 0 then
    k + (c - (baseX a b k : ZMod p) - k * h) * (baseP a b k : ZMod p)⁻¹
  else (b * c - a) * ((baseP a b k : ZMod p) + b * h)⁻¹

/-- At a prime away from `b` and `P`, multiply the physical hit by `b`,
then divide by `P` in the residue field. -/
theorem hit_off_den {p : ℕ} [Fact p.Prime] {a b k P x : ℤ} (hx : b*x = a+k*P)
    (hb : (b : ZMod p) ≠ 0) (hP : (P : ZMod p) ≠ 0) (c j : ZMod p) :
    (x : ZMod p) + P*j = c ↔ (k : ZMod p) + b*j = (b*c-a) * (P : ZMod p)⁻¹ := by
  have he : (b : ZMod p)*x = a+k*P := by
    simpa only [Int.cast_mul, Int.cast_add] using congrArg (Int.cast : ℤ → ZMod p) hx
  rw [eq_mul_inv_iff_mul_eq₀ hP]
  constructor
  · intro e
    linear_combination (b : ZMod p)*e - he
  · intro e
    apply mul_left_cancel₀ hb
    linear_combination e + he

/-- At a prime of `b`, the quotient is computed over the integers first;
only `P₀` is inverted in `ZMod p`. -/
theorem hit_on_den {p : ℕ} [Fact p.Prime] {a b k : ℤ} (hb : (b : ZMod p) = 0)
    (h₀ : (baseP a b k : ZMod p) ≠ 0) (h : ℤ) (c j : ZMod p) :
    (point a b k h : ZMod p) + (slope a b k h : ZMod p)*j = c ↔
    (k : ZMod p) + j = k + (c - (baseX a b k : ZMod p) - k*h) / (baseP a b k : ZMod p) := by
  rw [add_right_inj, eq_div_iff h₀]
  simp only [point, slope, Int.cast_add, Int.cast_mul, hb, zero_mul, add_zero]
  constructor <;> intro e <;> linear_combination e

/-- Uniform statement for all physical prime tests. No equivalence with
physical hits is asserted at a singular synthetic slope `P = 0` modulo `p`. -/
theorem physical_hit_iff {p : ℕ} [Fact p.Prime] {a b k : ℤ} (hk : IsCoprime k b)
    (h : ℤ) (hP : (slope a b k h : ZMod p) ≠ 0) (c j : ZMod p) :
    (point a b k h : ZMod p) + (slope a b k h : ZMod p)*j = c ↔
      (k : ZMod p) + step p b * j = rhs p a b k c h := by
  by_cases hb : (b : ZMod p) = 0
  · have h₀ : (baseP a b k : ZMod p) ≠ 0 := by simpa [slope, hb] using hP
    simpa only [step, rhs, hb, if_true, one_mul, div_eq_mul_inv] using
      hit_on_den hb h₀ h c j
  · simpa only [step, rhs, if_neg hb, slope, Int.cast_add, Int.cast_mul] using
      hit_off_den (graph_eq a hk h) hb hP c j

/-- The preceding test in the original variables for a genuine prime slope.
The caller supplies the literal graph divisibility, not a modular division by `b`. -/
theorem prime_graph_hit_iff {p P : ℕ} [Fact p.Prime] (hpP : p < P) (hP : P.Prime)
    {a b x : ℤ} (hab : IsCoprime a b) (hb : b ≠ 0) (hd : (P : ℤ) ∣ b*x - a)
    (c j : ZMod p) :
    let k := (b*x-a)/(P : ℤ)
    let h := ((P : ℤ)-baseP a b k)/b
    (x : ZMod p) + (P : ZMod p)*j = c ↔ (k : ZMod p) + step p b*j = rhs p a b k c h := by
  let k := (b*x-a)/(P : ℤ)
  let h := ((P : ℤ)-baseP a b k)/b
  obtain ⟨hk, hs, hx⟩ := graph_coordinates hab hb hd
  have hp0 : (P : ZMod p) ≠ 0 := fun he => (hP.eq_one_or_self_of_dvd p
    ((ZMod.natCast_eq_zero_iff ..).mp he)).elim (Fact.out (p := p.Prime)).ne_one hpP.ne
  have hs' : (P : ZMod p) = (slope a b k h : ZMod p) := by
    simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ZMod p) hs
  change (x : ZMod p) + (P : ZMod p)*j = c ↔ (k : ZMod p) + step p b*j = rhs p a b k c h
  rw [show (x : ZMod p) = (point a b k h : ZMod p) by exact congrArg (Int.cast : ℤ → ZMod p) hx, hs']
  exact physical_hit_iff hk h (hs' ▸ hp0) c j

/-! ## Complete-period laws, without probability

A coordinate is frozen exactly when `p ∤ b` and `b*c = a`. The frozen set
depends on the labels and on `a,b`, **not** on the admissible `k`.
-/

/-- An aligned (frozen) coordinate. -/
def Aligned (p : ℕ) (a b : ℤ) (c : ZMod p) : Prop :=
  (b : ZMod p) ≠ 0 ∧ (b * c - a : ZMod p) = 0

instance (p : ℕ) (a b : ℤ) (c : ZMod p) : Decidable (Aligned p a b c) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem rhs_of_aligned {p : ℕ} {a b : ℤ} {c : ZMod p} (hc : Aligned p a b c)
    (k : ℤ) (h : ZMod p) : rhs p a b k c h = 0 := by simp [rhs, hc.1, hc.2]

private theorem unit_at_den {p : ℕ} [Fact p.Prime] {b t : ℤ} (ht : IsCoprime t b)
    (hb : (b : ZMod p) = 0) : (t : ZMod p) ≠ 0 := by
  obtain ⟨u,v,he⟩ := ht.map (Int.castRingHom (ZMod p))
  intro hz
  simp [hb, hz] at he

/-- Every non-frozen right-hand side is literally a permutation of all `h mod p`,
not just of the samples with nonzero `P mod p`. -/
theorem rhs_eq_perm {p : ℕ} [Fact p.Prime] {a b k : ℤ} (hab : IsCoprime a b)
    (hk : IsCoprime k b) (c : ZMod p) (hc : ¬ Aligned p a b c) :
    ∃ e : Equiv.Perm (ZMod p), ∀ h, rhs p a b k c h = e h := by
  by_cases hb : (b : ZMod p) = 0
  · have h₀ := unit_at_den (coprime_of_graph hab (base_eq a hk)).2 hb
    let e := (Equiv.mulLeft₀ (k : ZMod p) (unit_at_den hk hb)).trans <|
      (Equiv.subLeft (c - (baseX a b k : ZMod p))).trans <|
      (Equiv.mulRight₀ _ (inv_ne_zero h₀)).trans (Equiv.addLeft (k : ZMod p))
    exact ⟨e, fun h => by rw [rhs, if_pos hb]; rfl⟩
  · have ht : (b*c - a : ZMod p) ≠ 0 := fun hz => hc ⟨hb, hz⟩
    let e := (Equiv.mulLeft₀ _ hb).trans <| (Equiv.addLeft (baseP a b k : ZMod p)).trans <|
      (Equiv.inv (ZMod p)).trans (Equiv.mulLeft₀ _ ht)
    exact ⟨e, fun h => by rw [rhs, if_neg hb]; rfl⟩

/-- Common model: a specified zero at aligned coordinates, otherwise the argument itself. -/
def common (p : ℕ) (a b : ℤ) (c z : ZMod p) : ZMod p := if Aligned p a b c then 0 else z

private theorem rhs_eq_common_perm {p : ℕ} [Fact p.Prime] {a b k : ℤ}
    (hab : IsCoprime a b) (hk : IsCoprime k b) (c : ZMod p) :
    ∃ e : Equiv.Perm (ZMod p), ∀ h, rhs p a b k c h = common p a b c (e h) := by
  by_cases hc : Aligned p a b c
  · exact ⟨Equiv.refl _, fun h => by simp [common, hc, rhs_of_aligned hc]⟩
  · simpa only [common, if_neg hc] using rhs_eq_perm hab hk c hc

scoped instance primeFact (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- One residue coordinate for each prime in a finite set, with no repeated primes. -/
abbrev Word (S : Finset Nat.Primes) := (p : S) → ZMod (p : ℕ)

/-- Product of the primes, including the empty product `1`. -/
def period (S : Finset Nat.Primes) : ℕ := ∏ p : S, (p : ℕ)

theorem period_eq (S : Finset Nat.Primes) : period S = ∏ p ∈ S, (p : ℕ) :=
  Finset.prod_coe_sort S _

instance (S : Finset Nat.Primes) : NeZero (period S) :=
  NeZero.of_pos (Finset.prod_pos fun p _ => p.val.property.pos)

/-- The Chinese remainder isomorphism for a finite prime set. -/
noncomputable def crt (S : Finset Nat.Primes) : ZMod (period S) ≃+* Word S :=
  ZMod.prodEquivPi (fun p : S => (p : ℕ)) fun i j hij =>
    (Nat.coprime_primes i.val.property j.val.property).mpr
      (fun e => hij (Subtype.ext (Subtype.ext e)))

@[simp] theorem crt_int (S : Finset Nat.Primes) (h : ℤ) (p : S) :
    crt S (h : ZMod (period S)) p = (h : ZMod (p : ℕ)) := by rw [map_intCast]; rfl

/-- Conditional law for arbitrary (even joint) observables: summing in `h` over
one actual CRT period gives the *same* sum over freely chosen residues with
the aligned coordinates set to zero, for every `k` coprime to `b`. -/
theorem sum_rhs_eq_common {M : Type*} [AddCommMonoid M] (S : Finset Nat.Primes)
    {a b k : ℤ} (hab : IsCoprime a b) (hk : IsCoprime k b) (c : Word S) (F : Word S → M) :
    (∑ h : ZMod (period S), F (fun p => rhs (p : ℕ) a b k (c p) (crt S h p))) =
      ∑ z : Word S, F (fun p => common (p : ℕ) a b (c p) (z p)) := by
  classical
  choose e he using fun p : S => rhs_eq_common_perm hab hk (c p)
  let E := (crt S).toEquiv.trans (Equiv.piCongrRight e)
  have hform (i : ZMod (period S)) (p : S) : E i p = (e p) (crt S i p) := rfl
  simpa only [he, hform] using E.sum_comp (fun z : Word S => F (fun p => common _ a b (c p) (z p)))

/-- Given a full right-hand side `ξ`, the unique local bin for `j` as a function of `k`. -/
def siteBin (p : ℕ) (b : ℤ) (ξ k : ZMod p) : ZMod p := (ξ-k) * (step p b)⁻¹

theorem hit_iff_siteBin {p : ℕ} [Fact p.Prime] (b : ℤ) (k j ξ : ZMod p) :
    k + step p b*j = ξ ↔ j = siteBin p b ξ k := by
  rw [siteBin, eq_mul_inv_iff_mul_eq₀ (step_ne_zero p b)]
  constructor <;> intro e <;> linear_combination e

/-- Second transfer: for *fixed* `ξ`, varying `k` over a full unrestricted
integer period permutes the entire word of site bins, including at aligned primes. -/
noncomputable def siteWordEquiv (S : Finset Nat.Primes) (b : ℤ) (ξ : Word S) :
    ZMod (period S) ≃ Word S :=
  (crt S).toEquiv.trans <| Equiv.piCongrRight fun p : S =>
    (Equiv.subLeft (ξ p)).trans (Equiv.mulRight₀ _ (inv_ne_zero (step_ne_zero _ b)))

@[simp] theorem siteWordEquiv_apply (S : Finset Nat.Primes) (b : ℤ) (ξ : Word S)
    (k : ZMod (period S)) (p : S) :
    siteWordEquiv S b ξ k p = siteBin (p : ℕ) b (ξ p) (crt S k p) := rfl

theorem sum_siteBins {M : Type*} [AddCommMonoid M] (S : Finset Nat.Primes) (b : ℤ)
    (ξ : Word S) (F : Word S → M) :
    (∑ k : ZMod (period S), F (fun p => siteBin (p : ℕ) b (ξ p) (crt S k p))) =
      ∑ z : Word S, F z := (siteWordEquiv S b ξ).sum_comp F

/-! ## Integer preimages of intersections of fibre tests

`D p` is the set of right-hand sides demanded at `p`; all demands are
simultaneous. Thus the interface also covers repeated occurrences of a
prime in different site tests, with no compatibility assumption hidden.
-/

abbrev Labels := (p : Nat.Primes) → ZMod (p : ℕ)
abbrev Demands := (p : Nat.Primes) → Finset (ZMod (p : ℕ))

def Holds (S : Finset Nat.Primes) (a b k : ℤ) (c : Labels) (D : Demands) (h : ℤ) : Prop :=
  ∀ p ∈ S, ∀ z ∈ D p, rhs (p : ℕ) a b k (c p) (h : ZMod (p : ℕ)) = z

/-- Conflicting demands at a single prime and nonzero demands at a frozen
prime are the only obstructions. -/
def Compatible (S : Finset Nat.Primes) (a b : ℤ) (c : Labels) (D : Demands) : Prop :=
  ∀ p ∈ S, (D p : Set (ZMod (p : ℕ))).Subsingleton ∧
    (Aligned (p : ℕ) a b (c p) → ∀ z ∈ D p, z = 0)

/-- The effective modulus uses only non-frozen primes with a nonempty demand. -/
def active (S : Finset Nat.Primes) (a b : ℤ) (c : Labels) (D : Demands) : Finset Nat.Primes :=
  S.filter (fun p => (D p).Nonempty ∧ ¬ Aligned (p : ℕ) a b (c p))

theorem compatible_of_holds {S : Finset Nat.Primes} {a b k h : ℤ} {c : Labels} {D : Demands}
    (hh : Holds S a b k c D h) : Compatible S a b c D := by
  intro p hp
  exact ⟨fun x hx y hy => (hh p hp x hx).symm.trans (hh p hp y hy),
    fun ha z hz => (hh p hp z hz).symm.trans (rhs_of_aligned ha k h)⟩

/-- In the compatible case there is a **single bin on the integer `h`-axis**
modulo the product of precisely the active primes. In particular the bin
is vacuous if there are no active primes (its modulus is `1`). -/
theorem holds_single_bin {S : Finset Nat.Primes} {a b k : ℤ} (hab : IsCoprime a b)
    (hk : IsCoprime k b) {c : Labels} {D : Demands} (hD : Compatible S a b c D) :
    ∃ r : ZMod (period (active S a b c D)), ∀ h : ℤ,
      Holds S a b k c D h ↔ (h : ZMod (period (active S a b c D))) = r := by
  classical
  let T := active S a b c D
  have hlocal (p : T) : ∃ u : ZMod (p : ℕ), ∀ v : ZMod (p : ℕ),
      (∀ z ∈ D p.val, rhs (p : ℕ) a b k (c p.val) v = z) ↔ v = u := by
    obtain ⟨hp, ⟨w, hw⟩, ha⟩ := mem_filter.mp p.property
    obtain ⟨e, he⟩ := rhs_eq_perm hab hk (c p.val) ha
    refine ⟨e.symm w, fun v => ?_⟩
    rw [e.eq_symm_apply, ← he]
    exact ⟨fun hv => hv w hw, fun hv z hz => hv.trans ((hD p.val hp).1 hw hz)⟩
  choose u hu using hlocal
  refine ⟨(crt T).symm u, fun h => ?_⟩
  rw [← (crt T).injective.eq_iff, (crt T).apply_symm_apply]
  constructor
  · intro hf
    funext p
    rw [crt_int, ← hu]
    exact hf _ (mem_filter.mp p.property).1
  · intro he p hp z hz
    by_cases ha : Aligned (p : ℕ) a b (c p)
    · rw [rhs_of_aligned ha, (hD p hp).2 ha z hz]
    · let q : T := ⟨p, mem_filter.mpr ⟨hp, ⟨z,hz⟩, ha⟩⟩
      have hq := congrFun he q
      rw [crt_int] at hq
      exact (hu q _).mpr hq z hz

/-- Full feasibility criterion; in particular, incompatibility means the
integer preimage is empty, not just small. -/
theorem exists_holds_iff {S : Finset Nat.Primes} {a b k : ℤ} (hab : IsCoprime a b)
    (hk : IsCoprime k b) (c : Labels) (D : Demands) :
    (∃ h : ℤ, Holds S a b k c D h) ↔ Compatible S a b c D := by
  constructor
  · rintro ⟨h,hh⟩; exact compatible_of_holds hh
  · intro hc
    obtain ⟨r,hr⟩ := holds_single_bin hab hk hc
    exact ⟨r.valMinAbs, (hr r.valMinAbs).mpr (ZMod.coe_valMinAbs r)⟩

/-- Convert actual site requests to RHS demands, retaining any conflicts. -/
def siteDemands (b k : ℤ) (J : Nat.Primes → Finset ℤ) : Demands :=
  fun p => (J p).image (fun j : ℤ => (k : ZMod (p : ℕ)) + step (p : ℕ) b * (j : ZMod (p : ℕ)))

theorem holds_siteDemands_iff {S : Finset Nat.Primes} {a b k h : ℤ} (hk : IsCoprime k b)
    (c : Labels) (J : Nat.Primes → Finset ℤ) (hP : ∀ p ∈ S, (slope a b k h : ZMod (p : ℕ)) ≠ 0) :
    Holds S a b k c (siteDemands b k J) h ↔ ∀ p ∈ S, ∀ j ∈ J p,
      (point a b k h : ZMod (p : ℕ)) + (slope a b k h : ZMod (p : ℕ))*j = c p := by
  constructor
  · intro he p hp j hj
    exact (physical_hit_iff hk h (hP p hp) _ _).mpr (he p hp _ (mem_image_of_mem _ hj)).symm
  · rintro he p hp z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact ((physical_hit_iff hk h (hP p hp) _ _).mp (he p hp j hj)).symm

/-- The unrestricted `k`-test once a right-hand side word is fixed. -/
def FixedHolds (S : Finset Nat.Primes) (b : ℤ) (ξ : Labels) (J : Nat.Primes → Finset ℤ)
    (k : ℤ) : Prop := ∀ p ∈ S, ∀ j ∈ J p, (k : ZMod (p : ℕ)) + step (p : ℕ) b*j = ξ p

/-- The only obstruction at this second stage is demanding distinct site
bins at the same prime. In particular this condition does not depend on `ξ`. -/
def FixedCompatible (S : Finset Nat.Primes) (J : Nat.Primes → Finset ℤ) : Prop :=
  ∀ p ∈ S, ∀ i ∈ J p, ∀ j ∈ J p, (i : ZMod (p : ℕ)) = (j : ZMod (p : ℕ))

def tested (S : Finset Nat.Primes) (J : Nat.Primes → Finset ℤ) := S.filter (fun p => (J p).Nonempty)

theorem fixedCompatible_of_holds {S : Finset Nat.Primes} {b k : ℤ} {ξ : Labels}
    {J : Nat.Primes → Finset ℤ} (H : FixedHolds S b ξ J k) : FixedCompatible S J := by
  intro p hp i hi j hj
  exact mul_left_cancel₀ (step_ne_zero _ b) (add_left_cancel ((H p hp i hi).trans (H p hp j hj).symm))

/-- The second (unrestricted `k`) cylinder is again a single CRT bin when
compatible, including a vacuous bin modulo `1` when no sites are requested. -/
theorem fixed_single_bin {S : Finset Nat.Primes} (b : ℤ) (ξ : Labels) {J : Nat.Primes → Finset ℤ}
    (hJ : FixedCompatible S J) : ∃ r : ZMod (period (tested S J)), ∀ k : ℤ,
    FixedHolds S b ξ J k ↔ (k : ZMod (period (tested S J))) = r := by
  classical
  let T := tested S J
  have hlocal (p : T) : ∃ u : ZMod (p : ℕ), ∀ v : ZMod (p : ℕ),
      (∀ j ∈ J p.val, v + step (p : ℕ) b * j = ξ p.val) ↔ v = u := by
    obtain ⟨hp, j, hj⟩ := mem_filter.mp p.property
    refine ⟨ξ p.val - step (p : ℕ) b*j, fun v => ⟨fun hv => eq_sub_of_add_eq (hv j hj), ?_⟩⟩
    intro hv i hi
    rw [hJ p.val hp i hi j hj, hv, sub_add_cancel]
  choose u hu using hlocal
  refine ⟨(crt T).symm u, fun k => ?_⟩
  rw [← (crt T).injective.eq_iff, (crt T).apply_symm_apply]
  constructor
  · intro H; funext p; rw [crt_int, ← hu]; exact H _ (mem_filter.mp p.property).1
  · intro he p hp j hj
    let q : T := ⟨p, mem_filter.mpr ⟨hp,j,hj⟩⟩
    have hq := congrFun he q
    rw [crt_int] at hq
    exact (hu q _).mpr hq j hj

theorem exists_fixedHolds_iff {S : Finset Nat.Primes} (b : ℤ) (ξ : Labels)
    (J : Nat.Primes → Finset ℤ) : (∃ k : ℤ, FixedHolds S b ξ J k) ↔ FixedCompatible S J := by
  refine ⟨fun ⟨_,hk⟩ => fixedCompatible_of_holds hk, fun hc => ?_⟩
  obtain ⟨r,hr⟩ := fixed_single_bin b ξ hc
  exact ⟨r.valMinAbs, (hr _).mpr (ZMod.coe_valMinAbs r)⟩

/-! ## Exact single-class interval error -/

/-- On any translated integer interval the count of a single bin differs
from its length divided by the modulus by strictly less than one. -/
theorem bin_discrepancy {m : ℕ} [NeZero m] (r : ZMod m) {u v : ℤ} (huv : u ≤ v) :
    |(((Ico u v).filter (fun h : ℤ => (h : ZMod m) = r)).card : ℝ) - ((v : ℝ) - u)/m| < 1 := by
  let K := ((Ico u v).filter (fun h : ℤ => (h : ZMod m) = r)).card
  let A : ℚ := ((u : ℚ) - r.valMinAbs)/m
  let B : ℚ := ((v : ℚ) - r.valMinAbs)/m
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hAB : A ≤ B := by dsimp [A, B]; gcongr
  have hf : (Ico u v).filter (fun h : ℤ => (h : ZMod m) = r) =
      (Ico u v).filter (fun h : ℤ => h ≡ r.valMinAbs [ZMOD (m : ℤ)]) := by
    apply filter_congr; intro h _; rw [← ZMod.intCast_eq_intCast_iff, ZMod.coe_valMinAbs]
  have hc : (K : ℤ) = ⌈B⌉ - ⌈A⌉ := by
    dsimp only [K]; rw [hf, Int.Ico_filter_modEq_card u v hm, Int.cast_natCast]
    exact max_eq_left (sub_nonneg.mpr (Int.ceil_mono hAB))
  have hcQ : (K : ℚ) = (⌈B⌉ : ℚ) - ⌈A⌉ := by exact_mod_cast hc
  have hlen : B - A = ((v : ℚ) - u)/m := by dsimp [A,B]; ring
  have hq : |(K : ℚ) - ((v : ℚ) - u)/m| < 1 := by
    rw [hcQ, ← hlen, abs_lt]; constructor <;>
      linarith only [Int.le_ceil A, Int.ceil_lt_add_one A, Int.le_ceil B, Int.ceil_lt_add_one B]
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_div,
    Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr hq

instance (S : Finset Nat.Primes) (a b k : ℤ) (c : Labels) (D : Demands) (h : ℤ) :
    Decidable (Holds S a b k c D h) := by unfold Holds; infer_instance

open scoped Classical in
/-- Density of a simultaneous RHS test on a full period: `0` if impossible,
`1/m` for its single bin, and `1` in the compatible vacuous case. -/
noncomputable def binDensity (S : Finset Nat.Primes) (a b : ℤ) (c : Labels) (D : Demands) : ℝ :=
  if Compatible S a b c D then (period (active S a b c D) : ℝ)⁻¹ else 0

theorem holds_interval_discrepancy {S : Finset Nat.Primes} {a b k : ℤ} (hab : IsCoprime a b)
    (hk : IsCoprime k b) (c : Labels) (D : Demands) {u v : ℤ} (huv : u ≤ v) :
    |(((Ico u v).filter (Holds S a b k c D)).card : ℝ) - ((v : ℝ) - u)*binDensity S a b c D| < 1 := by
  classical
  by_cases hc : Compatible S a b c D
  · obtain ⟨r,hr⟩ := holds_single_bin hab hk hc
    rw [filter_congr (fun h _ => hr h), binDensity, if_pos hc, ← div_eq_mul_inv]
    exact bin_discrepancy r huv
  · rw [filter_false_of_mem (fun h _ H => hc (compatible_of_holds H))]
    simp [binDensity, hc]

/-- `binDensity` is the exact common complete-period density of the test,
including for periods starting at a negative integer. -/
theorem holds_complete_period {S : Finset Nat.Primes} {a b k : ℤ} (hab : IsCoprime a b)
    (hk : IsCoprime k b) (c : Labels) (D : Demands) (u : ℤ) :
    (((Ico u (u + period S)).filter (Holds S a b k c D)).card : ℝ) =
      (period S : ℝ) * binDensity S a b c D := by
  classical
  let C := ((Ico u (u + period S)).filter (Holds S a b k c D)).card
  let d := period (active S a b c D)
  by_cases hc : Compatible S a b c D
  · have hd : d ∣ period S := by
      simp only [d, period_eq]
      exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
    have hi := holds_interval_discrepancy (S := S) hab hk c D (u := u) (v := u + period S) (by omega)
    have he : |(C : ℝ) - (↑(period S / d) : ℝ)| < 1 := by
      simpa only [C, Int.cast_add, Int.cast_natCast, add_sub_cancel_left, binDensity, if_pos hc,
        Nat.cast_div_charZero hd, div_eq_mul_inv, d] using hi
    have hz : |(C : ℤ) - (↑(period S / d) : ℤ)| < 1 := by exact_mod_cast he
    have hh : (C : ℝ) = (↑(period S / d) : ℝ) := by
      exact_mod_cast sub_eq_zero.mp (Int.abs_lt_one_iff.mp hz)
    simpa only [C, Nat.cast_div_charZero hd, binDensity, if_pos hc, div_eq_mul_inv, d] using hh
  · rw [filter_false_of_mem (fun h _ H => hc (compatible_of_holds H))]; simp [binDensity, hc]

/-! ## The full slope box

These estimates apply to the whole box `R < P ≤ 2R`, `0 ≤ x < P`, not
merely to a small subinterval of slopes. No distribution hypothesis on
`P`, or lower bound on `K` other than positivity, is involved.
-/

/-- The physical half-open box, with a real scale. -/
structure InBox (R P x : ℝ) : Prop where
  lower : R < P
  upper : P ≤ 2*R
  nonneg : 0 ≤ x
  below : x < P

noncomputable def height (R : ℝ) (a b : ℤ) : ℝ := (b : ℝ) + |(a : ℝ)| / R

theorem height_pos {R : ℝ} {a b : ℤ} (hR : 0 < R) (hb : 0 < b) : 0 < height R a b := by
  unfold height; positivity

/-- All integer `h` in the physical box, with exact endpoints. -/
noncomputable def fibre (R : ℝ) (a b k : ℤ) : Finset ℤ :=
  (Ioc ⌊(R - (baseP a b k : ℝ)) / b⌋ ⌊(2*R - (baseP a b k : ℝ)) / b⌋).filter
    (fun h => 0 ≤ point a b k h ∧ point a b k h < slope a b k h)

theorem mem_fibre_iff {R : ℝ} {a b k h : ℤ} (hb : 0 < b) :
    h ∈ fibre R a b k ↔ InBox R (slope a b k h) (point a b k h) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  simp only [fibre, mem_filter, mem_Ioc, Int.floor_lt, Int.le_floor,
    div_lt_iff₀ hb', le_div_iff₀ hb']
  have he : (slope a b k h : ℝ) = baseP a b k + (b : ℝ)*h := by simp [slope]
  constructor
  · rintro ⟨⟨hl,hu⟩,hx,hy⟩
    refine ⟨?_, ?_, by exact_mod_cast hx, by exact_mod_cast hy⟩ <;> rw [he] <;> linarith
  · rintro ⟨hl,hu,hx,hy⟩
    rw [he] at hl hu
    exact ⟨⟨by linarith, by linarith⟩, by exact_mod_cast hx, by exact_mod_cast hy⟩

private theorem affine_test {C m u h v L : ℤ} (huh : u ≤ h) (hhv : h ≤ v)
    (hu : L ≤ C + m*u) (hv : L ≤ C + m*v) : L ≤ C + m*h := by
  rcases le_total 0 m with hm | hm
  · exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left huh hm) C)
  · exact hv.trans (add_le_add_right (mul_le_mul_of_nonpos_left hhv hm) C)

theorem mem_fibre_between {R : ℝ} {a b k u h v : ℤ} (hu : u ∈ fibre R a b k)
    (hv : v ∈ fibre R a b k) (huh : u ≤ h) (hhv : h ≤ v) : h ∈ fibre R a b k := by
  simp only [fibre, mem_filter, mem_Ioc] at hu hv ⊢
  refine ⟨⟨hu.1.1.trans_le huh, hhv.trans hv.1.2⟩, affine_test huh hhv hu.2.1 hv.2.1, ?_⟩
  have he (z : ℤ) : slope a b k z - point a b k z = baseP a b k - baseX a b k + (b-k)*z := by
    unfold slope point; ring
  have hu' : 1 ≤ baseP a b k - baseX a b k + (b-k)*u := by rw [← he]; omega
  have hv' : 1 ≤ baseP a b k - baseX a b k + (b-k)*v := by rw [← he]; omega
  have hh := affine_test huh hhv hu' hv'
  rw [← he] at hh
  omega

/-- Thus the fibre is a single finite integer interval, not an arbitrary
set for which a progression discrepancy estimate would be false. -/
theorem fibre_eq_Icc {R : ℝ} {a b k : ℤ} (hn : (fibre R a b k).Nonempty) :
    fibre R a b k = Icc ((fibre R a b k).min' hn) ((fibre R a b k).max' hn) := by
  ext h
  exact ⟨fun hh => mem_Icc.mpr ⟨min'_le _ _ hh, le_max' _ _ hh⟩,
    fun hh => mem_fibre_between (min'_mem _ hn) (max'_mem _ hn) (mem_Icc.mp hh).1 (mem_Icc.mp hh).2⟩

private theorem abs_k_box {R a b k P x : ℝ} (hR : 0 < R) (hb : 0 < b)
    (H : InBox R P x) (hg : b*x = a+k*P) : |k| < b + |a| / R := by
  have hP := hR.trans H.lower
  have he : k*P = b*x-a := by linarith only [hg]
  have ht : |k| * P = |b*x-a| := by rw [← he, abs_mul, abs_of_pos hP]
  have hbx : 0 ≤ b*x := mul_nonneg hb.le H.nonneg
  calc
    |k| < (b*P+|a|)/P := (lt_div_iff₀ hP).mpr (by
      rw [ht]
      exact (abs_sub _ _).trans_lt (by rw [abs_of_nonneg hbx]; gcongr; exact H.below))
    _ = b + |a| / P := by rw [add_div, mul_div_cancel_right₀ _ hP.ne']
    _ ≤ b + |a| / R := add_le_add_right (div_le_div_of_nonneg_left (abs_nonneg _) hR H.lower.le) _

/-- A nonempty fibre has `|k| < K`. -/
theorem abs_k_lt_height {R : ℝ} {a b k h : ℤ} (hR : 0 < R) (hb : 0 < b)
    (hk : IsCoprime k b) (hh : h ∈ fibre R a b k) : |(k : ℝ)| < height R a b :=
  abs_k_box hR (by exact_mod_cast hb) ((mem_fibre_iff hb).mp hh) (by exact_mod_cast graph_eq a hk h)

/-- All admissible integer coordinates in the box, in a finite containing range. -/
noncomputable def admissibleKs (R : ℝ) (a b : ℤ) : Finset ℤ :=
  (Icc (-⌊height R a b⌋) ⌊height R a b⌋).filter
    (fun k => IsCoprime k b ∧ (fibre R a b k).Nonempty)

theorem mem_admissibleKs_iff {R : ℝ} {a b k : ℤ} (hR : 0 < R) (hb : 0 < b) :
    k ∈ admissibleKs R a b ↔ IsCoprime k b ∧ (fibre R a b k).Nonempty := by
  refine ⟨fun hk => (mem_filter.mp hk).2, fun ⟨hk,hf⟩ => mem_filter.mpr ⟨?_,hk,hf⟩⟩
  obtain ⟨h,hh⟩ := hf
  have hlt := (abs_k_lt_height hR hb hk hh).le
  exact mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr (by simpa only [Int.cast_abs] using hlt)))

/-- Exact characterization: these are precisely the `k` actually occurring
at integer graph points in the *whole* slope box (no primality constraint). -/
theorem mem_admissibleKs_iff_graph {R : ℝ} {a b k : ℤ} (hR : 0 < R) (hb : 0 < b)
    (hab : IsCoprime a b) : k ∈ admissibleKs R a b ↔
    ∃ P x : ℤ, InBox R P x ∧ b*x = a+k*P := by
  rw [mem_admissibleKs_iff hR hb]
  constructor
  · rintro ⟨hk,h,hh⟩
    exact ⟨_,_,(mem_fibre_iff hb).mp hh, graph_eq a hk h⟩
  · rintro ⟨P,x,H,he⟩
    have hP : 0 < P := by exact_mod_cast hR.trans H.lower
    have hd : P ∣ b*x-a := ⟨k, by linarith only [he, mul_comm k P]⟩
    obtain ⟨hk,hp,hx⟩ := graph_coordinates hab hb.ne' hd
    have hki := recover_k hP.ne' he
    rw [hki] at hk hp hx
    exact ⟨hk, _, (mem_fibre_iff hb).mpr (by rwa [← hp, ← hx])⟩

theorem card_admissibleKs_le {R : ℝ} {a b : ℤ} (hR : 0 < R) (hb : 0 < b) :
    ((admissibleKs R a b).card : ℝ) ≤ 2*height R a b + 1 := by
  let K := height R a b
  have h₀ : 0 ≤ ⌊K⌋ := Int.floor_nonneg.mpr (height_pos hR hb).le
  have hc : ((Icc (-⌊K⌋) ⌊K⌋).card : ℝ) = (⌊K⌋ : ℝ) + 1 - (-⌊K⌋ : ℤ) := by
    exact_mod_cast Int.card_Icc_of_le _ _ (by omega : -⌊K⌋ ≤ ⌊K⌋ + 1)
  calc
    _ ≤ ((Icc (-⌊K⌋) ⌊K⌋).card : ℝ) := by exact_mod_cast card_le_card (filter_subset _ _)
    _ ≤ 2*K + 1 := by rw [hc, Int.cast_neg]; linarith only [Int.floor_le K]

/-- Width estimate. Write `d = h₂-h₁ ≥ 0`. The slope and ordinate widths
give `b*d ≤ R` and `|k| * d ≤ 2R`, while one graph equation gives
`|a| / R ≤ 2*b + 2*|k|`. This avoids a split according to the size of `a`. -/
private theorem width_box {R a b k P₁ x₁ P₂ x₂ d : ℝ} (hR : 0 < R) (hb : 0 < b)
    (H₁ : InBox R P₁ x₁) (H₂ : InBox R P₂ x₂) (hd : 0 ≤ d)
    (hg : b*x₁ = a+k*P₁) (hP : P₂-P₁ = b*d) (hx : x₂-x₁ = k*d) :
    d ≤ 7*R/(b+|a| / R) := by
  have hbD : b*d ≤ R := by linarith only [H₁.lower, H₂.upper, hP]
  have hkD : |k| * d ≤ 2*R := by
    calc |k| * d = |k*d| := by rw [abs_mul, abs_of_nonneg hd]
         _ = |x₂-x₁| := by rw [hx]
         _ ≤ 2*R := abs_sub_le_iff.mpr ⟨by linarith only [H₁.nonneg, H₂.below, H₂.upper],
           by linarith only [H₂.nonneg, H₁.below, H₁.upper]⟩
  have haR : |a| / R ≤ 2*b + 2*|k| := by
    apply (div_le_iff₀ hR).mpr
    calc
      |a| = |b*x₁-k*P₁| := by rw [show b*x₁-k*P₁ = a by linarith only [hg]]
      _ ≤ |b*x₁| + |k*P₁| := abs_sub _ _
      _ = b*x₁ + |k| * P₁ := by rw [abs_of_nonneg (mul_nonneg hb.le H₁.nonneg), abs_mul,
                                    abs_of_pos (hR.trans H₁.lower)]
      _ ≤ b*(2*R) + |k| * (2*R) := add_le_add
        (mul_le_mul_of_nonneg_left (H₁.below.le.trans H₁.upper) hb.le)
        (mul_le_mul_of_nonneg_left H₁.upper (abs_nonneg k))
      _ = (2*b + 2*|k|)*R := by ring
  apply (le_div_iff₀ (by positivity : 0 < b+|a| / R)).mpr
  calc
    d*(b+|a| / R) ≤ d*(b+(2*b+2*|k|)) := mul_le_mul_of_nonneg_left (add_le_add_right haR _) hd
    _ = 3*(b*d) + 2*(|k| * d) := by ring
    _ ≤ 7*R := by linarith only [hbD, hkD]

/-- Diameter bound with explicit absolute constant, uniform in `k`. -/
theorem fibre_width_le {R : ℝ} {a b k u v : ℤ} (hR : 0 < R) (hb : 0 < b)
    (hk : IsCoprime k b) (hu : u ∈ fibre R a b k) (hv : v ∈ fibre R a b k) (huv : u ≤ v) :
    (v : ℝ) - u ≤ 7*R/height R a b := by
  refine width_box (a := (a : ℝ)) (b := (b : ℝ)) (k := (k : ℝ)) hR (by exact_mod_cast hb)
    ((mem_fibre_iff hb).mp hu) ((mem_fibre_iff hb).mp hv)
    (sub_nonneg.mpr (by exact_mod_cast huv)) (by exact_mod_cast graph_eq a hk u) ?_ ?_
  · simp only [slope, Int.cast_add, Int.cast_mul]; ring
  · simp only [point, Int.cast_add, Int.cast_mul]; ring

/-- Finite length of an entire admissible integer fibre, including endpoints. -/
theorem card_fibre_le {R : ℝ} {a b k : ℤ} (hR : 0 < R) (hb : 0 < b) (hk : IsCoprime k b) :
    ((fibre R a b k).card : ℝ) ≤ 7*R/height R a b + 1 := by
  classical
  by_cases hn : (fibre R a b k).Nonempty
  · let s := fibre R a b k
    have hl := min'_le_max' s hn
    have hw := fibre_width_le hR hb hk (min'_mem s hn) (max'_mem s hn) hl
    have hc : ((Icc (s.min' hn) (s.max' hn)).card : ℝ) = (s.max' hn : ℝ) + 1 - s.min' hn := by
      exact_mod_cast Int.card_Icc_of_le _ _ (by omega : s.min' hn ≤ s.max' hn + 1)
    rw [fibre_eq_Icc hn, hc]; linarith
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    have := height_pos (a := a) hR hb
    positivity

/-- First transfer on the actual boxed `h` interval: the count of a synthetic
cylinder differs from the fibre cardinality times its complete-period
density by less than one. Physical agreement is `holds_siteDemands_iff` at
regular slopes; no equidistribution of primes is assumed here. -/
theorem fibre_discrepancy {S : Finset Nat.Primes} {R : ℝ} {a b k : ℤ}
    (hab : IsCoprime a b) (hk : IsCoprime k b) (c : Labels) (D : Demands) :
    |(((fibre R a b k).filter (Holds S a b k c D)).card : ℝ) -
      ((fibre R a b k).card : ℝ)*binDensity S a b c D| < 1 := by
  classical
  let s := fibre R a b k
  change |((s.filter _).card : ℝ) - (s.card : ℝ)*_| < 1
  by_cases hs : s.Nonempty
  · let u := s.min' hs
    let v := s.max' hs + 1
    have huv : u ≤ v := (min'_le_max' s hs).trans (by dsimp [v]; omega)
    have hI : s = Ico u v := (fibre_eq_Icc hs).trans (Ico_add_one_right_eq_Icc _ _).symm
    have hlen : ((Ico u v).card : ℝ) = (v : ℝ) - u := by exact_mod_cast Int.card_Ico_of_le u v huv
    rw [hI, hlen]; exact holds_interval_discrepancy hab hk c D huv
  · simp [not_nonempty_iff_eq_empty.mp hs]

#print axioms graph_iff_unique_coordinates
#print axioms graphX_cast
#print axioms prime_graph_hit_iff
#print axioms rhs_eq_perm
#print axioms sum_rhs_eq_common
#print axioms siteWordEquiv
#print axioms sum_siteBins
#print axioms holds_single_bin
#print axioms exists_holds_iff
#print axioms holds_siteDemands_iff
#print axioms fixed_single_bin
#print axioms exists_fixedHolds_iff
#print axioms holds_interval_discrepancy
#print axioms holds_complete_period
#print axioms mem_admissibleKs_iff_graph
#print axioms card_admissibleKs_le
#print axioms fibre_width_le
#print axioms card_fibre_le
#print axioms fibre_discrepancy

end Erdos970.GraphSlope
