import Submission.Maynard.StrongPolignac
import Submission.Maynard.GreedyDifferenceCover
import Submission.Maynard.PolignacElementaryDensity

/-!
# Strong Polignac gaps divisible by a prescribed modulus

For every positive integer `q`, infinitely many distinct repeatedly occurring
consecutive prime gaps are divisible by `q`; in fact they have bounded holes.
Their lower density is at least `densityCoefficient / q`, which is at least
`1 / (2177100 * q)`; an explicit eventual bound is `1 / (4354200 * q)`.
These are unconditional consequences of the fixed-tuple DHL* result, not
assertions that every multiple of `q` is a prime gap.
-/

open Filter Finset Set
open scoped Topology

set_option maxRecDepth 32768

namespace Maynard.PolignacMultiples

open Maynard.StrongPolignac Maynard.WeakPolignac Maynard.DifferenceSyndetic
open Maynard.NaturalDifferenceDensity Maynard.GreedyDifferenceCover
open Maynard.PolignacTuples Maynard.PolignacDensity Maynard.CoprimeBlockCount
open Maynard.PolignacElementaryDensity GPY.SingularSubsets GPY.SelbergBridge

/-- The factorial lattice, multiplied by an arbitrary prescribed modulus. -/
def multipleWheel (q : ℕ) : ℕ := wheelFactor * q

theorem multipleWheel_pos {q : ℕ} (hq : 0 < q) : 0 < multipleWheel q :=
  Nat.mul_pos wheelFactor_pos hq

/-- The lattice indices whose corresponding gaps occur infinitely often. -/
def scaledSet (q : ℕ) : Set ℕ := {m | IsPolignac (multipleWheel q * m)}

/-- A global `1476`-position difference property survives restriction to the
multiples of any positive integer. -/
theorem scaledSet_global (q : ℕ) (hq : 0 < q) :
    ∀ T : Finset ℕ, T.card = 1476 →
      ∃ x ∈ T, ∃ y ∈ T, x < y ∧ y - x ∈ scaledSet q := by
  classical
  intro T hcard
  let f : ℕ → ℕ := fun x => q * x
  let U := T.image f
  have hinj : Function.Injective f := by
    intro x y hxy
    exact Nat.mul_left_cancel hq hxy
  have hU : U.card = 1476 := by
    rw [Finset.card_image_of_injective T hinj]
    exact hcard
  obtain ⟨x, hx, y, hy, hxy, hdiff⟩ := scaledPolignacSet_global U hU
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  have hxy₀ : x₀ < y₀ := (Nat.mul_lt_mul_left hq).mp hxy
  change IsPolignac (wheelFactor * (q * y₀ - q * x₀)) at hdiff
  rw [← Nat.mul_sub_left_distrib] at hdiff
  refine ⟨x₀, hx₀, y₀, hy₀, hxy₀, ?_⟩
  change IsPolignac (multipleWheel q * (y₀ - x₀))
  simpa [multipleWheel, Nat.mul_assoc] using hdiff

/-- Every interval of some fixed length in the scaled lattice contains an
index whose multiple is a strong Polignac gap. -/
theorem scaledSet_syndetic (q : ℕ) (hq : 0 < q) :
    ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ, ∃ m : ℕ,
      N ≤ m ∧ m ≤ N + L ∧ IsPolignac (multipleWheel q * m) := by
  obtain ⟨L, hL, hs⟩ := nat_syndetic_of_finite_pair_property
    (S := scaledSet q) (k := 1476) (by norm_num) (scaledSet_global q hq)
  exact ⟨L, hL, hs⟩

/-- Counting lattice indices in `[0,X]`, an exact finite lower bound. -/
theorem scaledSet_count_finite (q X : ℕ) (hq : 0 < q) :
    X + 1 ≤ 1475 * (countUpTo (scaledSet q) X + 1) := by
  have h := eligible_card_le_difference_count (scaledSet q) (Finset.Icc 0 X) X 1476
    (by norm_num) (by
      intro x hx
      exact (Finset.mem_Icc.mp hx).2)
    (by
      intro U hU hcard
      exact scaledSet_global q hq U hcard)
  simpa [Nat.card_Icc] using h

/-- The strong Polignac gaps divisible by `q`. -/
def divisibleSet (q : ℕ) : Set ℕ := {d | q ∣ d ∧ IsPolignac d}

/-- Number of strong Polignac gaps divisible by `q` up to `X`. -/
noncomputable def divisibleCount (q X : ℕ) : ℕ := countUpTo (divisibleSet q) X

/-- Injecting lattice indices into actual gaps preserves the counting lower
bound for gaps divisible by `q`. -/
theorem scaledCount_le_divisibleCount (q X : ℕ) (hq : 0 < q) :
    countUpTo (scaledSet q) (X / multipleWheel q) ≤ divisibleCount q X := by
  classical
  let Q := multipleWheel q
  have hQ : 0 < Q := multipleWheel_pos hq
  let D := (Finset.Icc 0 (X / Q)).filter (fun m => m ∈ scaledSet q)
  let E := (Finset.Icc 0 X).filter (fun d => d ∈ divisibleSet q)
  let f : ℕ → ℕ := fun m => Q * m
  have hinj : Function.Injective f := by
    intro x y hxy
    exact Nat.mul_left_cancel hQ hxy
  have hsub : D.image f ⊆ E := by
    intro d hd
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
    have hm' := Finset.mem_filter.mp hm
    have hmle : m ≤ X / Q := (Finset.mem_Icc.mp hm'.1).2
    have hle : Q * m ≤ X := (Nat.mul_le_mul_left Q hmle).trans (Nat.mul_div_le X Q)
    have hqdiv : q ∣ Q * m := by
      refine ⟨wheelFactor * m, ?_⟩
      dsimp [Q, multipleWheel]
      ring
    have hp : IsPolignac (Q * m) := hm'.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩, hqdiv, hp⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective D hinj] at hcard
  exact hcard

/-- A finite counting inequality for actual strong Polignac gaps divisible
by `q`; it implies positive lower density. -/
theorem divisibleCount_finite (q X : ℕ) (hq : 0 < q) :
    X ≤ multipleWheel q * (1475 * (divisibleCount q X + 1)) := by
  let Q := multipleWheel q
  have hQ : 0 < Q := multipleWheel_pos hq
  have hceil : X ≤ Q * (X / Q + 1) := by
    have hmod := Nat.mod_lt X hQ
    have hdiv := Nat.mod_add_div X Q
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hscaled := scaledSet_count_finite q (X / Q) hq
  have hcount := scaledCount_le_divisibleCount q X hq
  have hle : X / Q + 1 ≤ 1475 * (divisibleCount q X + 1) := by
    have hmul := Nat.mul_le_mul_left 1475 (Nat.add_le_add_right hcount 1)
    exact hscaled.trans hmul
  exact hceil.trans (Nat.mul_le_mul_left Q hle)

/-- Elementary density algebra, stated with real variables so the large
factorial wheel is never evaluated by a decision procedure. -/
theorem density_algebra (X Q C : ℝ) (hQ : 0 < Q) (hX : 0 < X)
    (hXr : 2950 * Q ≤ X) (hfin : X ≤ Q * (1475 * (C + 1))) :
    (1 : ℝ) / (2950 * Q) ≤ C / X := by
  have hscaled : X ≤ 2950 * Q * C := by nlinarith [hfin, hXr]
  have hden : 0 < (2950 : ℝ) * Q := by positivity
  have hdiv : X / (2950 * Q) ≤ C :=
    (div_le_iff₀ hden).2 (by nlinarith [hscaled])
  apply (le_div_iff₀ hX).2
  calc
    (1 / (2950 * Q)) * X = X / (2950 * Q) := by ring
    _ ≤ _ := hdiv

/-- Every prescribed positive modulus has a positive explicit eventual lower
density of repeatedly occurring consecutive gaps divisible by it. -/
theorem divisible_factorial_density (q : ℕ) (hq : 0 < q) :
    ∀ᶠ X : ℕ in atTop,
      (1 : ℝ) / (2950 * (multipleWheel q : ℝ)) ≤
        (divisibleCount q X : ℝ) / (X : ℝ) := by
  let Q := multipleWheel q
  have hQ : 0 < Q := multipleWheel_pos hq
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  filter_upwards [eventually_ge_atTop (2950 * Q)] with X hX
  have hXpos : (0 : ℝ) < X := by
    exact_mod_cast (show 0 < X by have := Nat.mul_pos (by norm_num : 0 < 2950) hQ; omega)
  have hXr : (2950 : ℝ) * (Q : ℝ) ≤ X := by exact_mod_cast hX
  have hfin : (X : ℝ) ≤ (Q : ℝ) * (1475 * ((divisibleCount q X : ℝ) + 1)) := by
    exact_mod_cast divisibleCount_finite q X hq
  exact density_algebra (X : ℝ) (Q : ℝ) (divisibleCount q X : ℝ) hQr hXpos hXr hfin

/-- For every positive modulus, the repeatedly occurring consecutive gaps
that are divisible by it have bounded holes. -/
theorem divisible_polignac_syndetic (q : ℕ) (hq : 0 < q) :
    ∃ L : ℕ, 0 < L ∧ ∀ M : ℕ, ∃ d : ℕ,
      M ≤ d ∧ d ≤ M + L ∧ q ∣ d ∧ 0 < d ∧ Even d ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i, primeGap (n i) = d := by
  obtain ⟨L₀, hL₀, hs⟩ := scaledSet_syndetic q hq
  let Q := multipleWheel q
  have hQ : 0 < Q := multipleWheel_pos hq
  let L := Q * (L₀ + 1)
  have hL : 0 < L := Nat.mul_pos hQ (by omega)
  refine ⟨L, hL, ?_⟩
  intro M
  let R := M / Q + 1
  obtain ⟨m, hmR, hmL, hm⟩ := hs R
  have hmod : M % Q < Q := Nat.mod_lt M hQ
  have hdiv : M % Q + Q * (M / Q) = M := Nat.mod_add_div M Q
  have hlo : M ≤ Q * R := by dsimp [R]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hhi : Q * R ≤ M + Q := by dsimp [R]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hqmlo : Q * R ≤ Q * m := Nat.mul_le_mul_left Q hmR
  have hqmhi : Q * m ≤ Q * (R + L₀) := Nat.mul_le_mul_left Q hmL
  have hqmhi' : Q * m ≤ M + L := by
    dsimp [L]
    rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_add] at hqmhi
    omega
  have hqdiv : q ∣ Q * m := by
    refine ⟨wheelFactor * m, ?_⟩
    dsimp [Q, multipleWheel]
    ring
  change IsPolignac (Q * m) at hm
  exact ⟨Q * m, hlo.trans hqmlo, hqmhi', hqdiv, hm.1, polignac_even hm, polignac_sequence hm⟩

/-- Multiplying all shifts of an admissible set by any natural number
preserves admissibility, since the occupied residues are an image of the
original occupied residues. -/
theorem admissible_scale (q : ℕ) (S : Finset ℕ) (hS : Admissible S) :
    Admissible (S.image (fun a => q * a)) := by
  classical
  intro p hp
  have himage : setResidues p (S.image (fun a => q * a)) =
      (setResidues p S).image (fun r => (q * r) % p) := by
    unfold setResidues
    simp only [Finset.image_image, Function.comp_def, Nat.mul_mod_mod]
  have hcard : (setResidues p (S.image (fun a => q * a))).card ≤ (setResidues p S).card := by
    rw [himage]
    exact Finset.card_image_le
  exact hcard.trans_lt (hS p hp)

/-- Scaling a wheel-coprime admissible tuple by `q` gives a strong
Polignac difference divisible by `q`. -/
theorem scaled_coprime_tuple_has_polignac (q : ℕ) (hq : 0 < q)
    (T : Finset ℕ) (hcard : T.card = 1476)
    (hcop : ∀ a ∈ T, densityWheel.Coprime a) :
    ∃ x ∈ T, ∃ y ∈ T, x < y ∧ IsPolignac (q * (y - x)) := by
  classical
  let f : ℕ → ℕ := fun x => q * x
  let S := T.image f
  have hinj : Function.Injective f := by
    intro x y hxy
    exact Nat.mul_left_cancel hq hxy
  have hScard : S.card = 1476 := by
    rw [Finset.card_image_of_injective T hinj]
    exact hcard
  have hTadm : Admissible T := primorial_coprime_admissible 1476 T hcard hcop
  have hSadm : Admissible S := admissible_scale q T hTadm
  obtain ⟨x, hx, y, hy, hxy, hp⟩ := admissible_tuple_has_polignac_difference S hScard hSadm
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  have hxy₀ : x₀ < y₀ := (Nat.mul_lt_mul_left hq).mp hxy
  change IsPolignac (q * y₀ - q * x₀) at hp
  rw [← Nat.mul_sub_left_distrib] at hp
  exact ⟨x₀, hx₀, y₀, hy₀, hxy₀, hp⟩

/-- Indices `m` such that the actual consecutive gap `q*m` recurs. -/
def qScaledSet (q : ℕ) : Set ℕ := {m | IsPolignac (q * m)}

/-- The primorial-coprime shifts and an ordered greedy cover give the same
finite count lower bound for every positive scaling modulus. -/
theorem qScaled_count_finite (q X : ℕ) (hq : 0 < q) :
    (X / densityWheel) * densityWheel.totient ≤
      1475 * (countUpTo (qScaledSet q) X + 1) := by
  classical
  let A := (Finset.Icc 0 X).filter (fun a => densityWheel.Coprime a)
  have hA : ∀ x ∈ A, x ≤ X := by
    intro x hx
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
  have hpair : ∀ U : Finset ℕ, U ⊆ A → U.card = 1476 →
      ∃ x ∈ U, ∃ y ∈ U, x < y ∧ y - x ∈ qScaledSet q := by
    intro U hUA hcard
    apply scaled_coprime_tuple_has_polignac q hq U hcard
    intro a ha
    exact (Finset.mem_filter.mp (hUA ha)).2
  have hcover := eligible_card_le_difference_count (qScaledSet q) A X 1476
    (by norm_num) hA hpair
  have hblocks := card_coprime_up_to_lower densityWheel X
  exact hblocks.trans (by simpa only [Nat.reduceSub] using hcover)

/-- The same explicit linear lower bound for every scaled index set. -/
theorem qScaled_count_linear (q X : ℕ) (hq : 0 < q) :
    densityCoefficient * (X : ℝ) - (1 + (densityWheel.totient : ℝ) / 1475) ≤
      (countUpTo (qScaledSet q) X : ℝ) := by
  have hw : 0 < densityWheel := primorial_pos 1476
  have hwr : (0 : ℝ) < densityWheel := by exact_mod_cast hw
  have hφ : (0 : ℝ) ≤ densityWheel.totient := Nat.cast_nonneg _
  have hwX : X ≤ densityWheel * (X / densityWheel + 1) := by
    have hmod := Nat.mod_lt X hw
    have hdiv := Nat.mod_add_div X densityWheel
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hwXr : (X : ℝ) ≤ (densityWheel : ℝ) * ((X / densityWheel : ℕ) + 1) := by
    exact_mod_cast hwX
  have hdiv : (X : ℝ) / (densityWheel : ℝ) ≤ (X / densityWheel : ℕ) + 1 := by
    apply (div_le_iff₀ hwr).2
    rw [mul_comm]
    exact hwXr
  have hprod := mul_le_mul_of_nonneg_right hdiv hφ
  have hfinite : ((X / densityWheel : ℕ) : ℝ) * densityWheel.totient ≤
      1475 * ((countUpTo (qScaledSet q) X : ℝ) + 1) := by
    exact_mod_cast qScaled_count_finite q X hq
  dsimp [densityCoefficient]
  have heq : (densityWheel.totient : ℝ) / (1475 * (densityWheel : ℝ)) * (X : ℝ) =
      ((X : ℝ) / (densityWheel : ℝ)) * (densityWheel.totient : ℝ) / 1475 := by
    field_simp
  rw [heq]
  linarith

/-- A second injection, using the original modulus rather than the
factorial lattice, transfers the stronger primorial count to actual gaps. -/
theorem qScaled_count_le_divisibleCount (q X : ℕ) (hq : 0 < q) :
    countUpTo (qScaledSet q) (X / q) ≤ divisibleCount q X := by
  classical
  let D := (Finset.Icc 0 (X / q)).filter (fun m => m ∈ qScaledSet q)
  let E := (Finset.Icc 0 X).filter (fun d => d ∈ divisibleSet q)
  let f : ℕ → ℕ := fun m => q * m
  have hinj : Function.Injective f := by
    intro x y hxy
    exact Nat.mul_left_cancel hq hxy
  have hsub : D.image f ⊆ E := by
    intro d hd
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
    have hm' := Finset.mem_filter.mp hm
    have hmle : m ≤ X / q := (Finset.mem_Icc.mp hm'.1).2
    have hle : q * m ≤ X := (Nat.mul_le_mul_left q hmle).trans (Nat.mul_div_le X q)
    have hp : IsPolignac (q * m) := hm'.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩,
      dvd_mul_right q m, hp⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective D hinj] at hcard
  exact hcard

/-- Abstract linear transfer, avoiding evaluation of the large primorial. -/
theorem linear_transfer_algebra (D B X Y q C : ℝ)
    (hD : 0 ≤ D) (hfloor : X / q ≤ Y + 1)
    (hlin : D * Y - B ≤ C) :
    (D / q) * X - (B + D) ≤ C := by
  have hprod := mul_le_mul_of_nonneg_left hfloor hD
  have heq : D * (X / q) = (D / q) * X := by ring
  rw [heq] at hprod
  nlinarith

/-- The strong Polignac gaps divisible by `q` have the primorial density
coefficient divided by `q`, up to a fixed additive error. -/
theorem divisibleCount_linear (q X : ℕ) (hq : 0 < q) :
    (densityCoefficient / (q : ℝ)) * (X : ℝ) -
      (1 + (densityWheel.totient : ℝ) / 1475 + densityCoefficient) ≤
      (divisibleCount q X : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqX : X ≤ q * (X / q + 1) := by
    have hmod := Nat.mod_lt X hq
    have hdiv := Nat.mod_add_div X q
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hqXr : (X : ℝ) ≤ (q : ℝ) * ((X / q : ℕ) + 1) := by exact_mod_cast hqX
  have hfloor : (X : ℝ) / (q : ℝ) ≤ (X / q : ℕ) + 1 := by
    apply (div_le_iff₀ hqr).2
    rw [mul_comm]
    exact hqXr
  have hlin := qScaled_count_linear q (X / q) hq
  have hcount : (countUpTo (qScaledSet q) (X / q) : ℝ) ≤ divisibleCount q X := by
    exact_mod_cast qScaled_count_le_divisibleCount q X hq
  have hlin' : densityCoefficient * (X / q : ℕ) -
      (1 + (densityWheel.totient : ℝ) / 1475) ≤ (divisibleCount q X : ℝ) :=
    hlin.trans hcount
  exact linear_transfer_algebra densityCoefficient
    (1 + (densityWheel.totient : ℝ) / 1475) (X : ℝ) ((X / q : ℕ) : ℝ)
      (q : ℝ) (divisibleCount q X : ℝ) densityCoefficient_pos.le hfloor hlin'

/-- Abstract division of a linear lower bound by a positive scale. -/
theorem linear_ratio_algebra (D B X C : ℝ) (hX : 0 < X) (hlin : D * X - B ≤ C) :
    D - B / X ≤ C / X := by
  apply (le_div_iff₀ hX).2
  have hXne : X ≠ 0 := hX.ne'
  field_simp
  linarith

/-- The lower density of strong Polignac gaps divisible by `q` is at least
`densityCoefficient/q`, with an arbitrary positive margin. -/
theorem divisible_positive_lower_density (q : ℕ) (hq : 0 < q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      densityCoefficient / (q : ℝ) - ε ≤ (divisibleCount q X : ℝ) / (X : ℝ) := by
  let B : ℝ := 1 + (densityWheel.totient : ℝ) / 1475 + densityCoefficient
  have hlim : Tendsto (fun X : ℕ => B / (X : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat B
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually_lt_const hε] with X hX hsmall
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlin := divisibleCount_linear q X hq
  change (densityCoefficient / (q : ℝ)) * (X : ℝ) - B ≤
    (divisibleCount q X : ℝ) at hlin
  have hdiv := linear_ratio_algebra (densityCoefficient / (q : ℝ)) B (X : ℝ)
    (divisibleCount q X : ℝ) hXpos hlin
  exact (sub_le_sub_left hsmall.le _).trans hdiv

/-- Concrete uniform-in-`X` eventual density, for each fixed positive `q`.
The factor `q` is unavoidable in a bound counting only multiples of `q`. -/
theorem divisible_positive_density (q : ℕ) (hq : 0 < q) :
    ∀ᶠ X : ℕ in atTop,
      (1 : ℝ) / (4354200 * (q : ℝ)) ≤
        (divisibleCount q X : ℝ) / (X : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let ε : ℝ := 1 / (4354200 * (q : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hbase : 1 / (2177100 * (q : ℝ)) ≤ densityCoefficient / (q : ℝ) := by
    have h := div_le_div_of_nonneg_right densityCoefficient_numeral_lower hqr.le
    calc
      _ = ((1 : ℝ) / 2177100) / (q : ℝ) := by ring
      _ ≤ _ := h
  have heq : 1 / (2177100 * (q : ℝ)) = 2 * ε := by dsimp [ε]; ring
  have hεle : ε ≤ densityCoefficient / (q : ℝ) - ε := by linarith [hbase, heq]
  filter_upwards [divisible_positive_lower_density q hq ε hε] with X hX
  exact hεle.trans hX

#print axioms admissible_scale
#print axioms scaled_coprime_tuple_has_polignac
#print axioms qScaled_count_finite
#print axioms divisibleCount_linear
#print axioms divisible_positive_lower_density
#print axioms divisible_positive_density

#print axioms scaledSet_global
#print axioms scaledSet_syndetic
#print axioms scaledSet_count_finite
#print axioms scaledCount_le_divisibleCount
#print axioms divisibleCount_finite
#print axioms density_algebra
#print axioms divisible_factorial_density
#print axioms divisible_polignac_syndetic

end Maynard.PolignacMultiples
