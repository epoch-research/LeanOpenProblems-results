import Submission.R970.MarkedJac13
import Submission.R970.MarkedAlign13
import Submission.R970.MarkedEuler13

/-!
# Summing the small graph over signed aligned cofactors

The Jacobian bound counts both signs of each *positive* magnitude. The slice
count, on the other hand, is a function of a *signed* integer. `smallGraphLen_reindex`
identifies the two length sums, with no symmetry assumption on the slices.
`small_graph_sum_lower` sums a per-slice bound for an arbitrary natural-valued
count. The length bound and the per-slice count bound are inputs.
-/

namespace Erdos970.MarkedSmall

open Finset MeasureTheory

/-- Both signs of each magnitude in `A`. The two images are disjoint if `0 ∉ A`. -/
def signedFinset (A : Finset ℕ) : Finset ℤ :=
  A.image Int.ofNat ∪ A.image (fun n : ℕ => -(n : ℤ))

@[simp] theorem mem_signedFinset {A : Finset ℕ} {m : ℤ} :
    m ∈ signedFinset A ↔ m.natAbs ∈ A := by
  simp only [signedFinset, mem_union, mem_image]
  constructor
  · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> simpa using hn
  · intro hm
    rcases Int.natAbs_eq m with hp | hn
    · exact Or.inl ⟨_, hm, hp.symm⟩
    · exact Or.inr ⟨_, hm, hn.symm⟩

private theorem signed_images_disjoint {A : Finset ℕ} (hA : ∀ n ∈ A, 0 < n) :
    Disjoint (A.image Int.ofNat) (A.image (fun n : ℕ => -(n : ℤ))) := by
  apply disjoint_left.mpr
  intro m hp hn
  obtain ⟨n, hpos, rfl⟩ := mem_image.mp hp
  obtain ⟨k, _, heq⟩ := mem_image.mp hn
  have := hA n hpos
  change -(k : ℤ) = (n : ℤ) at heq
  omega

private theorem neg_ofNat_injective : Function.Injective (fun n : ℕ => -(n : ℤ)) :=
  neg_injective.comp Int.ofNat_injective

/-- Reindex an arbitrary signed weight, including sign-dependent counts or `li` masses.
No nonemptiness assumption and no requirement that `f (-m) = f m`. -/
theorem sum_signedFinset {α : Type*} [AddCommMonoid α] {A : Finset ℕ}
    (hA : ∀ n ∈ A, 0 < n) (f : ℤ → α) :
    (∑ m ∈ signedFinset A, f m) = ∑ n ∈ A, (f n + f (-(n : ℤ))) := by
  rw [signedFinset, sum_union (signed_images_disjoint hA), sum_image Int.ofNat_injective.injOn,
    sum_image neg_ofNat_injective.injOn, sum_add_distrib]
  rfl

/-- Exact signed cardinality: each positive magnitude contributes two different indices. -/
theorem card_signedFinset {A : Finset ℕ} (hA : ∀ n ∈ A, 0 < n) :
    (signedFinset A).card = 2 * A.card := by
  rw [signedFinset, card_union_of_disjoint (signed_images_disjoint hA),
    card_image_of_injective _ Int.ofNat_injective, card_image_of_injective _ neg_ofNat_injective,
    two_mul]

/-- Signed indices of the small graph. The cutoff exponent, like the scale bound,
is real; the left endpoint of the magnitude interval is open. -/
noncomputable abbrev smallGraphM (F0 : Finset ℕ) (e : ℕ) (S : Finset ℕ) (Q J : ℝ) : Finset ℤ :=
  signedFinset (alignedIoc F0 e S 0 (Q ^ (J + 2)))

@[simp] theorem mem_smallGraphM {F0 S : Finset ℕ} {e : ℕ} {Q J : ℝ} {m : ℤ} :
    m ∈ smallGraphM F0 e S Q J ↔ m.natAbs ∈ alignedIoc F0 e S 0 (Q ^ (J + 2)) :=
  mem_signedFinset

/-- Exact arithmetic description for `F0 = b.primeFactors ∪ A_inner`. The mark
divides with its full multiplicity relative to `e`, even when `s ∣ e`. -/
theorem mem_smallGraphM_iff {A_inner S : Finset ℕ} {b e : ℕ} {Q J : ℝ} {m : ℤ} (hb : 0 < b) :
    m ∈ smallGraphM (b.primeFactors ∪ A_inner) e S Q J ↔
      m ≠ 0 ∧ m.natAbs.Coprime b ∧ (∀ p ∈ A_inner, ¬ p ∣ m.natAbs) ∧
      (m.natAbs : ℝ) ≤ Q ^ (J + 2) ∧ e ∣ m.natAbs ∧ ∃ s ∈ S, e * s ∣ m.natAbs := by
  rw [mem_smallGraphM, mem_alignedIoc, mem_roughIoc]
  constructor
  · rintro ⟨⟨hpos, _, hcut, hrough⟩, he, hs⟩
    refine ⟨Int.natAbs_pos.mp hpos, ?_, fun p hp => hrough p (mem_union_right _ hp), hcut, he, hs⟩
    exact Nat.coprime_of_dvd fun p hp hpm hpb =>
      hrough p (mem_union_left _ (hp.mem_primeFactors hpb hb.ne')) hpm
  · rintro ⟨hne, hcop, havoid, hcut, he, hs⟩
    have hpos := Int.natAbs_pos.mpr hne
    refine ⟨⟨hpos, Nat.cast_pos.mpr hpos, hcut, ?_⟩, he, hs⟩
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact fun hpm => (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, Nat.prime_of_mem_primeFactors hp, hpm, Nat.dvd_of_mem_primeFactors hp⟩) hcop
    · exact havoid p hp

/-- The facts needed for a signed slice. A parity condition on `e` suffices for all
members of `M`; in particular one can choose `e = 2` exactly in the forced case. -/
theorem smallGraphM_admissible {A_inner U S : Finset ℕ} {b e : ℕ} {Q J : ℝ} {m : ℤ}
    (hb : 0 < b) (hforce : 2 ∈ U → ¬ 2 ∣ b → 2 ∣ e)
    (hm : m ∈ smallGraphM (b.primeFactors ∪ A_inner) e S Q J) :
    m ≠ 0 ∧ m.natAbs.Coprime b ∧ (∀ p ∈ A_inner, ¬ p ∣ m.natAbs) ∧
      (2 ∈ U → ¬ 2 ∣ b → 2 ∣ m.natAbs) ∧ ∃ s ∈ S, s ∣ m.natAbs := by
  obtain ⟨hne, hcop, havoid, _, he, s, hs, hes⟩ := (mem_smallGraphM_iff hb).mp hm
  exact ⟨hne, hcop, havoid, fun h₂ hb₂ => (hforce h₂ hb₂).trans he,
    s, hs, (dvd_mul_left s e).trans hes⟩

private theorem aligned_pos {F0 S : Finset ℕ} {e : ℕ} {X Y : ℝ} :
    ∀ n ∈ alignedIoc F0 e S X Y, 0 < n :=
  fun _ hn => (mem_roughIoc.mp (mem_alignedIoc.mp hn).1).1

theorem card_smallGraphM (F0 : Finset ℕ) (e : ℕ) (S : Finset ℕ) (Q J : ℝ) :
    (smallGraphM F0 e S Q J).card = 2 * (alignedIoc F0 e S 0 (Q ^ (J + 2))).card :=
  card_signedFinset aligned_pos

/-- There is no `+1` endpoint cost: all magnitudes lie in `(0, ⌊Q^(J+2)⌋₊]`. -/
theorem cardM {F0 S : Finset ℕ} {e : ℕ} {Q J : ℝ} (hQ : 0 ≤ Q) :
    ((smallGraphM F0 e S Q J).card : ℝ) ≤ 2 * Q ^ (J + 2) := by
  let Y := Q ^ (J + 2)
  have hcard : (alignedIoc F0 e S 0 Y).card ≤ ⌊Y⌋₊ := calc
    _ ≤ (roughIoc F0 0 Y).card := card_filter_le ..
    _ ≤ (Finset.Ioc ⌊(0 : ℝ)⌋₊ ⌊Y⌋₊).card := card_filter_le ..
    _ = _ := by simp
  have hreal : ((alignedIoc F0 e S 0 Y).card : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast hcard
  rw [card_smallGraphM, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (hreal.trans (Nat.floor_le (Real.rpow_nonneg hQ _))) (by norm_num)

/-- Actual length on the `P`-axis at signed slope `m`. In particular `m` is *not*
replaced by `m.natAbs` in the translated window. -/
noncomputable def smallGraphLen (a : ℤ) (b : ℕ) (R Q : ℝ) (m : ℤ) : ℝ :=
  volume.real (mulSlice (Set.Icc (11 / 10 * R) (9 / 5 * R))
    (Set.Ioc ((b : ℝ) * R * Q / 4 - (a : ℝ)) ((b : ℝ) * R * Q / 2 - (a : ℝ))) (m : ℝ))

/-- Reindexing in the literal form of the positive-plus-negative Jacobian length sum. -/
theorem smallGraphLen_reindex (F0 : Finset ℕ) (e : ℕ) (S : Finset ℕ) (a : ℤ) (b : ℕ)
    (R Q J : ℝ) :
    (∑ m ∈ smallGraphM F0 e S Q J, smallGraphLen a b R Q m) =
      ∑ n ∈ alignedIoc F0 e S 0 (Q ^ (J + 2)),
        (volume.real (mulSlice (Set.Icc (11 / 10 * R) (9 / 5 * R))
          (Set.Ioc ((b : ℝ) * R * Q / 4 - a) ((b : ℝ) * R * Q / 2 - a)) n) +
        volume.real (mulSlice (Set.Icc (11 / 10 * R) (9 / 5 * R))
          (Set.Ioc ((b : ℝ) * R * Q / 4 - a) ((b : ℝ) * R * Q / 2 - a)) (-(n : ℝ)))) := by
  simpa only [smallGraphLen, Int.cast_natCast, Int.cast_neg] using
    sum_signedFinset (A := alignedIoc F0 e S 0 (Q ^ (J + 2))) aligned_pos (smallGraphLen a b R Q)

/-- Nonnegativity alone does not need primality: the factor at `0` is one, and
at every `p ≥ 1` it is nonnegative. -/
theorem eulerV_nonneg (F : Finset ℕ) : 0 ≤ eulerV F := by
  apply prod_nonneg
  intro p _
  by_cases hp : p = 0
  · norm_num [hp]
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero hp
  exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hp')).mpr hp')

section Sum

variable {a : ℤ} {b e : ℕ} {A_inner U S : Finset ℕ} {R Q J δ κ err : ℝ} {count : ℤ → ℕ}

local notation "F₀" => b.primeFactors ∪ A_inner
local notation "M₀" => smallGraphM F₀ e S Q J
local notation "I₀" => Set.Icc (11 / 10 * R) (9 / 5 * R)
local notation "W₀" => Set.Ioc ((b : ℝ) * R * Q / 4 - (a : ℝ)) ((b : ℝ) * R * Q / 2 - (a : ℝ))

/-- Signed-length version of the small graph sum. Each `m` pays one error, so the
entire error is at most `2 * Q^(J+2) * err`, including when the family is empty. -/
theorem small_graph_sum_lower_of_signed (hb : 0 < b) (hBA : Disjoint b.primeFactors A_inner)
    (hAU : Disjoint A_inner U) (hR : 1 < R) (hQ : 0 ≤ Q) (hκ : 0 ≤ κ) (herr : 0 ≤ err)
    (hlen : δ * b * R * Q * eulerV F₀ ≤ ∑ m ∈ M₀, smallGraphLen a b R Q m)
    (hcount : ∀ m ∈ M₀, smallGraphLen a b R Q m / (b.totient * Real.log (2 * R)) *
      (κ * eulerV U) - err ≤ (count m : ℝ)) :
    δ * κ * R * Q * eulerV (A_inner ∪ U) / Real.log (2 * R) - 2 * Q ^ (J + 2) * err ≤
      ((∑ m ∈ M₀, count m : ℕ) : ℝ) := by
  let D := (b.totient : ℝ) * Real.log (2 * R)
  let w := κ * eulerV U
  have hlog : 0 < Real.log (2 * R) := Real.log_pos (by linarith only [hR])
  have hD : 0 < D := mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hb)) hlog
  have hw : 0 ≤ w := mul_nonneg hκ (eulerV_nonneg U)
  have hmain : δ * κ * R * Q * eulerV (A_inner ∪ U) / Real.log (2 * R) =
      (δ * b * R * Q * eulerV F₀) / D * w := by
    rw [← eulerV_recombine hb hBA hAU]
    simp only [D, w, div_eq_mul_inv, mul_inv]
    ring
  rw [hmain]
  calc
    _ ≤ (∑ m ∈ M₀, smallGraphLen a b R Q m) / D * w - ((M₀).card : ℝ) * err :=
      sub_le_sub (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlen hD.le) hw)
        (mul_le_mul_of_nonneg_right (cardM hQ) herr)
    _ ≤ _ := by
      simpa only [sum_sub_distrib, ← sum_mul, ← sum_div, sum_const, nsmul_eq_mul, Nat.cast_sum] using
        sum_le_sum hcount

/-- Sum the slice counts directly from the paired length estimate of the Jacobian
step. The base modulus cancels exactly. No disjointness of `b.primeFactors` from
`U`, nonemptiness, or condition relating the counts at opposite signs is required. -/
theorem small_graph_sum_lower (hb : 0 < b) (hBA : Disjoint b.primeFactors A_inner)
    (hAU : Disjoint A_inner U) (hR : 1 < R) (hQ : 0 ≤ Q) (hκ : 0 ≤ κ) (herr : 0 ≤ err)
    (hlen : δ * b * R * Q * eulerV F₀ ≤ ∑ n ∈ alignedIoc F₀ e S 0 (Q ^ (J + 2)),
      (volume.real (mulSlice I₀ W₀ n) + volume.real (mulSlice I₀ W₀ (-(n : ℝ)))))
    (hcount : ∀ m ∈ M₀, smallGraphLen a b R Q m / (b.totient * Real.log (2 * R)) *
      (κ * eulerV U) - err ≤ (count m : ℝ)) :
    δ * κ * R * Q * eulerV (A_inner ∪ U) / Real.log (2 * R) - 2 * Q ^ (J + 2) * err ≤
      ((∑ m ∈ M₀, count m : ℕ) : ℝ) := by
  apply small_graph_sum_lower_of_signed hb hBA hAU hR hQ hκ herr _ hcount
  rw [smallGraphLen_reindex]
  exact hlen

end Sum

end Erdos970.MarkedSmall
