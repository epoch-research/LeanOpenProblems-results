import FormalConjecturesForMathlib.Geometry.Metric
import FormalConjecturesForMathlib.Geometry.Euclidean
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Root equal-distance energy

A flag is ordered in *label order*: `((p,q),(r,s))` is compatible when
`dist p r = dist q s`. The two labels are independently chosen from the whole
square `P ×ˢ P`. There is no restriction on repeated points, orientation, or
how a flag might be witnessed. In particular we count flags, not their witnesses.

`energy_lower` is unconditional. `energy_gap_le` performs the finite exponent
calculation at `rootScale d n = n^(2/d)`. The only geometric input to
`eventually_le_minimalDistinctDistances` is an explicit `UniformOracle` on small-distance
inputs. The point-set version feeds the existing grid/little-o reduction directly.
-/

namespace Erdos1083.RootEnergy

open Finset Filter
open scoped EuclideanGeometry

noncomputable section

section Flags

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The physical-chart split-null test, stated without squaring or choosing coordinates. -/
def Compatible (a b : X × Y) : Prop := dist a.1 b.1 = dist a.2 b.2

theorem compatible_iff_split_zero (a b : X × Y) :
    Compatible a b ↔ dist a.1 b.1 ^ 2 - dist a.2 b.2 ^ 2 = 0 := by
  rw [sub_eq_zero, sq_eq_sq₀ dist_nonneg dist_nonneg, Compatible]

/-- Oriented flags of a red and a blue label set; even coincident labels are allowed. -/
def flags (S T : Finset (X × Y)) : Finset ((X × Y) × (X × Y)) := by
  classical exact (S ×ˢ T).filter fun e => Compatible e.1 e.2

@[simp] theorem mem_flags {S T : Finset (X × Y)} {e : (X × Y) × (X × Y)} :
    e ∈ flags S T ↔ e.1 ∈ S ∧ e.2 ∈ T ∧ Compatible e.1 e.2 := by
  simp only [flags, mem_filter, mem_product, and_assoc]

/-- All flags in the root instance, with the same full square in both colors. -/
def zeroFlags (P : Finset X) := flags (P ×ˢ P) (P ×ˢ P)

@[simp] theorem mem_zeroFlags {P : Finset X} {e : (X × X) × (X × X)} :
    e ∈ zeroFlags P ↔ e.1 ∈ P ×ˢ P ∧ e.2 ∈ P ×ˢ P ∧ Compatible e.1 e.2 := mem_flags

/-- The version excluding only coincident labels, not any other incidences. -/
def offDiagFlags (P : Finset X) : Finset ((X × X) × (X × X)) := by
  classical exact (P ×ˢ P).offDiag.filter fun e => Compatible e.1 e.2

@[simp] theorem mem_offDiagFlags {P : Finset X} {e : (X × X) × (X × X)} :
    e ∈ offDiagFlags P ↔ e.1 ∈ P ×ˢ P ∧ e.2 ∈ P ×ˢ P ∧ e.1 ≠ e.2 ∧ Compatible e.1 e.2 := by
  simp only [offDiagFlags, mem_filter, mem_offDiag, and_assoc]

/-- Restoring the coincident labels costs exactly `#P ^ 2`. -/
theorem card_zeroFlags_eq_diag_add (P : Finset X) :
    #(zeroFlags P) = #P ^ 2 + #(offDiagFlags P) := by
  classical
  let S := P ×ˢ P
  have h : zeroFlags P = S.diag ∪ offDiagFlags P := by
    ext ⟨a,b⟩
    simp only [mem_union, mem_zeroFlags, mem_diag, mem_offDiagFlags, S]
    by_cases hab : a = b <;> simp [Compatible, hab]
  have hsub : offDiagFlags P ⊆ S.offDiag := filter_subset ..
  rw [h, card_union_of_disjoint ((disjoint_diag_offDiag S).mono_right hsub)]
  simp [S, sq]

/-- Any actual compatibility clique in the square has at most one target per source.
This applies to a true maximal-null graph (indeed to any pairwise compatible trace),
not to points merely close to such a graph. -/
theorem card_clique_le {P : Finset X} {Q : Finset Y} {A : Finset (X × Y)}
    (hA : A ⊆ P ×ˢ Q) (h : ∀ a ∈ A, ∀ b ∈ A, Compatible a b) : #A ≤ #P := by
  apply card_le_card_of_injOn Prod.fst (fun a ha => (mem_product.mp (hA ha)).1)
  intro a ha b hb hab
  refine Prod.ext hab (dist_eq_zero.mp ?_)
  rw [← h a ha b hb, hab, dist_self]

omit [MetricSpace X] [MetricSpace Y] in
/-- In particular, a graph of *any* function meets the physical square in at most `#P`
labels. No extension, injectivity or classification of partial isometries is needed. -/
theorem card_graph_le [DecidableEq Y] (P : Finset X) (Q : Finset Y) (g : X → Y) :
    #((P ×ˢ Q).filter fun a => a.2 = g a.1) ≤ #P := by
  apply card_le_card_of_injOn Prod.fst (fun a ha => (mem_product.mp (mem_filter.mp ha).1).1)
  intro a ha b hb hab
  exact Prod.ext hab (((mem_filter.mp ha).2.trans (congrArg g hab)).trans (mem_filter.mp hb).2.symm)

/-- All *ordered* segments of a given length, including the zero-length segments. -/
def distanceFiber (P : Finset X) (r : ℝ) : Finset (X × X) :=
  (P ×ˢ P).filter fun a => dist a.1 a.2 = r

private theorem dist_mem_palette {P : Finset X} {a b : X} (ha : a ∈ P) (hb : b ∈ P) :
    dist a b ∈ insert 0 (distanceSet P) := by
  by_cases h : a = b
  · simp [h]
  · exact mem_insert_of_mem <| mem_image.mpr ⟨(a,b), mem_offDiag.mpr ⟨ha,hb,h⟩, rfl⟩

theorem card_insert_zero_distanceSet (P : Finset X) :
    #(insert 0 (distanceSet P)) = distinctDistances P + 1 := by
  apply card_insert_of_notMem
  intro h
  obtain ⟨⟨a,b⟩, hab, h0⟩ := mem_image.mp h
  exact (mem_offDiag.mp hab).2.2 (dist_eq_zero.mp h0)

theorem sum_card_distanceFiber (P : Finset X) :
    ∑ r ∈ insert 0 (distanceSet P), #(distanceFiber P r) = #P ^ 2 := by
  have h := card_eq_sum_card_fiberwise (s := P ×ˢ P) (t := insert 0 (distanceSet P))
    (f := fun a => dist a.1 a.2) (fun a ha =>
      dist_mem_palette (mem_product.mp ha).1 (mem_product.mp ha).2)
  simpa only [distanceFiber, card_product, sq] using h.symm

/-- Exact energy identity. Within each distance fiber we transpose the four endpoints
from label order to segment order; this is a bijection even when endpoints repeat. -/
theorem card_zeroFlags_eq_sum_sq (P : Finset X) :
    #(zeroFlags P) = ∑ r ∈ insert 0 (distanceSet P), #(distanceFiber P r) ^ 2 := by
  rw [card_eq_sum_card_fiberwise (s := zeroFlags P) (t := insert 0 (distanceSet P))
    (f := fun e => dist e.1.1 e.2.1) (fun e he => dist_mem_palette
      (mem_product.mp (mem_zeroFlags.mp he).1).1 (mem_product.mp (mem_zeroFlags.mp he).2.1).1)]
  refine sum_congr rfl fun r _ => ?_
  rw [sq, ← card_product]
  apply card_equiv (.prodProdProdComm X X X X)
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp only [mem_filter, mem_zeroFlags, mem_product, Compatible, distanceFiber,
    Equiv.prodProdProdComm_apply]
  grind

/-- Cauchy–Schwarz with the zero bucket included. All arithmetic is in `ℕ`, with
no assumptions on `P` (not even nonemptiness). -/
theorem energy_lower (P : Finset X) :
    #P ^ 4 ≤ (distinctDistances P + 1) * #(zeroFlags P) := by
  calc
    #P ^ 4 = (#P ^ 2) ^ 2 := by ring
    _ = (∑ r ∈ insert 0 (distanceSet P), #(distanceFiber P r)) ^ 2 := by rw [sum_card_distanceFiber]
    _ ≤ #(insert 0 (distanceSet P)) * ∑ r ∈ insert 0 (distanceSet P), #(distanceFiber P r) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ = _ := by rw [card_insert_zero_distanceSet, card_zeroFlags_eq_sum_sq]

end Flags

/-! ## The real root scale and the cost of exceptional terms -/

/-- Real, unrounded root radius. Thus `R ^ d = n ^ 2`, not `R = n`. -/
def rootScale (d n : ℕ) : ℝ := (n : ℝ) ^ (2 / (d : ℝ))

theorem rootScale_pow {d : ℕ} (hd : 0 < d) (n : ℕ) : rootScale d n ^ d = (n : ℝ) ^ 2 := by
  rw [rootScale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), div_mul_cancel₀ _
    (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_two]

theorem rootScale_budget {d : ℕ} (hd : 0 < d) (n : ℕ) (ε : ℝ) :
    rootScale d n ^ (2 * (d : ℝ) - 1 + ε) = (n : ℝ) ^ (4 - 2 / (d : ℝ) + 2 * ε / d) := by
  rw [rootScale, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  field_simp [Nat.cast_ne_zero.mpr hd.ne']
  ring

theorem diag_le_budget {d n : ℕ} (hd : 0 < d) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (n : ℝ) ^ 2 ≤ rootScale d n ^ (2 * (d : ℝ) - 1 + ε) := by
  rw [← rootScale_pow hd, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by positivity))
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  linarith

/-- If a cutting oracle uses natural radii, rounding the root scale up in its
budget costs only a constant `2 ^ u` at any fixed nonnegative exponent `u`. -/
theorem ceil_rootScale_rpow_le {d n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    (⌈rootScale d n⌉₊ : ℝ) ^ u ≤ 2 ^ u * rootScale d n ^ u := by
  have hR : 1 ≤ rootScale d n := Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by positivity)
  have hceil := (Nat.ceil_lt_add_one (zero_le_one.trans hR)).le
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (zero_le_one.trans hR)]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) hu

/-- For every fixed positive richness constant, eventually even a clique of `n` labels
is strictly below threshold. Apply `card_clique_le` to the actual chart trace. -/
theorem eventually_lt_rich_threshold {d : ℕ} (hd : 3 ≤ d) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) < L * rootScale d n ^ ((d : ℝ) - 1) := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 2 / (d : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ((div_lt_one hd0).mpr hd'))).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop L⁻¹, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn₁
  have hpow : 2 / (d : ℝ) * (d - 1) = 1 + (1 - 2 / (d : ℝ)) := by field_simp; ring
  rw [rootScale, ← Real.rpow_mul hn₀.le, hpow, Real.rpow_add hn₀, Real.rpow_one, mul_left_comm]
  simpa only [mul_one] using mul_lt_mul_of_pos_left ((inv_lt_iff_one_lt_mul₀' hL).mp hn) hn₀

/-- In particular no true compatibility clique can trigger the rich-clique exception
at this root, uniformly over *all* `n`-point sets and all their traces. -/
theorem eventually_cliques_small {X : Type*} [MetricSpace X] {d : ℕ} (hd : 3 ≤ d)
    {L : ℝ} (hL : 0 < L) : ∀ᶠ n : ℕ in atTop, ∀ P : Finset X, #P = n →
      ∀ A ⊆ P ×ˢ P, (∀ a ∈ A, ∀ b ∈ A, Compatible a b) →
        (#A : ℝ) < L * rootScale d n ^ ((d : ℝ) - 1) := by
  filter_upwards [eventually_lt_rich_threshold hd hL] with n hn
  rintro P rfl A hA h
  exact lt_of_le_of_lt (Nat.cast_le.mpr (card_clique_le hA h)) hn

/-! ## Numerical obstruction and the uniform conditional reduction -/

/-- Finite `ℕ`/`ℝ` bridge. Under the small-distance hypothesis the exponent gap costs
`n ^ (δ - 2ε/d) ≤ 2C`. The `2` absorbs the zero bucket when at least one distance occurs.
There is no asymptotic notation, rounding, or geometric hypothesis in this lemma. -/
theorem energy_gap_le {d n s E : ℕ} {δ ε C : ℝ} (hd : 0 < d) (hn : 0 < n) (hs : 1 ≤ s)
    (hCS : n ^ 4 ≤ (s + 1) * E) (hsmall : (s : ℝ) ≤ (n : ℝ) ^ (2 / (d : ℝ) - δ))
    (hbound : (E : ℝ) ≤ C * rootScale d n ^ (2 * (d : ℝ) - 1 + ε)) :
    (n : ℝ) ^ (δ - 2 * ε / (d : ℝ)) ≤ 2 * C := by
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hCS' : (n : ℝ) ^ 4 ≤ ((s : ℝ) + 1) * E := by exact_mod_cast hCS
  have hs' : (s : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (2 / (d : ℝ) - δ) := by
    linarith only [show (1 : ℝ) ≤ s from Nat.one_le_cast.mpr hs, hsmall]
  rw [rootScale_budget hd] at hbound
  apply le_of_mul_le_mul_right (a := (n : ℝ) ^ (4 - (δ - 2 * ε / (d : ℝ)))) _
    (Real.rpow_pos_of_pos hn₀ _)
  calc
    _ = (n : ℝ) ^ (4 : ℝ) := by rw [← Real.rpow_add hn₀]; congr 1; ring
    _ = (n : ℝ) ^ 4 := by norm_num
    _ ≤ ((s : ℝ) + 1) * E := hCS'
    _ ≤ (2 * (n : ℝ) ^ (2 / (d : ℝ) - δ)) * (C * (n : ℝ) ^ (4 - 2 / (d : ℝ) + 2 * ε / d)) :=
      mul_le_mul hs' hbound (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [mul_mul_mul_comm, ← Real.rpow_add hn₀]; congr 2; ring

/-- The root consequence required of an incidence theorem: *all* oriented flags,
uniformly over sufficiently large `n` and all small-distance `n`-point sets.
Neither an incidence estimate nor physical polynomial caps are assumed elsewhere. -/
def IncidenceBound (X : Type*) [MetricSpace X] (d : ℕ) (δ ε C : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset X, #P = n →
    (distinctDistances P : ℝ) ≤ (n : ℝ) ^ (2 / (d : ℝ) - δ) →
    (#(zeroFlags P) : ℝ) ≤ C * rootScale d n ^ (2 * (d : ℝ) - 1 + ε)

/-- Fix `d, δ`; the constant and the threshold on `n` may depend on `ε` (and on
`d, δ`), but may not depend on the point set. -/
def UniformOracle (X : Type*) [MetricSpace X] (d : ℕ) (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ IncidenceBound X d δ ε C

variable {X : Type*} [MetricSpace X] {d : ℕ} {δ ε C : ℝ}

/-- If the oracle already counts every noncoincident flag, add the diagonals once,
increasing its constant by `1`. This does not discard translations or other true flags. -/
theorem incidenceBound_of_offDiag (hd : 0 < d) (hε : 0 ≤ ε)
    (h : ∀ᶠ n : ℕ in atTop, ∀ P : Finset X, #P = n →
      (distinctDistances P : ℝ) ≤ (n : ℝ) ^ (2 / (d : ℝ) - δ) →
      (#(offDiagFlags P) : ℝ) ≤ C * rootScale d n ^ (2 * (d : ℝ) - 1 + ε)) :
    IncidenceBound X d δ ε (C + 1) := by
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hP hn
  rintro P rfl hs
  rw [card_zeroFlags_eq_diag_add, Nat.cast_add, Nat.cast_pow, add_mul, one_mul, add_comm]
  exact add_le_add (hP P rfl hs) (diag_le_budget hd hn hε)

private theorem one_le_distinctDistances {P : Finset X} (hP : 1 < #P) : 1 ≤ distinctDistances P := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hP
  exact card_pos.mpr ⟨dist a b, mem_image.mpr ⟨(a,b), mem_offDiag.mpr ⟨ha,hb,hab⟩, rfl⟩⟩

/-- A *single* loss with `2ε/d < δ` suffices, even if `2/d - δ ≤ 0`. -/
theorem eventually_lt_distinctDistances_of_bound (hd : 0 < d) (hgap : 2 * ε / (d : ℝ) < δ)
    (h : IncidenceBound X d δ ε C) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset X, #P = n →
      (n : ℝ) ^ (2 / (d : ℝ) - δ) < (distinctDistances P : ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ - 2 * ε / (d : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h, ht.eventually_gt_atTop (2 * C), eventually_ge_atTop (2 : ℕ)] with n hn hg hn₂
  rintro P rfl
  exact lt_of_not_ge fun hs => hg.not_ge <| energy_gap_le hd (by omega) (one_le_distinctDistances hn₂)
    (energy_lower P) hs (hn P rfl hs)

/-- Exactly the point-set lower-bound input to `Erdos1083.grid_upper_reduces_to_lower`
when `X = ℝ^d` and the oracle is supplied at each `δ > 0`. -/
theorem eventually_le_distinctDistances_of_oracle (hd : 0 < d) (hδ : 0 < δ)
    (H : UniformOracle X d δ) : ∀ᶠ n : ℕ in atTop, ∀ P : Finset X, #P = n →
      (n : ℝ) ^ (2 / (d : ℝ) - δ) ≤ (distinctDistances P : ℝ) := by
  obtain ⟨C, -, hC⟩ := H (δ * (d : ℝ) / 4) (by positivity)
  have hε : 2 * (δ * (d : ℝ) / 4) / d = δ / 2 := by
    field_simp [Nat.cast_ne_zero.mpr hd.ne']; norm_num
  exact (eventually_lt_distinctDistances_of_bound hd (hε.trans_lt (half_lt_self hδ)) hC).mono
    fun _ hn P hP => (hn P hP).le

/-- The requested minimum in real Euclidean space, without importing the grid or a
conjecture statement. Positivity of dimension supplies actual minimizers of each size. -/
theorem eventually_le_minimalDistinctDistances (hd : 3 ≤ d) (hδ : 0 < δ)
    (H : UniformOracle (ℝ^d) d δ) : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (2 / (d : ℝ) - δ) ≤ (minimalDistinctDistances (ℝ^d) n : ℝ) := by
  let : NeZero d := ⟨by omega⟩
  filter_upwards [eventually_le_distinctDistances_of_oracle (by omega : 0 < d) hδ H] with n hn
  obtain ⟨S,hS⟩ := Infinite.exists_subset_card_eq (ℝ^d) n
  obtain ⟨P,hP,hmin⟩ := Nat.sInf_mem (s := {m : ℕ | ∃ A : Finset (ℝ^d),
    #A = n ∧ distinctDistances A = m}) ⟨_, S, hS, rfl⟩
  change distinctDistances P = minimalDistinctDistances (ℝ^d) n at hmin
  exact hmin ▸ hn P hP

end

end Erdos1083.RootEnergy
