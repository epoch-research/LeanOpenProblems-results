import Submission.CloudInputs

/-! # Source-cardinality clipping for Euclidean pairs

The point test reflects target coordinate zero. The ray test uses the two unreflected
secants from one fixed pair of pins. At unit scales the pins cancel, so in both tests a
null subbag gives a family of congruent matches. Projection to the source then bounds
its size by the number of source sites. In dimension at least four the degree budgets
can pay this whole number; no classification or removal of motions is needed.

The general `PhysicalClipInputs` chart and normalized-ray theorems also cover the usual
case of pins in the cloud. The direct argument for real endpoints needs only `CloudInputs`.
-/

namespace Erdos1083.EuclideanCloudClipping

open CloudCharge
open scoped EuclideanGeometry

variable {k : Type} [Field k] {d m : ℕ} {ι : Type*}

/-- The source of the ordered match `z`, in the original real frame mapped by `ρ`. -/
abbrev a (ρ : ℝ →+* k) (z : ℝ^d × ℝ^d) (i : Fin d) : k := ρ (z.1 i)

/-- The target of the ordered match `z`. -/
abbrev b (ρ : ℝ →+* k) (z : ℝ^d × ℝ^d) (i : Fin d) : k := ρ (z.2 i)

/-- Only the root point test changes parity, and only on the target's first axis. -/
abbrev rootB (ρ : ℝ →+* k) (z : ℝ^(m+1) × ℝ^(m+1)) : Fin (m+1) → k :=
  Fin.cons (-b ρ z 0) (Fin.tail (b ρ z))

/-- A raw ray from `p` to `q`: target on `inl`, source on `inr`, no rescaling. -/
def raw (ρ : ℝ →+* k) (p q : ℝ^d × ℝ^d) : Fin d ⊕ Fin d → k :=
  Sum.elim (b ρ q - b ρ p) (a ρ q - a ρ p)

private theorem map_dist_sq (ρ : ℝ →+* k) (x y : ℝ^d) :
    ρ (dist x y ^ 2) = ∑ i, (ρ (x i) - ρ (y i)) ^ 2 := by
  simp only [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs, map_sum, map_pow, map_sub]

/-- Split nullity over `k` is exactly equality of the two real distances. No order on
`k` is needed: the two quadratic sums come from `ℝ` and `ρ` is injective. -/
theorem eqDist_iff (ρ : ℝ →+* k) (z q : ℝ^d × ℝ^d) :
    EqDist (a ρ z) (b ρ z) (a ρ q) (b ρ q) ↔ dist z.1 q.1 = dist z.2 q.2 := by
  unfold EqDist a b
  rw [← map_dist_sq ρ z.1 q.1, ← map_dist_sq ρ z.2 q.2, ρ.injective.eq_iff,
    sq_eq_sq₀ dist_nonneg dist_nonneg]

/-- An equal-length pair supplies the unflipped field equation used for incidences. -/
theorem eqDist_of_dist_eq (ρ : ℝ →+* k) {z q : ℝ^d × ℝ^d}
    (h : dist z.1 q.1 = dist z.2 q.2) : EqDist (a ρ z) (b ρ z) (a ρ q) (b ρ q) :=
  (eqDist_iff ρ z q).2 h

private theorem rootB_sq (ρ : ℝ →+* k) (z q : ℝ^(m+1) × ℝ^(m+1)) :
    (∑ i, (rootB ρ z i - rootB ρ q i) ^ 2) = ∑ i, (b ρ z i - b ρ q i) ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  refine Fin.cases ?_ (fun _ => rfl) i
  change (-b ρ z 0 - -b ρ q 0) ^ 2 = (b ρ z 0 - b ρ q 0) ^ 2
  ring

/-- `tag` records the actual ordered pair, without duplicating a match in `U`. Two
labels with the same source then have targets at distance zero, hence are equal. -/
theorem card_le_source {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {U : Finset ι} {Q : Finset X} (tag : ι → X × Y) (hi : Set.InjOn tag ↑U)
    (hs : ∀ i ∈ U, (tag i).1 ∈ Q)
    (hc : ∀ i ∈ U, ∀ j ∈ U, dist (tag i).1 (tag j).1 = dist (tag i).2 (tag j).2) :
    U.card ≤ Q.card := by
  apply Finset.card_le_card_of_injOn (fun i => (tag i).1) (fun i h => hs i h)
  intro i hiU j hjU he
  apply hi hiU hjU
  refine Prod.ext he (dist_eq_zero.mp ?_)
  simpa only [he, dist_self] using (hc i hiU j hjU).symm

/-- Tagged root subcloud; it suffices that its sources lie in `Q`. -/
theorem rootTagged (ρ : ℝ →+* k) {Q : Finset (ℝ^(m+1))} {Z : Finset ι}
    (tag : ι → ℝ^(m+1) × ℝ^(m+1)) (hi : Set.InjOn tag ↑Z)
    (hs : ∀ i ∈ Z, (tag i).1 ∈ Q) {D mult : ℕ} (hQ : Q.card ≤ mult * D ^ m) :
    PointClip Z (fun i => a ρ (tag i)) (fun i => rootB ρ (tag i)) D mult := by
  intro U hU hn
  refine (card_le_source tag (hi.mono hU) (fun i h => hs i (hU h)) ?_).trans hQ
  intro i hiU j hjU
  apply (eqDist_iff ρ (tag i) (tag j)).1
  simpa only [EqDist, rootB_sq] using hn i hiU j hjU

/-- The full root product, with multiplier exactly one. -/
theorem root (ρ : ℝ →+* k) (Q : Finset (ℝ^(m+1))) {D : ℕ} (hQ : Q.card ≤ D ^ m) :
    PointClip (Q ×ˢ Q) (a ρ) (rootB ρ) D 1 :=
  rootTagged ρ (Q := Q) id Function.injective_id.injOn
    (fun _ h => (Finset.mem_product.mp h).1) (by simpa only [one_mul] using hQ)

/-- `p` is fixed for the entire tagged ray subcloud. The null test quantifies over
independent scales; at `(1,1)` subtraction cancels the same pins in both rays. -/
theorem raysTagged (ρ : ℝ →+* k) (p : ℝ^(m+1) × ℝ^(m+1)) {Q : Finset (ℝ^(m+1))}
    {Z : Finset ι} (tag : ι → ℝ^(m+1) × ℝ^(m+1)) (hi : Set.InjOn tag ↑Z)
    (hs : ∀ i ∈ Z, (tag i).1 ∈ Q) {D mult : ℕ} (hm : 1 ≤ m)
    (hQ : Q.card ≤ mult * D ^ (m-1)) : RayClip Z (fun i => raw ρ p (tag i)) D mult := by
  intro U hU hn
  have hcard : U.card ≤ Q.card := by
    apply card_le_source tag (hi.mono hU) (fun i h => hs i (hU h))
    intro i hiU j hjU
    apply (eqDist_iff ρ (tag i) (tag j)).1
    simpa only [one_smul, EqDist, raw, Function.comp_apply, Sum.elim_inr, Sum.elim_inl,
      Pi.sub_apply, sub_sub_sub_cancel_right] using hn i hiU j hjU 1 1
  change U.card * D ≤ mult * D ^ m
  calc
    U.card * D ≤ (mult * D ^ (m-1)) * D := Nat.mul_le_mul_right D (hcard.trans hQ)
    _ = mult * D ^ m := by rw [Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]

/-- Any subbag `Z` of the product and any positive ray multiplier. The source budget
is the only use of the high-dimensional size estimate. -/
theorem rays (ρ : ℝ →+* k) (p : ℝ^(m+1) × ℝ^(m+1)) {Q : Finset (ℝ^(m+1))}
    {Z : Finset (ℝ^(m+1) × ℝ^(m+1))} (hZ : Z ⊆ Q ×ˢ Q) {D mult : ℕ} (hm : 1 ≤ m)
    (hQ : Q.card ≤ D ^ (m-1)) (hmult : 1 ≤ mult) : RayClip Z (raw ρ p) D mult :=
  raysTagged ρ p (Q := Q) id Function.injective_id.injOn
    (fun _ h => (Finset.mem_product.mp (hZ h)).1) hm (hQ.trans (Nat.le_mul_of_pos_left _ hmult))

end Erdos1083.EuclideanCloudClipping
