import Submission.Proof.Work.ComponentBound

/-!
# Strict sign patterns on an affine flat

Away from the zero set of the product, a Boolean vector records all the strict signs:
`true` means positive, `false` means negative. Each factor has constant sign on every
connected component of this complement by the intermediate value theorem.

`card_flat_strictSignPatterns` uses the same affine parametrization as `card_flat_components`.
`card_affineSubspace_strictSignPatterns` takes ambient sample points lying in an `AffineSubspace`
of dimension at most `k` and does not require the caller to supply coordinates on the flat.
-/

open Set MvPolynomial
open scoped Classical

namespace Erdos1083.Partition

variable {ι : Type*} {d k : ℕ}

/-- The strict sign vector where all factors are nonzero. At a zero, the corresponding bit
is defined to be `false`, but is not interpreted as a strict sign. -/
noncomputable def strictSignPattern (q : ι → MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) : ι → Bool :=
  fun j ↦ decide (0 < eval x (q j))

@[simp] theorem strictSignPattern_eq_true (q : ι → MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) (j : ι) :
    strictSignPattern q x j = true ↔ 0 < eval x (q j) := by simp [strictSignPattern]

theorem strictSignPattern_eq_false (q : ι → MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) (j : ι)
    (hj : eval x (q j) ≠ 0) : strictSignPattern q x j = false ↔ eval x (q j) < 0 := by
  simp [strictSignPattern, le_iff_lt_or_eq, hj]

variable [Fintype ι]

/-- Avoiding the product zero set is exactly avoiding the zero set of every factor. -/
theorem eval_prod_ne_zero_iff (q : ι → MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) :
    eval x (∏ j, q j) ≠ 0 ↔ ∀ j, eval x (q j) ≠ 0 := by
  simp [map_prod, Finset.prod_ne_zero_iff]

/-- Off the zero set, equality to a bit vector is the usual system of strict inequalities. -/
theorem strictSignPattern_eq_iff (q : ι → MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ)
    (hx : eval x (∏ j, q j) ≠ 0) (v : ι → Bool) :
    strictSignPattern q x = v ↔ ∀ j, if v j then 0 < eval x (q j) else eval x (q j) < 0 := by
  rw [funext_iff]
  apply forall_congr'
  intro j
  cases v j
  · exact strictSignPattern_eq_false q x j ((eval_prod_ne_zero_iff q x).mp hx j)
  · exact strictSignPattern_eq_true q x j

private theorem pos_iff_pos_on_preconnected {X : Type*} [TopologicalSpace X] {s : Set X}
    {f : X → ℝ} (hs : IsPreconnected s) (hf : ContinuousOn f s) (hn : ∀ z ∈ s, f z ≠ 0)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : 0 < f x ↔ 0 < f y := by
  suffices h : ∀ {a b}, a ∈ s → b ∈ s → 0 < f a → 0 < f b from ⟨h hx hy, h hy hx⟩
  intro a b ha hb hpos
  by_contra hneg
  obtain ⟨z, hz, hz0⟩ := hs.intermediate_value hb ha hf
    (show (0 : ℝ) ∈ Icc (f b) (f a) from ⟨le_of_not_gt hneg, hpos.le⟩)
  exact hn z hz hz0

/-- The strict sign vector is constant on each connected component of the product complement. -/
theorem strictSignPattern_eq_of_mem_connectedComponentIn (q : ι → MvPolynomial (Fin d) ℝ)
    {x y : Fin d → ℝ} (hy : y ∈ connectedComponentIn {z | eval z (∏ j, q j) ≠ 0} x) :
    strictSignPattern q x = strictSignPattern q y := by
  let U := {z | eval z (∏ j, q j) ≠ 0}
  have hx : x ∈ connectedComponentIn U x :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩)
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [strictSignPattern_eq_true]
  exact pos_iff_pos_on_preconnected isPreconnected_connectedComponentIn (q j).continuous_eval.continuousOn
    (fun z hz ↦ (eval_prod_ne_zero_iff q z).mp (connectedComponentIn_subset U x hz) j) hx hy

/-- On any finite labeled sample in the complement, the number of realized sign vectors is
at most the number of ambient connected components hit. Labels may have repeated locations. -/
theorem card_strictSignPatterns_le_components {α : Type*} (q : ι → MvPolynomial (Fin d) ℝ)
    (u : α → Fin d → ℝ) (S : Finset α) (hS : ∀ a ∈ S, eval (u a) (∏ j, q j) ≠ 0) :
    (S.image (fun a ↦ strictSignPattern q (u a))).card ≤
      (S.image (fun a ↦ connectedComponentIn {z | eval z (∏ j, q j) ≠ 0} (u a))).card := by
  let U := {z | eval z (∏ j, q j) ≠ 0}
  let rep (c : Set (Fin d → ℝ)) := Classical.epsilon (· ∈ c)
  apply Finset.card_le_card_of_surjOn (fun c ↦ strictSignPattern q (rep c))
  intro v hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
  let c := connectedComponentIn U (u a)
  have hrep : rep c ∈ c := Classical.epsilon_spec ⟨u a, mem_connectedComponentIn (hS a ha)⟩
  exact ⟨c, Finset.mem_image_of_mem _ ha, (strictSignPattern_eq_of_mem_connectedComponentIn q hrep).symm⟩

/-- Product-degree version, useful when a bound for the degree of the product is already known. -/
theorem card_flat_strictSignPatterns_prod (q : ι → MvPolynomial (Fin d) ℝ)
    (g : Fin d → MvPolynomial (Fin k) ℝ) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (S : Finset (Fin k → ℝ)) (hS : ∀ x ∈ S, eval (fun i ↦ eval x (g i)) (∏ j, q j) ≠ 0) :
    (S.image (fun x ↦ strictSignPattern q (fun i ↦ eval x (g i)))).card ≤
      (4 * (∏ j, q j).totalDegree + 4 * k + 1) ^ k :=
  (card_strictSignPatterns_le_components q _ S hS).trans (card_flat_components _ g hg S hS)

/-- Number of distinct strict sign vectors realized on a parametrized affine `k`-flat. -/
theorem card_flat_strictSignPatterns (q : ι → MvPolynomial (Fin d) ℝ)
    (g : Fin d → MvPolynomial (Fin k) ℝ) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (S : Finset (Fin k → ℝ)) (hS : ∀ x ∈ S, eval (fun i ↦ eval x (g i)) (∏ j, q j) ≠ 0) :
    (S.image (fun x ↦ strictSignPattern q (fun i ↦ eval x (g i)))).card ≤
      (4 * (∑ j, (q j).totalDegree) + 4 * k + 1) ^ k := by
  refine (card_flat_strictSignPatterns_prod q g hg S hS).trans (Nat.pow_le_pow_left ?_ _)
  have hdeg : (∏ j, q j).totalDegree ≤ ∑ j, (q j).totalDegree := totalDegree_finsetProd _ _
  omega

private theorem exists_affineParam_cover (L : AffineSubspace ℝ (Fin d → ℝ)) {a : Fin d → ℝ}
    (ha : a ∈ L) : ∃ g : Fin d → MvPolynomial (Fin (Module.finrank ℝ L.direction)) ℝ,
      (∀ i, (g i).totalDegree ≤ 1) ∧ (L : Set (Fin d → ℝ)) ⊆ range (fun x i ↦ eval x (g i)) := by
  let b := Module.finBasis ℝ L.direction
  let g (i : Fin d) : MvPolynomial (Fin (Module.finrank ℝ L.direction)) ℝ :=
    C (a i) + ∑ j, X j * C ((b j).val i)
  refine ⟨g, fun i ↦ (totalDegree_add ..).trans (max_le (by simp) ?_), ?_⟩
  · exact totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul ..).trans (by simp)
  · intro y hy
    let v : L.direction := ⟨y - a, AffineSubspace.vsub_mem_direction hy ha⟩
    refine ⟨fun j ↦ b.repr v j, ?_⟩
    funext i
    have hi := congrArg (fun w : L.direction ↦ w.val i) (b.sum_repr v)
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
    change _ = y i - a i at hi
    simp only [g, map_add, eval_C, map_sum, map_mul, eval_X]
    rw [hi]
    ring

/-- Ambient-sample version for an actual affine subspace of dimension at most `k`.
There are no nonemptiness, general-position or injectivity hypotheses. -/
theorem card_affineSubspace_strictSignPatterns (q : ι → MvPolynomial (Fin d) ℝ)
    (L : AffineSubspace ℝ (Fin d → ℝ)) (hk : Module.finrank ℝ L.direction ≤ k)
    (S : Finset (Fin d → ℝ)) (hL : (S : Set (Fin d → ℝ)) ⊆ L)
    (hS : ∀ x ∈ S, eval x (∏ j, q j) ≠ 0) :
    (S.image (strictSignPattern q)).card ≤ (4 * (∑ j, (q j).totalDegree) + 4 * k + 1) ^ k := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  obtain ⟨g, hg, hcover⟩ := exists_affineParam_cover L (hL ha)
  let φ (x : Fin (Module.finrank ℝ L.direction) → ℝ) (i : Fin d) := eval x (g i)
  have hsub : (S : Set _) ⊆ φ '' univ := by rw [Set.image_univ]; exact hL.trans hcover
  obtain ⟨T, _, hT⟩ := Finset.subset_set_image_iff.mp hsub
  have hn (x) (hx : x ∈ T) : eval (φ x) (∏ j, q j) ≠ 0 :=
    hS _ (hT ▸ Finset.mem_image_of_mem φ hx)
  rw [← hT, Finset.image_image]
  refine (card_flat_strictSignPatterns q g hg T hn).trans ?_
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) hk)

end Erdos1083.Partition
