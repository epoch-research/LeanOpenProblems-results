import Submission.ESUpperChart

/-!
# From a cup or cap to a convexly independent set

For each vertex of a cup, choose a slope `m` separating the slopes of the edges
before it from those after it. Then `Y - m • X` strictly decreases up to that
vertex and strictly increases thereafter. Its strict upper half-space contains
the convex hull of the remaining vertices but not the chosen vertex. For a cap
use `-Y` in place of `Y`.
-/

open EuclideanGeometry

namespace ES107Upper
namespace Chain

section VertexSet
variable {α : Type*} {X : α → ℝ} {s : α → α → ℝ} {r : ℝ → ℝ → Prop} {P : Finset α} {n : ℕ}

/-- The underlying finite point set (discarding the unused part of `pt`). -/
noncomputable def vertices (C : Chain X s r P n) : Finset α := by
  classical exact (Finset.range n).image C.pt

theorem mem_vertices (C : Chain X s r P n) {p : α} : p ∈ C.vertices ↔ ∃ i < n, C.pt i = p := by
  classical simp [vertices]

theorem card_vertices (C : Chain X s r P n) : C.vertices.card = n := by
  classical
  have inc : StrictMonoOn (fun i => X (C.pt i)) (Set.Iio n) :=
    strictMonoOn_of_lt_add_one Set.ordConnected_Iio (fun i _ _ hi => C.asc i hi)
  have inj : Set.InjOn C.pt ↑(Finset.range n) := by
    intro i hi j hj h
    exact inc.injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (congrArg X h)
  exact (Finset.card_image_of_injOn inj).trans (Finset.card_range n)

theorem vertices_subset (C : Chain X s r P n) : C.vertices ⊆ P := by
  classical
  exact Finset.image_subset_iff.mpr fun i hi => C.mem i (Finset.mem_range.mp hi)

end VertexSet

/-- Strict increase along the steps from `i` to `j` gives a strict comparison. -/
private theorem lt_of_steps {β : Type*} [Preorder β] (f : ℕ → β) {i j : ℕ} (hij : i < j)
    (hs : ∀ k, i ≤ k → k < j → f k < f (k+1)) : f i < f j := by
  have hm : StrictMonoOn f (Set.Icc i j) := strictMonoOn_of_lt_add_one Set.ordConnected_Icc
    (fun k _ hk hk' => hs k hk.1 hk'.2)
  exact hm ⟨le_rfl, hij.le⟩ ⟨hij.le, le_rfl⟩ hij

/-- A number strictly between all edge slopes before `i` and all those at or after `i`. -/
private theorem cut_slope (e : ℕ → ℝ) {k i : ℕ} (inc : StrictMonoOn e (Set.Iic k)) (hi : i < k+2) :
    ∃ m : ℝ, (∀ j, j < i → e j < m) ∧ (∀ j, i ≤ j → j ≤ k → m < e j) := by
  have mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) : e a ≤ e b :=
    inc.monotoneOn (hab.trans hb) hb hab
  cases i with
  | zero =>
    refine ⟨e 0 - 1, fun j hj => by omega, fun j _ hj => ?_⟩
    exact (sub_one_lt _).trans_le (mono (Nat.zero_le j) hj)
  | succ i =>
    by_cases hk : i+1 ≤ k
    · obtain ⟨m,hl,hr⟩ := exists_between (inc (show i ≤ k by omega) hk (Nat.lt_succ_self i))
      exact ⟨m, fun j hj => (mono (by omega) (by omega)).trans_lt hl,
        fun j hj hj' => hr.trans_le (mono hj hj')⟩
    · refine ⟨e k + 1, fun j hj => ?_, fun j hj hj' => by omega⟩
      exact (mono (by omega) le_rfl).trans_lt (lt_add_one _)

variable {X Y : ℝ² →ₗ[ℝ] ℝ} {P : Finset ℝ²} {k n : ℕ}

/-- Every cup vertex is the unique minimizer on the cup of a linear functional. -/
theorem cup_strict_support (C : Chain X (slope X Y) (· < ·) P (k+2)) {i : ℕ} (hi : i < k+2) :
    ∃ F : ℝ² →ₗ[ℝ] ℝ, ∀ j, j < k+2 → j ≠ i → F (C.pt i) < F (C.pt j) := by
  let e (j : ℕ) := slope X Y (C.pt j) (C.pt (j+1))
  have inc : StrictMonoOn e (Set.Iic k) := by
    apply strictMonoOn_of_lt_add_one Set.ordConnected_Iic
    intro j _ _ hj
    exact C.bend j (by change j+1 ≤ k at hj; omega)
  obtain ⟨m,hL,hR⟩ := cut_slope e inc hi
  let F := Y - m • X
  have diff (j : ℕ) (hj : j ≤ k) : F (C.pt (j+1)) - F (C.pt j) =
      (e j - m) * (X (C.pt (j+1)) - X (C.pt j)) := by
    have dx := sub_ne_zero.mpr (C.asc j (by omega)).ne'
    simp only [F, e, slope, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      sub_mul, div_mul_cancel₀ _ dx]
    ring
  refine ⟨F, fun j hj hji => ?_⟩
  rcases lt_or_gt_of_ne hji with h | h
  · apply lt_of_steps (β := ℝᵒᵈ) (fun p => F (C.pt p)) h
    intro p _ hpi
    change F (C.pt (p+1)) < F (C.pt p)
    apply sub_neg.mp
    rw [diff p (by omega)]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (hL p hpi)) (sub_pos.mpr (C.asc p (by omega)))
  · apply lt_of_steps (fun p => F (C.pt p)) h
    intro p hip hpj
    apply sub_pos.mp
    rw [diff p (by omega)]
    exact mul_pos (sub_pos.mpr (hR p hip (by omega))) (sub_pos.mpr (C.asc p (by omega)))

/-- Strict support excludes each vertex from the convex hull of the others. -/
theorem cup_convexIndep (C : Chain X (slope X Y) (· < ·) P (k+2)) :
    ConvexIndep (C.vertices : Set ℝ²) := by
  classical
  intro p hp hconv
  obtain ⟨i,hi,rfl⟩ := C.mem_vertices.mp hp
  obtain ⟨F,hF⟩ := C.cup_strict_support hi
  have sub : (C.vertices : Set ℝ²) \ {C.pt i} ⊆ {q : ℝ² | F (C.pt i) < F q} := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := C.mem_vertices.mp hq.1
    exact hF j hj (fun e => hq.2 (Set.mem_singleton_iff.mpr (congrArg C.pt e)))
  exact lt_irrefl (F (C.pt i)) (convexHull_min sub (convex_halfSpace_gt F.isLinear _) hconv)

private theorem slope_neg (a b : ℝ²) : slope X (-Y) a b = -slope X Y a b := by
  simp only [slope, LinearMap.neg_apply]; ring

/-- Regarding a cap as a cup in the vertically reflected chart. The vertices themselves do not move. -/
noncomputable def reflectCap (C : Chain X (slope X Y) (· > ·) P n) :
    Chain X (slope X (-Y)) (· < ·) P n where
  pt := C.pt
  mem := C.mem
  asc := C.asc
  bend i hi := by simpa only [slope_neg, neg_lt_neg_iff] using C.bend i hi

theorem cap_convexIndep (C : Chain X (slope X Y) (· > ·) P (k+2)) :
    ConvexIndep (C.vertices : Set ℝ²) := C.reflectCap.cup_convexIndep

end Chain
end ES107Upper
