import FormalConjecturesUtil

/-!
# Geometry for the Erdős–Szekeres lower construction

The chains are defined by the determinant of *every* increasing-x triple.
For the polygon bound we only need the necessary condition `TriangleFree`:
no point is strictly inside a triangle of other points. This condition and
both chains depend only on the ordered triple signs.
-/

open EuclideanGeometry

namespace Erdos107.Lower

noncomputable section

/-- Twice the signed area in the coordinate order `0, 1`. -/
def turn (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

lemma turn_rotate (a b c : ℝ²) : turn b c a = turn a b c := by unfold turn; ring

lemma turn_swap (a b c : ℝ²) : turn a c b = -turn a b c := by unfold turn; ring

lemma turn_swap_first (a b c : ℝ²) : turn b a c = -turn a b c := by unfold turn; ring

lemma turn_sum (a b c p : ℝ²) : turn b c p + turn c a p + turn a b p = turn a b c := by
  unfold turn; ring

/-- A condition on all triples, taken in increasing order of *coordinate*, not of point label. -/
def OnTriples (s : Finset ℝ²) (f : ℝ → Prop) : Prop :=
  ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ∀ ⦃c⦄, c ∈ s → a 0 < b 0 → b 0 < c 0 → f (turn a b c)

abbrev Cup (s : Finset ℝ²) := OnTriples s (0 < ·)
abbrev Cap (s : Finset ℝ²) := OnTriples s (· < 0)

lemma OnTriples.mono {s t : Finset ℝ²} {f : ℝ → Prop} (h : OnTriples s f) (ht : t ⊆ s) :
    OnTriples t f := fun _ ha _ hb _ hc => h (ht ha) (ht hb) (ht hc)

structure Regular (s : Finset ℝ²) : Prop where
  xInj : Set.InjOn (fun p : ℝ² => p 0) (s : Set ℝ²)
  nonflat : OnTriples s (· ≠ 0)

lemma Regular.mono {s t : Finset ℝ²} (h : Regular s) (ht : t ⊆ s) : Regular t :=
  ⟨h.xInj.mono (by exact_mod_cast ht), h.nonflat.mono ht⟩

/-- No strictly positively oriented triangle traps a fourth point. -/
def TriangleFree (s : Finset ℝ²) : Prop :=
  ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ∀ ⦃c⦄, c ∈ s → ∀ ⦃p⦄, p ∈ s →
    0 < turn a b p → 0 < turn b c p → 0 < turn c a p → False

/-- The three signed subareas, divided by the total area, are barycentric coordinates. -/
lemma mem_convexHull_of_turns {s : Set ℝ²} {a b c p : ℝ²} (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hab : 0 < turn a b p) (hbc : 0 < turn b c p) (hca : 0 < turn c a p) :
    p ∈ convexHull ℝ s := by
  have hs := turn_sum a b c p
  have hd : 0 < turn a b c := by linarith
  apply mem_convexHull_of_exists_fintype
    ![turn b c p / turn a b c, turn c a p / turn a b c, turn a b p / turn a b c] ![a, b, c]
  · intro i
    fin_cases i <;> dsimp <;> positivity
  · rw [Fin.sum_univ_three]
    change turn b c p / turn a b c + turn c a p / turn a b c + turn a b p / turn a b c = 1
    rw [← add_div, ← add_div, hs, div_self hd.ne']
  · intro i
    fin_cases i <;> assumption
  · rw [Fin.sum_univ_three]
    apply PiLp.ext
    intro i
    change turn b c p / turn a b c * a i + turn c a p / turn a b c * b i +
      turn a b p / turn a b c * c i = p i
    field_simp [hd.ne']
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> unfold turn <;> ring

lemma triangleFree_of_convexIndep {s : Finset ℝ²} (h : ConvexIndep (s : Set ℝ²)) :
    TriangleFree s := by
  intro a ha b hb c hc p hp hab hbc hca
  apply h p hp
  apply mem_convexHull_of_turns (a := a) (b := b) (c := c) _ _ _ hab hbc hca
  · refine ⟨ha, ?_⟩
    rintro (rfl : a = p)
    simp [turn] at hab
  · refine ⟨hb, ?_⟩
    rintro (rfl : b = p)
    simp [turn] at hbc
  · refine ⟨hc, ?_⟩
    rintro (rfl : c = p)
    simp [turn] at hca

lemma turn_zero_of_collinear {s : Set ℝ²} (h : Collinear ℝ s) {a b c : ℝ²}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : turn a b c = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem ha).mp h
  obtain ⟨r, rfl⟩ := hv b hb
  obtain ⟨t, rfl⟩ := hv c hc
  simp [turn, vadd_eq_add, smul_eq_mul]
  ring

/-- Nonzero turns on increasing triples suffice: sort three distinct points using x-injectivity. -/
lemma Regular.nonTrilinear {s : Finset ℝ²} (hr : Regular s) : NonTrilinear (s : Set ℝ²) := by
  intro a ha b hb c hc hnab hnbc hnac hcol
  have hab : a 0 ≠ b 0 := fun h => hnab (hr.xInj ha hb h)
  have hbc : b 0 ≠ c 0 := fun h => hnbc (hr.xInj hb hc h)
  have hac : a 0 ≠ c 0 := fun h => hnac (hr.xInj ha hc h)
  have hsub : ({a, b, c} : Set ℝ²) ⊆ s := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ha, hb, hc⟩
  have bad {i j k : ℝ²} (hi : i ∈ ({a, b, c} : Set ℝ²)) (hj : j ∈ ({a, b, c} : Set ℝ²))
      (hk : k ∈ ({a, b, c} : Set ℝ²)) (hij : i 0 < j 0) (hjk : j 0 < k 0) : False :=
    hr.nonflat (hsub hi) (hsub hj) (hsub hk) hij hjk (turn_zero_of_collinear hcol hi hj hk)
  have A : a ∈ ({a, b, c} : Set ℝ²) := by simp
  have B : b ∈ ({a, b, c} : Set ℝ²) := by simp
  have C : c ∈ ({a, b, c} : Set ℝ²) := by simp
  rcases lt_or_gt_of_ne hab with ab | ba
  · rcases lt_or_gt_of_ne hbc with bc | cb
    · exact bad A B C ab bc
    · rcases lt_or_gt_of_ne hac with ac | ca
      · exact bad A C B ac cb
      · exact bad C A B ca ab
  · rcases lt_or_gt_of_ne hac with ac | ca
    · exact bad B A C ba ac
    · rcases lt_or_gt_of_ne hbc with bc | cb
      · exact bad B C A bc ca
      · exact bad C B A cb ba

/-- An ordered high join: right points lie above left secants, left points below right secants. -/
structure High (l r : Finset ℝ²) : Prop where
  order : ∀ ⦃a⦄, a ∈ l → ∀ ⦃b⦄, b ∈ r → a 0 < b 0
  up : ∀ ⦃a⦄, a ∈ l → ∀ ⦃b⦄, b ∈ l → ∀ ⦃c⦄, c ∈ r → a 0 < b 0 → 0 < turn a b c
  down : ∀ ⦃a⦄, a ∈ l → ∀ ⦃b⦄, b ∈ r → ∀ ⦃c⦄, c ∈ r → b 0 < c 0 → turn a b c < 0

lemma High.mono {l r l' r' : Finset ℝ²} (h : High l r) (hl : l' ⊆ l) (hr : r' ⊆ r) :
    High l' r' :=
  ⟨fun _ ha _ hb => h.order (hl ha) (hr hb),
   fun _ ha _ hb _ hc => h.up (hl ha) (hl hb) (hr hc),
   fun _ ha _ hb _ hc => h.down (hl ha) (hr hb) (hr hc)⟩

/-- The left part of a crossing convex-independent set must be a cup: in a cap triple
`a,b,c` the middle point `b` is enclosed by `a,c` and any right point. -/
lemma High.left_cup {l r : Finset ℝ²} (h : High l r) (hl : Regular l) (hr : r.Nonempty)
    (hf : TriangleFree (l ∪ r)) : Cup l := by
  obtain ⟨q, hq⟩ := hr
  intro a ha b hb c hc hab hbc
  rcases lt_or_gt_of_ne (hl.nonflat ha hb hc hab hbc) with wrong | good
  · exfalso
    apply hf (Finset.mem_union_left r ha) (Finset.mem_union_left r hc)
      (Finset.mem_union_right l hq) (Finset.mem_union_left r hb)
    · rw [turn_swap]; exact neg_pos.mpr wrong
    · rw [turn_rotate b c q]; exact h.up hb hc hq hbc
    · rw [← turn_rotate q a b]; exact h.up ha hb hq hab
  · exact good

/-- Dually the right part of a crossing convex-independent set is a cap. -/
lemma High.right_cap {l r : Finset ℝ²} (h : High l r) (hl : l.Nonempty) (hr : Regular r)
    (hf : TriangleFree (l ∪ r)) : Cap r := by
  obtain ⟨q, hq⟩ := hl
  intro a ha b hb c hc hab hbc
  rcases lt_or_gt_of_ne (hr.nonflat ha hb hc hab hbc) with good | wrong
  · exact good
  · exfalso
    apply hf (Finset.mem_union_left r hq) (Finset.mem_union_right l hc)
      (Finset.mem_union_right l ha) (Finset.mem_union_right l hb)
    · rw [turn_swap]; exact neg_pos.mpr (h.down hq hb hc hbc)
    · rw [← turn_rotate c a b]; exact wrong
    · rw [turn_swap_first]; exact neg_pos.mpr (h.down hq ha hb hab)

end
end Erdos107.Lower
