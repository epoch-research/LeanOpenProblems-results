import FormalConjecturesUtil

/-! # Square mass of walks through a palette-labeled spine

For a selected oriented edge `(X,a)`, a walk `A-X-a-b-Y-B` is specified by
`A ~ X` and a length-three walk from `a` to `B`. For fixed `w`, sum these
counts over all spines whose palette contains `w`. Squaring and summing over
`A,B` gives an exact sum of products of entries of `J²` and `J⁶`, indexed by
ordered pairs of spines carrying `w`.

Spines may be selected by any finset, e.g. just one orientation across a cut;
for the walk interpretation their endpoints should be adjacent. The estimates
themselves need neither adjacency of the spine ends nor injectivity of the
indexing. The codegree includes the diagonal. All bounds are in `ℕ`, with
empty suprema equal to zero.
-/

namespace Erdos713.Diffuse

open Finset

section Palettes

variable {E W : Type*} [DecidableEq W] (S : Finset E) (pal : E → Finset W)

/-- The selected spines carrying the label `w`. -/
def carrying (w : W) : Finset E := S.filter (fun e ↦ w ∈ pal e)

@[simp] theorem mem_carrying {e : E} {w : W} :
    e ∈ carrying S pal w ↔ e ∈ S ∧ w ∈ pal e := mem_filter

/-- Flagged incidences can be counted by labels or by spines. -/
theorem sum_card_carrying [Fintype W] :
    ∑ w, (carrying S pal w).card = ∑ e ∈ S, (pal e).card := by
  calc
    _ = ∑ e ∈ S, (univ.bipartiteBelow (fun w e ↦ w ∈ pal e) e).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun w e ↦ w ∈ pal e)
    _ = _ := by simp [bipartiteBelow]

/-- The number of ordered spine pairs, counted with their shared label. -/
theorem sum_sq_card_carrying_le [Fintype W] {P L : ℕ}
    (hp : ∀ e ∈ S, (pal e).card ≤ P) (hl : ∀ w, (carrying S pal w).card ≤ L) :
    ∑ w, (carrying S pal w).card ^ 2 ≤ S.card * P * L := by
  calc
    _ ≤ ∑ w, (carrying S pal w).card * L := sum_le_sum fun w _ ↦ by
      rw [sq]; exact Nat.mul_le_mul_left _ (hl w)
    _ = (∑ e ∈ S, (pal e).card) * L := by rw [← sum_mul, sum_card_carrying]
    _ ≤ (∑ _ ∈ S, P) * L := Nat.mul_le_mul_right L (sum_le_sum hp)
    _ = _ := by simp

end Palettes

section Walks

variable {V : Type*} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj]

/-- Sum of the squares of the (unrestricted) codegrees in row `u`. -/
def coRowSq (u : V) : ℕ := ∑ z, (Fintype.card (J.commonNeighbors u z)) ^ 2

/-- Maximum codegree row square mass. -/
def coRowSup : ℕ := univ.sup (coRowSq J)

theorem coRowSq_le (u : V) : coRowSq J u ≤ coRowSup J :=
  le_sup (f := coRowSq J) (mem_univ u)

variable [DecidableEq V]
local notation "M" => J.adjMatrix ℕ

/-- Maximum entry of the `k`th power of the natural adjacency matrix. -/
def walkSup (k : ℕ) : ℕ := univ.sup fun u ↦ univ.sup fun v ↦ (M ^ k) u v

theorem adj_pow_apply_le_walkSup (k : ℕ) (u v : V) : (M ^ k) u v ≤ walkSup J k :=
  (le_sup (f := fun v ↦ (M ^ k) u v) (mem_univ v)).trans
    (le_sup (f := fun u ↦ univ.sup fun v ↦ (M ^ k) u v) (mem_univ u))

/-- A two-step walk, including a return walk, is exactly a common neighbor. -/
theorem adj_sq_apply_eq_codegree (u v : V) :
    (M ^ 2) u v = Fintype.card (J.commonNeighbors u v) := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  exact Fintype.card_congr (J.walkLengthTwoEquivCommonNeighbors u v)

/-- Every two-step entry is at most the maximum degree. -/
theorem adj_sq_apply_le_maxDegree (u v : V) : (M ^ 2) u v ≤ J.maxDegree := by
  rw [adj_sq_apply_eq_codegree]
  exact (J.card_commonNeighbors_le_degree_left u v).trans (J.degree_le_maxDegree u)

/-- The `2k`-step matrix is the Gram matrix of the rows of the `k`-step matrix. -/
theorem adj_pow_double_apply (k : ℕ) (u v : V) :
    (M ^ (k + k)) u v = ∑ z, (M ^ k) u z * (M ^ k) v z := by
  rw [pow_add, Matrix.mul_apply]
  exact sum_congr rfl fun z _ ↦ congrArg ((M ^ k) u z * ·)
    (((J.isSymm_adjMatrix (α := ℕ)).pow k).apply v z)

/-- The maximum four-step count equals the maximum codegree row square mass.
The upper bound is Cauchy–Schwarz and equality occurs on the diagonal. -/
theorem walkSup_four_eq_coRowSup : walkSup J 4 = coRowSup J := by
  have h (u v : V) : (M ^ 4) u v = ∑ z,
      Fintype.card (J.commonNeighbors u z) * Fintype.card (J.commonNeighbors v z) := by
    simpa only [adj_sq_apply_eq_codegree] using adj_pow_double_apply J 2 u v
  apply le_antisymm
  · refine Finset.sup_le fun u _ ↦ Finset.sup_le fun v _ ↦ ?_
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [h]
    calc
      _ ≤ coRowSq J u * coRowSq J v := sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ coRowSup J ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (coRowSq_le J u) (coRowSq_le J v)
  · refine Finset.sup_le fun u _ ↦ ?_
    calc
      coRowSq J u = (M ^ 4) u u := by simp only [h, coRowSq, sq]
      _ ≤ walkSup J 4 := adj_pow_apply_le_walkSup J 4 u u

/-- Prepending a step costs at most the maximum degree. -/
theorem walkSup_succ_le {Δ : ℕ} (hd : J.maxDegree ≤ Δ) (k : ℕ) :
    walkSup J (k + 1) ≤ Δ * walkSup J k := by
  refine Finset.sup_le fun u _ ↦ Finset.sup_le fun v _ ↦ ?_
  rw [pow_succ', SimpleGraph.adjMatrix_mul_apply]
  calc
    _ ≤ ∑ _ ∈ J.neighborFinset u, walkSup J k :=
      sum_le_sum fun z _ ↦ adj_pow_apply_le_walkSup J k z v
    _ = J.degree u * walkSup J k := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((J.degree_le_maxDegree u).trans hd)

/-- Uniform six-step bound with no factor depending on the number of vertices. -/
theorem walkSup_six_le {Δ : ℕ} (hd : J.maxDegree ≤ Δ) :
    walkSup J 6 ≤ Δ ^ 2 * coRowSup J := calc
  _ ≤ Δ * walkSup J 5 := walkSup_succ_le J hd 5
  _ ≤ Δ * (Δ * walkSup J 4) := Nat.mul_le_mul_left Δ (walkSup_succ_le J hd 4)
  _ = _ := by rw [walkSup_four_eq_coRowSup, sq, Nat.mul_assoc]

/-- Adjacency powers in any semiring are the casts of natural walk counts. -/
theorem adj_pow_apply_eq_natCast (K : Type*) [Semiring K] (k : ℕ) (u v : V) :
    (J.adjMatrix K ^ k) u v = ((M ^ k) u v : K) := by
  simp only [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id]

/-- Real two-step cap for a real-valued palette mask. -/
theorem real_adj_sq_apply_le {D : ℝ} (hd : (J.maxDegree : ℝ) ≤ D) (u v : V) :
    (J.adjMatrix ℝ ^ 2) u v ≤ D := by
  rw [adj_pow_apply_eq_natCast J ℝ]
  exact (Nat.cast_le.mpr (adj_sq_apply_le_maxDegree J u v)).trans hd

/-- Real six-step cap; both input bounds may be nonintegral. -/
theorem real_adj_six_apply_le {D R : ℝ} (hd : (J.maxDegree : ℝ) ≤ D)
    (hr : ∀ u, (coRowSq J u : ℝ) ≤ R) (u v : V) :
    (J.adjMatrix ℝ ^ 6) u v ≤ D ^ 2 * R := by
  have hR : (coRowSup J : ℝ) ≤ R := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ ⟨u, mem_univ u⟩ (coRowSq J)
    simpa only [coRowSup, hi] using hr i
  rw [adj_pow_apply_eq_natCast J ℝ]
  calc
    _ ≤ (J.maxDegree : ℝ) ^ 2 * coRowSup J := by
      exact_mod_cast (adj_pow_apply_le_walkSup J 6 u v).trans (walkSup_six_le J le_rfl)
    _ ≤ _ := by gcongr

end Walks

section Labeled

variable {V E W : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]
  (S : Finset E) (ends : E → V × V) [DecidableEq W] (pal : E → Finset W)
local notation "M" => J.adjMatrix ℕ

/-- `C_w(A,B)`: for an index of the oriented edge `(X,a)`, count the extension
`A-X-a-b-Y-B` if its palette contains `w`. Repeated vertices are allowed. -/
def labeledCount (A B : V) (w : W) : ℕ :=
  ∑ e ∈ carrying S pal w, M A (ends e).1 * (M ^ 3) (ends e).2 B

/-- Expand the tail at its first step. This form also lets one majorize a count
in which the allowed choices for `Y` are a subset of the common neighbors. -/
theorem labeledCount_eq_neighborSum (A B : V) (w : W) :
    labeledCount J S ends pal A B w =
      ∑ e ∈ (carrying S pal w).filter (fun e ↦ J.Adj A (ends e).1),
        ∑ b ∈ J.neighborFinset (ends e).2, Fintype.card (J.commonNeighbors b B) := by
  rw [sum_filter]
  simp only [labeledCount, show M ^ 3 = M * M ^ 2 from pow_succ' M 2,
    SimpleGraph.adjMatrix_mul_apply, adj_sq_apply_eq_codegree, SimpleGraph.adjMatrix_apply,
    ite_mul, one_mul, zero_mul]

/-- Explicit counting interpretation: choose a carrying spine whose first end
is adjacent to `A`, and then a length-three walk from its second end to `B`. -/
theorem labeledCount_eq_card (A B : V) (w : W) :
    labeledCount J S ends pal A B w = Fintype.card
      ((e : ((carrying S pal w).filter (fun e ↦ J.Adj A (ends e).1))) ×
        {p : J.Walk (ends e.val).2 B | p.length = 3}) := by
  rw [Fintype.card_sigma,
    sum_coe_sort _ (fun e ↦ Fintype.card {p : J.Walk (ends e).2 B | p.length = 3}), sum_filter]
  simp only [labeledCount, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_pow_apply_eq_card_walk,
    ite_mul, one_mul, zero_mul, Nat.cast_id]

/-- The Gram kernel for two single-spine contributions factors. -/
private theorem spine_inner (x y : V × V) :
    ∑ A, ∑ B, (M A x.1 * (M ^ 3) x.2 B) * (M A y.1 * (M ^ 3) y.2 B) =
      (M ^ 2) x.1 y.1 * (M ^ 6) x.2 y.2 := by
  have h₂ : ∑ A, M A x.1 * M A y.1 = (M ^ 2) x.1 y.1 := by
    rw [sq, Matrix.mul_apply]
    exact sum_congr rfl fun A _ ↦ congrArg (· * M A y.1)
      ((J.isSymm_adjMatrix (α := ℕ)).apply x.1 A)
  have h₆ : ∑ B, (M ^ 3) x.2 B * (M ^ 3) y.2 B = (M ^ 6) x.2 y.2 :=
    (adj_pow_double_apply J 3 x.2 y.2).symm
  calc
    _ = ∑ A, ∑ B, (M A x.1 * M A y.1) * ((M ^ 3) x.2 B * (M ^ 3) y.2 B) :=
      sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_mul_mul_comm ..
    _ = _ := by simp only [← mul_sum, ← sum_mul, h₂, h₆]

/-- Exact ordered-pair expansion of the square mass for one label. -/
theorem labeledCount_sq_sum_eq (w : W) :
    ∑ A, ∑ B, (labeledCount J S ends pal A B w) ^ 2 =
      ∑ e ∈ carrying S pal w, ∑ f ∈ carrying S pal w,
        (M ^ 2) (ends e).1 (ends f).1 * (M ^ 6) (ends e).2 (ends f).2 := by
  let T := carrying S pal w
  let q (A B : V) (e f : E) := (M A (ends e).1 * (M ^ 3) (ends e).2 B) *
    (M A (ends f).1 * (M ^ 3) (ends f).2 B)
  calc
    _ = ∑ A, ∑ B, ∑ e ∈ T, ∑ f ∈ T, q A B e f := by
      simp only [labeledCount, sq, T, q]
      simp_rw [sum_mul, mul_sum]
    _ = ∑ A, ∑ e ∈ T, ∑ f ∈ T, ∑ B, q A B e f := by
      refine sum_congr rfl fun A _ ↦ ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ e ∈ T, ∑ f ∈ T, ∑ A, ∑ B, q A B e f := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := sum_congr rfl fun e _ ↦ sum_congr rfl fun f _ ↦ spine_inner J (ends e) (ends f)

variable [Fintype W]

/-- The flagged ordered-pair mass times `Δ * sup J⁶` bounds the total. -/
theorem labeledCount_sq_sum_le_flagged {Δ : ℕ} (hd : J.maxDegree ≤ Δ) :
    ∑ A, ∑ B, ∑ w, (labeledCount J S ends pal A B w) ^ 2 ≤
      (∑ w, (carrying S pal w).card ^ 2) * Δ * walkSup J 6 := by
  have h₂ (x y : V) : (M ^ 2) x y ≤ Δ := (adj_sq_apply_le_maxDegree J x y).trans hd
  have h (w : W) : ∑ A, ∑ B, (labeledCount J S ends pal A B w) ^ 2 ≤
      (carrying S pal w).card ^ 2 * Δ * walkSup J 6 := by
    rw [labeledCount_sq_sum_eq]
    calc
      _ ≤ ∑ _ ∈ carrying S pal w, ∑ _ ∈ carrying S pal w, Δ * walkSup J 6 :=
        sum_le_sum fun e _ ↦ sum_le_sum fun f _ ↦
          Nat.mul_le_mul (h₂ (ends e).1 (ends f).1) (adj_pow_apply_le_walkSup J 6 _ _)
      _ = _ := by simp [sq, Nat.mul_assoc]
  calc
    _ = ∑ A, ∑ w, ∑ B, (labeledCount J S ends pal A B w) ^ 2 :=
      sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ w, ∑ A, ∑ B, (labeledCount J S ends pal A B w) ^ 2 := sum_comm
    _ ≤ ∑ w, (carrying S pal w).card ^ 2 * Δ * walkSup J 6 := sum_le_sum fun w _ ↦ h w
    _ = _ := by rw [← sum_mul, ← sum_mul]

/-- Labeled path-palette square mass under bounds on palette size and label load. -/
theorem labeledCount_sq_sum_le {P L Δ : ℕ} (hp : ∀ e ∈ S, (pal e).card ≤ P)
    (hl : ∀ w, (carrying S pal w).card ≤ L) (hd : J.maxDegree ≤ Δ) :
    ∑ A, ∑ B, ∑ w, (labeledCount J S ends pal A B w) ^ 2 ≤
      S.card * P * L * Δ * walkSup J 6 :=
  (labeledCount_sq_sum_le_flagged J S ends pal hd).trans <|
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (sum_sq_card_carrying_le S pal hp hl))

/-- Polynomial version with explicit bounds on spine count and each codegree row. -/
theorem labeledCount_sq_sum_le_row {m P L Δ R : ℕ} (hm : S.card ≤ m)
    (hp : ∀ e ∈ S, (pal e).card ≤ P) (hl : ∀ w, (carrying S pal w).card ≤ L)
    (hd : J.maxDegree ≤ Δ) (hr : ∀ u, coRowSq J u ≤ R) :
    ∑ A, ∑ B, ∑ w, (labeledCount J S ends pal A B w) ^ 2 ≤ m * P * L * Δ ^ 3 * R := by
  have hR : coRowSup J ≤ R := Finset.sup_le fun u _ ↦ hr u
  calc
    _ ≤ S.card * P * L * Δ * walkSup J 6 := labeledCount_sq_sum_le J S ends pal hp hl hd
    _ ≤ (m * P * L * Δ) * (Δ ^ 2 * R) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)))
        ((walkSup_six_le J hd).trans (Nat.mul_le_mul_left _ hR))
    _ = _ := by ring

/-- A denominator-free bound for picking the worst label separately at each
endpoint pair. There is still no factor for the cardinality of the label type. -/
theorem labeledMax_sum_sq_le {n m P L Δ R : ℕ} (hn : Fintype.card V ≤ n) (hm : S.card ≤ m)
    (hp : ∀ e ∈ S, (pal e).card ≤ P) (hl : ∀ w, (carrying S pal w).card ≤ L)
    (hd : J.maxDegree ≤ Δ) (hr : ∀ u, coRowSq J u ≤ R) :
    (∑ A, ∑ B, univ.sup (labeledCount J S ends pal A B)) ^ 2 ≤
      n ^ 2 * (m * P * L * Δ ^ 3 * R) := by
  let F (z : V × V) := labeledCount J S ends pal z.1 z.2
  have h (z : V × V) : (univ.sup (F z)) ^ 2 ≤ ∑ w, (F z w) ^ 2 := by
    by_cases hw : (univ : Finset W).Nonempty
    · obtain ⟨w, hw, he⟩ := exists_mem_eq_sup univ hw (F z)
      rw [he]
      exact single_le_sum (fun i _ ↦ Nat.zero_le ((F z i) ^ 2)) hw
    · simp [not_nonempty_iff_eq_empty.mp hw]
  have hmass : ∑ z : V × V, ∑ w, (F z w) ^ 2 ≤ m * P * L * Δ ^ 3 * R := by
    rw [Fintype.sum_prod_type]
    exact labeledCount_sq_sum_le_row J S ends pal hm hp hl hd hr
  calc
    _ = (∑ z : V × V, univ.sup (F z)) ^ 2 := by simp only [Fintype.sum_prod_type, F]
    _ ≤ (univ : Finset (V × V)).card * ∑ z : V × V, (univ.sup (F z)) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ _ := Nat.mul_le_mul (by simpa [sq] using Nat.mul_le_mul hn hn)
      ((sum_le_sum fun z _ ↦ h z).trans hmass)

end Labeled

end Erdos713.Diffuse
