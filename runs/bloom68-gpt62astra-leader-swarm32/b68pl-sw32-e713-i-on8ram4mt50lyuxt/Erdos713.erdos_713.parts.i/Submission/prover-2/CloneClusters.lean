import FormalConjecturesUtil

/-! Finite clone-clustering and quotient estimates for zero-one adjacency matrices. -/

namespace Erdos713.Clustering

open Finset SimpleGraph
open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The distance between two neighborhood labels, allowing vertices with identical labels. -/
def labelDist (N : V → Finset V) (x y : V) : ℕ := #(N x ∆ N y)

@[simp] theorem labelDist_self (N : V → Finset V) (x : V) : labelDist N x x = 0 := by
  simp [labelDist]

theorem labelDist_comm (N : V → Finset V) (x y : V) : labelDist N x y = labelDist N y x := by
  simp only [labelDist, symmDiff_comm (N x) (N y)]

theorem labelDist_triangle (N : V → Finset V) (x y z : V) :
    labelDist N x z ≤ labelDist N x y + labelDist N y z :=
  (card_le_card (symmDiff_triangle (N x) (N y) (N z))).trans (card_union_le _ _)

/-- The ball of labels within distance `r` of `x` among the usable vertices `T`. -/
def ball (N : V → Finset V) (T : Finset V) (r : ℕ) (x : V) : Finset V :=
  T.filter (fun y => labelDist N x y ≤ r)

@[simp] theorem mem_ball {N : V → Finset V} {T : Finset V} {r : ℕ} {x y : V} :
    y ∈ ball N T r x ↔ y ∈ T ∧ labelDist N x y ≤ r := mem_filter

/-- Pack disjoint balls inside the usable set, with every root within doubled radius of a center. -/
theorem exists_ball_packing (N : V → Finset V) (T roots : Finset V) (r : ℕ) :
    ∃ C : Finset V, C ⊆ roots ∧ (C : Set V).PairwiseDisjoint (ball N T r) ∧
      roots ⊆ C.biUnion (ball N univ (2*r)) := by
  classical
  let cand := roots.powerset.filter fun C : Finset V => (C : Set V).PairwiseDisjoint (ball N T r)
  have hc : ∀ C : Finset V, C ∈ cand ↔ C ⊆ roots ∧ (C : Set V).PairwiseDisjoint (ball N T r) := by
    intro C; simp [cand]
  have h0 : (∅ : Finset V) ∈ cand := by simp [hc]
  obtain ⟨C,hC,hmax⟩ := cand.exists_max_image Finset.card ⟨∅,h0⟩
  obtain ⟨hsub,hdis⟩ := (hc _).mp hC
  refine ⟨C,hsub,hdis,?_⟩
  intro x hx
  by_contra hn
  have far : ∀ y ∈ C, 2*r < labelDist N y x := by
    intro y hy
    contrapose! hn
    exact mem_biUnion.mpr ⟨y,hy,(mem_ball.mpr ⟨mem_univ _,hn⟩)⟩
  have hxc : x ∉ C := by intro h; simpa using far x h
  have hins : insert x C ∈ cand := by
    refine (hc _).mpr ⟨insert_subset hx hsub, ?_⟩
    rw [coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨hdis, fun y hy _ => Finset.disjoint_left.mpr fun z hz hz' => ?_⟩
    have hxz := (mem_ball.mp hz).2
    have hyz := (mem_ball.mp hz').2
    rw [labelDist_comm] at hxz
    have tri := labelDist_triangle N y z x
    have := far y hy
    omega
  have := hmax _ hins
  simp [hxc] at this

/-- Explicit cover estimates for the resulting nearly equal balls; valid with arbitrary
restrictions on possible roots and usable vertices. -/
theorem pack_counts {N : V → Finset V} {T roots C : Finset V} {r L U : ℕ}
    (hc : C ⊆ roots) (hd : (C : Set V).PairwiseDisjoint (ball N T r))
    (hcover : roots ⊆ C.biUnion (ball N univ (2*r)))
    (hsmall : ∀ x ∈ roots, L ≤ #(ball N T r x))
    (hbig : ∀ x ∈ roots, #(ball N univ (2*r) x) ≤ U) :
    roots.card ≤ C.card * U ∧ C.card * L ≤ #(C.biUnion (ball N T r)) ∧
      #(C.biUnion (ball N T r)) ≤ Fintype.card V ∧
      #(roots \ C.biUnion (ball N T r)) ≤ C.card * (U - L) := by
  have hsub (x : V) : ball N T r x ⊆ ball N univ (2*r) x := by
    intro y hy; exact mem_ball.mpr ⟨mem_univ _, (mem_ball.mp hy).2.trans (by omega)⟩
  have hr : roots.card ≤ C.card * U := by
    calc
      roots.card ≤ #(C.biUnion (ball N univ (2*r))) := card_le_card hcover
      _ ≤ ∑ x ∈ C, #(ball N univ (2*r) x) := card_biUnion_le
      _ ≤ ∑ _ ∈ C, U := sum_le_sum fun i hi => hbig i (hc hi)
      _ = _ := by simp
  have hl : C.card * L ≤ #(C.biUnion (ball N T r)) := by
    rw [card_biUnion hd]; simpa using (sum_le_sum (s := C) (f := fun _ => L)
      (g := fun i => #(ball N T r i)) (fun i hi => hsmall i (hc hi)))
  refine ⟨hr,hl,card_le_univ _,?_⟩
  calc
    _ ≤ #(C.biUnion fun x => ball N univ (2*r) x \ ball N T r x) := by
      apply card_le_card
      intro y hy
      obtain ⟨hy₁,hy₂⟩ := mem_sdiff.mp hy
      obtain ⟨x,hx,hyx⟩ := mem_biUnion.mp (hcover hy₁)
      exact mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr ⟨hyx,fun h =>hy₂ (mem_biUnion.mpr ⟨x,hx,h⟩)⟩⟩
    _ ≤ ∑ x ∈ C, #(ball N univ (2*r) x \ ball N T r x) := card_biUnion_le
    _ ≤ ∑ _ ∈ C, (U-L) := by
      apply sum_le_sum; intro x hx
      rw [card_sdiff_of_subset (hsub x)]
      exact tsub_le_tsub (hbig x (hc hx)) (hsmall x (hc hx))
    _ = _ := by simp


section Matrix

/-- Directed edges between prescribed vertex sets. -/
def aEntry (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℕ := if G.Adj x y then 1 else 0

def cross (G : SimpleGraph V) [DecidableRel G.Adj] (s t : Finset V) : ℕ :=
  ∑ x ∈ s, ∑ y ∈ t, aEntry G x y

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem aEntry_comm (x y : V) : aEntry G x y = aEntry G y x := by
  simp only [aEntry, G.adj_comm x y]

theorem cross_comm (s t : Finset V) : cross G s t = cross G t s := by
  unfold cross; rw [sum_comm]; simp_rw [aEntry_comm G _ _]

theorem cross_le (s t : Finset V) : cross G s t ≤ #s * #t := by
  have h : ∀ x y, aEntry G x y ≤ 1 := fun x y => by simp [aEntry]; split <;> omega
  calc
    _ ≤ ∑ x ∈ s, ∑ y ∈ t, 1 := sum_le_sum fun x _ => sum_le_sum fun y _ => h x y
    _ = _ := by simp

theorem cross_compl_count (s t : Finset V) :
    #s * #t - cross G s t = ∑ x ∈ s, ∑ y ∈ t, if G.Adj x y then 0 else 1 := by
  have h : ∀ x y, (if G.Adj x y then 0 else 1) + aEntry G x y = 1 := by
    intro x y; by_cases h : G.Adj x y <;> simp [h,aEntry]
  have h' : (∑ x ∈ s, ∑ y ∈ t, if G.Adj x y then 0 else 1) + cross G s t = #s * #t := by
    simp only [cross, ← sum_add_distrib, h]; simp
  omega

private def mismatch (x x' y : V) : ℕ := if G.Adj x y ↔ G.Adj x' y then 0 else 1

private theorem disagreement (x y x' y' : V) :
    aEntry G x' y' * (if G.Adj x y then 0 else 1) ≤
    mismatch G x x' y + mismatch G y y' x' := by
  unfold mismatch aEntry
  have h := G.adj_comm y x'; have h' := G.adj_comm y' x'
  split_ifs <;> norm_num <;> tauto

/-- Counts disagreements between rows in `A` at columns in `B`. -/
def rowErrors (A B : Finset V) : ℕ := ∑ x ∈ A, ∑ x' ∈ A, ∑ y ∈ B, mismatch G x x' y

private theorem quad_row (s t : Finset V) :
    (∑ x ∈ s, ∑ y ∈ t, ∑ x' ∈ s, ∑ _ ∈ t, mismatch G x x' y) = #t * rowErrors G s t := by
  simp only [sum_const, nsmul_eq_mul, rowErrors, mul_sum, Nat.cast_id]
  apply sum_congr rfl; intro x hx
  rw [sum_comm]

private theorem quad_col (s t : Finset V) :
    (∑ _ ∈ s, ∑ y ∈ t, ∑ x' ∈ s, ∑ y' ∈ t, mismatch G y y' x') = #s * rowErrors G t s := by
  simp only [sum_const, nsmul_eq_mul, rowErrors]
  congr 1
  apply sum_congr rfl; intro y hy
  rw [sum_comm]

/-- Block-density variance is controlled by the row and column distance budgets. -/
theorem cross_variance_le (s t : Finset V) :
    cross G s t * (#s * #t - cross G s t) ≤ #t * rowErrors G s t + #s * rowErrors G t s := by
  rw [cross_compl_count, ← quad_row, ← quad_col, ← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  unfold cross
  simp only [sum_mul, mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun x' _ => sum_le_sum fun y' _ => disagreement G x y x' y'

private theorem mismatch_sum (x x' : V) :
    ∑ y, mismatch G x x' y = labelDist (fun v => G.neighborFinset v) x x' := by
  simp only [mismatch, labelDist]
  have h (y : V) : (if G.Adj x y ↔ G.Adj x' y then 0 else 1 : ℕ) =
      if y ∈ G.neighborFinset x ∆ G.neighborFinset x' then 1 else 0 := by
    simp only [mem_symmDiff, mem_neighborFinset]; split_ifs <;> tauto
  simp only [h, sum_boole, Nat.cast_id]; congr 1; ext; simp

variable {I : Type*}

/-- No column is counted twice when combining the disagreement budgets across blocks. -/
theorem rowErrors_sum_le (C : Finset I) (B : I → Finset V)
    (hdis : (C : Set I).PairwiseDisjoint B) (A : Finset V) :
    ∑ j ∈ C, rowErrors G A (B j) ≤ ∑ x ∈ A, ∑ x' ∈ A, labelDist (fun v => G.neighborFinset v) x x' := by
  unfold rowErrors
  rw [sum_comm]; apply sum_le_sum; intro x hx
  rw [sum_comm]; apply sum_le_sum; intro x' hx'
  rw [← sum_biUnion hdis, ← mismatch_sum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => Nat.zero_le _

/-- Sum of block variance bounds in terms of the maximum block size and row radius. -/
theorem variance_budget (C : Finset I) (B : I → Finset V) (U H : ℕ)
    (hdis : (C : Set I).PairwiseDisjoint B) (hsz : ∀ i ∈ C, #(B i) ≤ U)
    (hrad : ∀ i ∈ C, ∀ x ∈ B i, ∀ y ∈ B i, labelDist (fun v => G.neighborFinset v) x y ≤ H) :
    ∑ i ∈ C, ∑ j ∈ C, cross G (B i) (B j) * (#(B i) * #(B j) - cross G (B i) (B j)) ≤
      2 * U^2 * H * Fintype.card V := by
  have row (i : I) (hi : i ∈ C) : ∑ j ∈ C, rowErrors G (B i) (B j) ≤ #(B i) * (U*H) := by
    refine (rowErrors_sum_le G C B hdis _).trans ?_
    calc
      _ ≤ ∑ _ ∈ B i, ∑ _ ∈ B i, H := sum_le_sum fun x hx => sum_le_sum fun y hy => hrad i hi x hx y hy
      _ = #(B i) * (#(B i) * H) := by simp
      _ ≤ _ := by gcongr; exact hsz i hi
  have rows : ∑ i ∈ C, ∑ j ∈ C, #(B j) * rowErrors G (B i) (B j) ≤ U * (Fintype.card V * (U*H)) := by
    calc
      _ ≤ ∑ i ∈ C, ∑ j ∈ C, U * rowErrors G (B i) (B j) := by
        exact sum_le_sum fun i _ => sum_le_sum fun j hj => Nat.mul_le_mul_right _ (hsz _ hj)
      _ = U * ∑ i ∈ C, ∑ j ∈ C, rowErrors G (B i) (B j) := by simp_rw [mul_sum]
      _ ≤ U * ∑ i ∈ C, #(B i) * (U*H) := by gcongr with i hi; exact row i hi
      _ = U * (#(C.biUnion B) * (U*H)) := by rw [card_biUnion hdis, sum_mul]
      _ ≤ _ := by gcongr; exact card_le_univ _
  have hcols : (∑ i ∈ C, ∑ j ∈ C, #(B i) * rowErrors G (B j) (B i)) ≤ U * (Fintype.card V * (U*H)) := by rw [sum_comm]; exact rows
  calc
    _ ≤ ∑ i ∈ C, ∑ j ∈ C, (#(B j) * rowErrors G (B i) (B j) + #(B i) * rowErrors G (B j) (B i)) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => cross_variance_le G _ _
    _ ≤ U * (Fintype.card V * (U*H)) + U * (Fintype.card V * (U*H)) := by
      simp only [sum_add_distrib]; exact add_le_add rows hcols
    _ = _ := by ring


/-- Cross-defect is the number of ordered pairs in the rectangle that are not edges. -/
def defect (A B : Finset V) : ℕ := #A * #B - cross G A B

theorem defect_comm (A B : Finset V) : defect G A B = defect G B A := by
  simp only [defect, mul_comm A.card, cross_comm G A B]

/-- The quotient keeps distinct cluster pairs with strictly fewer than `K` missing edge
entries. An absolute threshold is useful with nearly uniform cluster sizes. -/
def blocksGraph (B : I → Finset V) (K : ℕ) : SimpleGraph I where
  Adj i j := i ≠ j ∧ defect G (B i) (B j) < K
  symm := ⟨fun i j h => ⟨Ne.symm h.1, by rw [defect_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (B : I → Finset V) (K : ℕ) [DecidableEq I] : DecidableRel (blocksGraph G B K).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ defect G (B i) (B j) < K))

variable [Fintype I] [DecidableEq I]

private theorem cross_biUnion (B : I → Finset V) (hd : (Set.univ : Set I).PairwiseDisjoint B) :
    cross G (univ.biUnion B) (univ.biUnion B) = ∑ i, ∑ j, cross G (B i) (B j) := by
  have hd' : ((univ : Finset I) : Set I).PairwiseDisjoint B := by simpa using hd
  simp only [cross, sum_biUnion hd']; apply sum_congr rfl; intro i hi; rw [sum_comm]

private theorem cross_univ_right (X : Finset V) : cross G X univ = ∑ x ∈ X, G.degree x := by
  unfold cross
  apply sum_congr rfl; intro x hx
  simp only [aEntry, sum_boole, Nat.cast_id, ← card_neighborFinset_eq_degree]
  congr 1; ext; simp

/-- Upper bound for edge mass inside the covered set in terms of the quotient edge count.
There are three costs: non-uniform blocks (the `variance_budget`), diagonal blocks, and the
nearly complete blocks. -/
theorem retained_edge_comparison (B : I → Finset V) (U H K : ℕ)
    (hd : (Set.univ : Set I).PairwiseDisjoint B) (hs : ∀ i, #(B i) ≤ U)
    (hh : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, labelDist (fun v => G.neighborFinset v) x y ≤ H) :
    K * cross G (univ.biUnion B) (univ.biUnion B) ≤
      2 * U^2 * H * Fintype.card V + K * (U * Fintype.card V + U^2 * (2 * #(blocksGraph G B K).edgeFinset)) := by
  let Q := blocksGraph G B K
  have hd' : ((univ : Finset I) : Set I).PairwiseDisjoint B := by simpa using hd
  have bud := variance_budget G univ B U H hd' (fun i _ => hs i) (fun i _ => hh i)
  have dp (i j : I) : K * cross G (B i) (B j) ≤
      cross G (B i) (B j) * defect G (B i) (B j) +
      ((if i = j then U * #(B i) else 0) + U^2 * aEntry Q i j) * K := by
    by_cases h : i = j
    · subst j; simp only [if_true]
      have e := (cross_le G (B i) (B i)).trans (Nat.mul_le_mul_right _ (hs i))
      calc
        _ ≤ (U * #(B i)) * K := by rw [mul_comm K]; gcongr
        _ ≤ _ := by exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)
    · simp only [if_neg h]; by_cases hQ : Q.Adj i j
      · have e := (cross_le G (B i) (B j)).trans (Nat.mul_le_mul (hs i) (hs j))
        simp [aEntry, hQ]; rw [mul_comm K]; nlinarith
      · have f : K ≤ defect G (B i) (B j) := by
          by_contra! hl; exact hQ ⟨h,hl⟩
        simp [aEntry,hQ]; rw [mul_comm K]; gcongr
  have ds : (∑ i, ∑ j, if i = j then U * #(B i) else 0) ≤ U * Fintype.card V := by
    simp only [sum_ite_eq, mem_univ, if_true, ← mul_sum]
    rw [← card_biUnion hd']; gcongr; exact card_le_univ _
  have qa : cross Q univ univ = 2 * #Q.edgeFinset := by rw [cross_univ_right, sum_degrees_eq_twice_card_edges]
  have qe : (∑ i, ∑ j, aEntry Q i j) = 2 * #Q.edgeFinset := qa
  calc
    _ = ∑ i, ∑ j, K * cross G (B i) (B j) := by rw [cross_biUnion G B hd]; simp_rw [mul_sum]
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ => dp i j
    _ = (∑ i, ∑ j, cross G (B i) (B j) * defect G (B i) (B j)) +
          ((∑ i, ∑ j, if i = j then U * #(B i) else 0) + U^2 * (2 * #Q.edgeFinset)) * K := by
      simp only [sum_add_distrib, ← sum_mul, ← mul_sum, qe]
    _ ≤ _ := by
      change _ ≤ _ + K * (_ + U^2 * (2 * #Q.edgeFinset))
      rw [mul_comm K]; exact add_le_add bud (Nat.mul_le_mul_right _ (add_le_add ds le_rfl))

/-- Edge mass outside the covered part is at most twice the sum of uncovered degrees. -/
theorem whole_edges_le (X : Finset V) :
    2 * #G.edgeFinset ≤ cross G X X + 2 * ∑ x ∈ Xᶜ, G.degree x := by
  have hfull : cross G univ univ = 2 * #G.edgeFinset := by rw [cross_univ_right, sum_degrees_eq_twice_card_edges]
  have splitL (Y : Finset V) : cross G X Y + cross G Xᶜ Y = cross G univ Y := sum_add_sum_compl _ _
  have splitR (Y : Finset V) : cross G Y X + cross G Y Xᶜ = cross G Y univ := by
    simpa only [cross_comm G Y] using splitL Y
  have hX : cross G X Xᶜ ≤ cross G Xᶜ univ := by
    rw [cross_comm G X]; unfold cross; apply sum_le_sum; intro x hx
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => Nat.zero_le _)
  have := splitL univ; have := splitR X; have := cross_univ_right G Xᶜ; omega

/-- Degree upper bound of the quotient; non-neighbors/diagonal cost nothing. -/
theorem quotient_degree (B : I → Finset V) (K L U D : ℕ)
    (hd : (Set.univ : Set I).PairwiseDisjoint B) (hs : ∀ i, L ≤ #(B i) ∧ #(B i) ≤ U)
    (hdG : ∀ i, ∀ x ∈ B i, G.degree x ≤ D) (i : I) :
    (L^2 - K) * (blocksGraph G B K).degree i ≤ U * D := by
  let Q := blocksGraph G B K
  let N := Q.neighborFinset i
  have hd' : (N : Set I).PairwiseDisjoint B := hd.subset (Set.subset_univ _)
  have hl (j : I) (hj : j ∈ N) : L^2 - K ≤ cross G (B i) (B j) := by
    have ha := (Q.mem_neighborFinset _ _).mp hj
    have hf : defect G (B i) (B j) < K := ha.2
    have hL : L^2 ≤ #(B i) * #(B j) := by simpa [sq] using Nat.mul_le_mul (hs i).1 (hs j).1
    unfold defect at hf; omega
  calc
    (L^2-K) * Q.degree i = ∑ _ ∈ N, (L^2-K) := by simp [N, mul_comm]
    _ ≤ ∑ j ∈ N, cross G (B i) (B j) := sum_le_sum hl
    _ = cross G (B i) (N.biUnion B) := by
      unfold cross; rw [sum_comm]; apply sum_congr rfl; intro x hx; rw [sum_biUnion hd']
    _ ≤ cross G (B i) univ := by
      unfold cross; apply sum_le_sum; intro x hx
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => Nat.zero_le _)
    _ = _ := cross_univ_right G _
    _ ≤ ∑ _ ∈ B i, D := sum_le_sum (hdG i)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right D (hs i).2

end Matrix


/-- A row's neighborhood outside another row is bounded by the label distance. -/
theorem degree_sub_dist_le_codeg (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    G.degree x - labelDist (fun v => G.neighborFinset v) x y ≤ #(G.neighborFinset x ∩ G.neighborFinset y) := by
  have hs : G.neighborFinset x \ G.neighborFinset y ⊆ G.neighborFinset x ∆ G.neighborFinset y := symmDiff_subset_sdiff
  have hd := card_le_card hs
  have he := card_sdiff_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
  rw [← card_neighborFinset_eq_degree]; change #(G.neighborFinset x) - #(G.neighborFinset x ∆ G.neighborFinset y) ≤ _; omega

/-- Main finite interface for clustering. The input scale estimates are `T` for typical
vertices, `root` for the numerous vertices with many twins, and the lower/upper ball
cardinalities `L,U`. The output quotient uses the threshold `K` in absolute missing pairs.
The final two bounds respectively control mean and maximum quotient degree. -/
theorem packed_quotient (G : SimpleGraph V) [DecidableRel G.Adj]
    (root T : Finset V) (r L U K D : ℕ) (hrt : root ⊆ T)
    (hsmall : ∀ x ∈ root, L ≤ #(ball (fun v => G.neighborFinset v) T r x))
    (hbig : ∀ x ∈ root, #(ball (fun v => G.neighborFinset v) univ (2*r) x) ≤ U)
    (hdeg : ∀ x ∈ T, G.degree x ≤ D) :
    ∃ (C : Finset V) (B : C → Finset V),
      C ⊆ root ∧ root.card ≤ C.card * U ∧ C.card * L ≤ Fintype.card V ∧
      (Set.univ : Set C).PairwiseDisjoint B ∧
      (∀ i, B i ⊆ T ∧ L ≤ #(B i) ∧ #(B i) ≤ U ∧
        ∀ x ∈ B i, ∀ y ∈ B i, labelDist (fun v => G.neighborFinset v) x y ≤ 2*r) ∧
      K * (2 * #G.edgeFinset) ≤
        K * (2 * (∑ x ∈ rootᶜ, G.degree x) + 2 * (C.card * (U-L)) * D) +
        2 * U^2 * (2*r) * Fintype.card V + K * (U * Fintype.card V + U^2 * (2 * #(blocksGraph G B K).edgeFinset)) ∧
      (∀ i, (L^2-K) * (blocksGraph G B K).degree i ≤ U * D) := by
  let A := ball (fun v => G.neighborFinset v) T r
  obtain ⟨C,hC,hd,hcov⟩ := exists_ball_packing (fun v => G.neighborFinset v) T root r
  obtain ⟨hr1,hr2,hr3,hr4⟩ := pack_counts hC hd hcov hsmall hbig
  let B : C → Finset V := fun i => A i
  let X := univ.biUnion B
  have he : X = C.biUnion A := by ext x; simp [X,B]
  have hd' : (Set.univ : Set C).PairwiseDisjoint B := by
    intro i _ j _ hij; exact hd i.property j.property (fun e => hij (Subtype.ext e))
  have hs (i : C) : B i ⊆ T ∧ L ≤ #(B i) ∧ #(B i) ≤ U := by
    refine ⟨filter_subset _ _,hsmall _ (hC i.property), (card_le_card ?_).trans (hbig _ (hC i.property))⟩
    intro y hy; exact mem_ball.mpr ⟨mem_univ _, (mem_ball.mp hy).2.trans (by omega)⟩
  have hh : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, labelDist (fun v => G.neighborFinset v) x y ≤ 2*r := by
    intro i x hx y hy
    have hx' := (mem_ball.mp hx).2; have hy' := (mem_ball.mp hy).2
    rw [labelDist_comm] at hx'
    exact (labelDist_triangle _ x i y).trans (by omega)
  have hnear := retained_edge_comparison G B U (2*r) K hd' (fun i => (hs i).2.2) hh
  have hbad : ∑ x ∈ Xᶜ, G.degree x ≤ (∑ x ∈ rootᶜ, G.degree x) + (C.card*(U-L))*D := by
    have hsub : Xᶜ ⊆ rootᶜ ∪ (root \ X) := by intro x hx; simp_all only [mem_compl,mem_union,mem_sdiff]; tauto
    have hdis : Disjoint rootᶜ (root \ X) := Finset.disjoint_left.mpr (fun x hx hx' => (mem_compl.mp hx) (mem_sdiff.mp hx').1)
    calc
      _ ≤ ∑ x ∈ rootᶜ ∪ (root \ X), G.degree x := sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => Nat.zero_le _
      _ = _ := sum_union hdis
      _ ≤ _ := by
        apply add_le_add le_rfl
        calc
          _ ≤ ∑ _ ∈ root \ X, D := sum_le_sum fun x hx => hdeg _ (hrt (mem_sdiff.mp hx).1)
          _ ≤ _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, he]; gcongr
  refine ⟨C,B,hC,hr1,hr2.trans hr3,hd',fun i => ⟨(hs i).1,(hs i).2.1,(hs i).2.2,hh i⟩,?_,
    quotient_degree G B K L U D hd' (fun i => (hs i).2) (fun i x hx => hdeg x ((hs i).1 hx))⟩
  have hoff := whole_edges_le G X
  change K * cross G X X ≤ _ at hnear
  calc
    _ ≤ K * (cross G X X + 2 * (∑ x ∈ Xᶜ, G.degree x)) := Nat.mul_le_mul_left _ hoff
    _ ≤ K * (cross G X X) + K * (2 * ((∑ x ∈ rootᶜ, G.degree x) + (C.card*(U-L))*D)) := by rw [mul_add]; gcongr
    _ ≤ _ + K * (2 * ((∑ x ∈ rootᶜ, G.degree x) + (C.card*(U-L))*D)) := add_le_add hnear le_rfl
    _ = _ := by ring

end Erdos713.Clustering
