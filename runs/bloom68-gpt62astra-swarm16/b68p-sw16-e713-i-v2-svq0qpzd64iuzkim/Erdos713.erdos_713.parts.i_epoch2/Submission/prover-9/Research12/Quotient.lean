import FormalConjecturesUtil

/-! # Counting edges and wedges in a near-complete-block quotient -/

namespace Erdos713.Cluster
open Finset Fintype SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section

variable {V Q : Type*} [Fintype V] [Fintype Q]

/-- Parts of a partial partition. -/
structure Clusters (V Q : Type*) where
  part : Q → Finset V
  pw : Pairwise (fun i j ↦ Disjoint (part i) (part j))

namespace Clusters
variable (P : Clusters V Q) (G : SimpleGraph V)

open scoped Classical in
/-- Real adjacency indicator for the host graph. -/
def val (x y : V) : ℝ := if G.Adj x y then 1 else 0

private lemma val_nn (x y : V) : 0 ≤ val G x y := by unfold val; split <;> norm_num
private lemma val_le (x y : V) : val G x y ≤ 1 := by unfold val; split <;> norm_num
private lemma val_symm (x y : V) : val G x y = val G y x := by
  classical
  simp [val,adj_comm]

def size (i : Q) : ℝ := (P.part i).card
private lemma size_nn (i : Q) : 0 ≤ P.size i := by unfold size; positivity

/-- Number of ordered adjacencies between parts `i` and `j`. -/
def block (i j : Q) := ∑ x ∈ P.part i, ∑ y ∈ P.part j, val G x y

/-- Number of nonincidences between parts `i` and `j`. -/
def hole (i j : Q) := ∑ x ∈ P.part i, ∑ y ∈ P.part j, (1-val G x y)

/-- Size of the symmetric difference of two neighborhoods, as a real number. -/
def dist (x y : V) := ∑ z, |val G x z - val G y z|

lemma block_nn (i j : Q) : 0 ≤ P.block G i j :=
  sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ val_nn G x y

lemma hole_nn (i j : Q) : 0 ≤ P.hole G i j :=
  sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ sub_nonneg.mpr (val_le G x y)

lemma block_symm (i j : Q) : P.block G i j = P.block G j i := by
  unfold block
  rw [sum_comm]
  simp_rw [val_symm G (x := _) (y := _)]

lemma block_add_hole (i j : Q) : P.block G i j + P.hole G i j = P.size i * P.size j := by
  simp only [block, hole, ← sum_add_distrib]
  simp [size]

private lemma sum_parts_le (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ i, ∑ x ∈ P.part i, f x) ≤ ∑ x, f x := by
  classical
  have hpw : (↑(univ : Finset Q) : Set Q).PairwiseDisjoint P.part := fun _ _ _ _ h ↦ P.pw h
  rw [← sum_biUnion hpw]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ hf i)

lemma sum_sizes_le : ∑ i, P.size i ≤ (Fintype.card V : ℝ) := by
  simpa [size] using P.sum_parts_le (fun _ ↦ (1:ℝ)) (by simp)

/-- Difference of rows restricted to a column block. -/
def rowErr (i j : Q) :=
  ∑ x ∈ P.part i, ∑ x' ∈ P.part i, ∑ y ∈ P.part j, |val G x y - val G x' y|

private lemma rowErr_nn (i j : Q) : 0 ≤ P.rowErr G i j := by
  unfold rowErr
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma val_discrep (a b c d : V) :
    val G a b * (1-val G c d) ≤ |val G a b - val G c b| + |val G b c - val G d c| := by
  rw [val_symm G b c, val_symm G d c]
  classical
  by_cases h : G.Adj a b <;> by_cases h' : G.Adj c b <;> by_cases hh : G.Adj c d <;>
    norm_num [val,h,h',hh]

private lemma block_mul_hole_le (i j : Q) :
    P.block G i j * P.hole G i j ≤ P.size j * P.rowErr G i j + P.size i * P.rowErr G j i := by
  let I := P.part i
  let J := P.part j
  have decomp : P.block G i j * P.hole G i j =
      ∑ a ∈ I, ∑ b ∈ J, ∑ c ∈ I, ∑ d ∈ J, val G a b * (1-val G c d) := by
    simp only [block, hole, I, J, sum_mul]
    simp only [mul_sum]
  rw [decomp]
  refine (sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ sum_le_sum fun c _ ↦ sum_le_sum
    fun d _ ↦ val_discrep G a b c d).trans (le_of_eq ?_)
  simp only [sum_add_distrib]
  congr 1
  · simp only [sum_const, nsmul_eq_mul, ← mul_sum]
    unfold rowErr
    simp only [I, J, size]
    congr 1
    exact sum_congr rfl (fun a _ ↦ sum_comm)
  · change (∑ _a ∈ I, ∑ b ∈ J, ∑ c ∈ I, ∑ d ∈ J, _) = _
    rw [sum_const, nsmul_eq_mul]
    unfold rowErr
    simp only [size, I, J]
    congr 1
    exact sum_congr rfl (fun b _ ↦ sum_comm)

private lemma rowErr_sum_le {i : Q} {D : ℝ}
    (hd : ∀ x ∈ P.part i, ∀ x' ∈ P.part i, dist G x x' ≤ D) :
    (∑ j, P.rowErr G i j) ≤ P.size i ^ 2 * D := by
  unfold rowErr
  rw [sum_comm]
  have h (x : V) : (∑ j, ∑ z ∈ P.part i, ∑ y ∈ P.part j, |val G x y - val G z y|) =
                    ∑ z ∈ P.part i, ∑ j, ∑ y ∈ P.part j, |val G x y - val G z y| := sum_comm
  simp_rw [h]
  calc
    _ ≤ ∑ x ∈ P.part i, ∑ x' ∈ P.part i, D := by
      exact sum_le_sum fun x hx ↦ sum_le_sum fun x' hx' ↦
        (P.sum_parts_le _ (fun _ ↦ abs_nonneg _)).trans (hd x hx x' hx')
    _ = _ := by simp [size]; ring

/-- Finite impurity bound: the sum, over ordered cluster pairs, of the product
of the counts of edges and nonedges is at most `2 * r² * |V| * D`. -/
theorem impurity_le {r D : ℝ} (hr : ∀ i, P.size i ≤ r) (hr0 : 0 ≤ r) (hD : 0 ≤ D)
    (hd : ∀ i, ∀ x ∈ P.part i, ∀ y ∈ P.part i, dist G x y ≤ D) :
    (∑ i, ∑ j, P.block G i j * P.hole G i j) ≤ 2 * r^2 * (Fintype.card V : ℝ) * D := by
  have hrow : (∑ i, ∑ j, P.rowErr G i j) ≤ r * (Fintype.card V : ℝ) * D := by
    calc
      _ ≤ ∑ i, P.size i ^2 * D := sum_le_sum fun i _ ↦ rowErr_sum_le P G (hd i)
      _ ≤ ∑ i, r * P.size i * D := sum_le_sum fun i _ ↦ by
        exact mul_le_mul_of_nonneg_right
          (by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hr i) (P.size_nn i)) hD
      _ ≤ _ := by rw [← sum_mul, ← mul_sum]; gcongr; exact P.sum_sizes_le
  calc
    _ ≤ ∑ i, ∑ j, (r * P.rowErr G i j + r * P.rowErr G j i) := by
      exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ (block_mul_hole_le P G i j).trans
        (add_le_add (mul_le_mul_of_nonneg_right (hr _) (rowErr_nn P G ..))
                    (mul_le_mul_of_nonneg_right (hr _) (rowErr_nn P G ..)))
    _ ≤ _ := by
      simp only [sum_add_distrib, ← mul_sum]
      conv_lhs => rhs; rw [sum_comm]
      nlinarith [mul_le_mul_of_nonneg_left hrow hr0]

/-- Keep the cluster pairs that have density at least `1-η` and discard loops. -/
def coarse (η : ℝ) : SimpleGraph Q where
  Adj i j := i ≠ j ∧ (1-η) * (P.size i * P.size j) ≤ P.block G i j
  symm := ⟨fun i j h ↦ ⟨h.1.symm, by rw [mul_comm (P.size j), block_symm P G j]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Degree, codegree and ordered edge count as real numbers. -/
def deg (x : V) := ∑ y, val G x y

def co (x z : V) := ∑ y, val G x y * val G z y

def mass := ∑ x, deg G x

lemma co_nn (x z : V) : 0 ≤ co G x z := sum_nonneg (fun _ _ ↦ mul_nonneg (val_nn ..) (val_nn ..))

lemma deg_eq_degree [DecidableRel G.Adj] (x : V) : deg G x = G.degree x := by
  classical
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  calc
    _ = ∑ y, if G.Adj x y then (1:ℝ) else 0 := by
      unfold deg
      refine sum_congr rfl fun y _ ↦ ?_
      by_cases h : G.Adj x y <;> simp [val,h]
    _ = _ := sum_boole (R := ℝ) (G.Adj x) univ

lemma co_eq_card [DecidableRel G.Adj] [DecidableEq V] (x z : V) :
    co G x z = (G.neighborFinset x ∩ G.neighborFinset z).card := by
  classical
  have hf (y : V) : val G x y * val G z y = if G.Adj x y ∧ G.Adj z y then (1:ℝ) else 0 := by
    unfold val; split <;> split <;> simp_all
  simp only [co, hf, sum_boole, Nat.cast_inj]
  congr 1
  ext
  simp

lemma mass_eq [DecidableRel G.Adj] : mass G = 2 * (G.edgeFinset.card : ℝ) := by
  unfold mass
  simp only [deg_eq_degree, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
  norm_cast

private lemma block_le_size (i j : Q) : P.block G i j ≤ P.size i * P.size j := by
  linarith [block_add_hole P G i j, hole_nn P G i j]

/-- Upper bound on the number of host darts in the union of all blocks,
in terms of the quotient's darts, cluster parameters, and row errors. -/
theorem mass_transfer {r l η D : ℝ} (hl : 0 < l) (he : 0 < η) (hD : 0 ≤ D)
    (hr : ∀ i, P.size i ≤ r) (hr0 : 0 ≤ r) (hlo : ∀ i, l ≤ P.size i)
    (hd : ∀ i, ∀ x ∈ P.part i, ∀ y ∈ P.part i, dist G x y ≤ D) :
    ∑ i, ∑ j, P.block G i j ≤ r^2 * mass (P.coarse G η) + r * Fintype.card V +
      (2*r^2*Fintype.card V*D)/(η*l^2) := by
  classical
  let H := P.coarse G η
  have hden : 0 < η*l^2 := by positivity
  have hp (i j : Q) : P.block G i j ≤ r^2 * val H i j + (if i=j then r*P.size i else 0) +
      P.block G i j * P.hole G i j / (η*l^2) := by
    have hnon : 0 ≤ P.block G i j * P.hole G i j / (η*l^2) := by
      exact div_nonneg (mul_nonneg (P.block_nn G ..) (P.hole_nn G ..)) hden.le
    by_cases hij : i = j
    · subst j
      have h' : P.block G i i ≤ r * P.size i := (P.block_le_size G i i).trans
        (mul_le_mul_of_nonneg_right (hr i) (P.size_nn i))
      simp only [val, SimpleGraph.irrefl, mul_zero, ↓reduceIte, zero_add]
      linarith
    by_cases hadj : H.Adj i j
    · simp [hij, val, hadj]
      have h' := mul_le_mul (hr i) (hr j) (P.size_nn j) hr0
      nlinarith [P.block_le_size G i j]
    · simp only [hij, if_false, val, hadj, mul_zero, add_zero, zero_add]
      apply (le_div_iff₀ hden).mpr
      apply mul_le_mul_of_nonneg_left _ (P.block_nn G i j)
      have hdens : P.block G i j < (1-η)*(P.size i * P.size j) := by
        exact lt_of_not_ge (fun h ↦ hadj ⟨hij,h⟩)
      have hlt := mul_le_mul (hlo i) (hlo j) hl.le (P.size_nn i)
      nlinarith [P.block_add_hole G i j, mul_le_mul_of_nonneg_left hlt he.le]
  have hh := sum_le_sum (fun i (_ : i ∈ univ) ↦ sum_le_sum (fun j (_ : j ∈ univ) ↦ hp i j))
  simp only [sum_add_distrib, ← mul_sum, Fintype.sum_ite_eq, ← sum_div] at hh
  calc
    _ ≤ _ := hh
    _ ≤ _ := by
      change r^2 * mass H + _ + _ ≤ _
      gcongr
      · exact P.sum_sizes_le
      · exact P.impurity_le G hr hr0 hD hd

/-- Maximum quotient degree in terms of the maximum host degree on the clusters. -/
theorem deg_transfer {l η D : ℝ} (hl : 0 < l) (hη : η < 1) (hlo : ∀ i, l ≤ P.size i)
    (hd : ∀ i, ∀ x ∈ P.part i, deg G x ≤ D) (i : Q) :
    deg (P.coarse G η) i ≤ D/((1-η)*l) := by
  classical
  have hc (j : Q) : val (P.coarse G η) i j * (((1-η)*l)*P.size i) ≤ P.block G i j := by
    unfold val
    split_ifs with h
    · simp only [one_mul]
      calc
        _ = (1-η)*(P.size i*l) := by ring
        _ ≤ (1-η)*(P.size i*P.size j) := by gcongr; exacts [P.size_nn i, hlo j]
        _ ≤ _ := h.2
    · simpa using P.block_nn G i j
  have hb : (∑ j, P.block G i j) ≤ P.size i*D := by
    unfold block
    rw [sum_comm]
    refine (sum_le_sum (fun x hx ↦ (P.sum_parts_le _ (fun _ ↦ val_nn ..)).trans (hd i x hx))).trans ?_
    simp [size]
  have h := (sum_le_sum (fun j (_ : j ∈ univ) ↦ hc j)).trans hb
  rw [← sum_mul] at h
  change (deg (P.coarse G η) i * _) ≤ _ at h
  rw [← mul_assoc] at h
  rw [le_div_iff₀ (mul_pos (sub_pos.mpr hη) hl)]
  refine le_of_mul_le_mul_right ?_ (hl.trans_le (hlo i))
  simpa [mul_comm (P.size i) D] using h

private def triple (i j k : Q) :=
  ∑ x ∈ P.part i, ∑ z ∈ P.part j, ∑ y ∈ P.part k, val G x y * val G z y

private lemma triple_nn (i j k : Q) : 0 ≤ P.triple G i j k :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (val_nn ..) (val_nn ..)

private lemma bound_triple (i j k : Q) :
    P.size i * P.size j * P.size k ≤ P.triple G i j k + P.size j * P.hole G i k + P.size i * P.hole G j k := by
  have hp (x z y : V) : (1:ℝ) ≤ val G x y * val G z y + (1-val G x y) + (1-val G z y) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (val_le G x y)) (sub_nonneg.mpr (val_le G z y))]
  have h := sum_le_sum (s := P.part i) (fun x _ ↦ sum_le_sum (s := P.part j)
    (fun z _ ↦ sum_le_sum (s := P.part k) (fun y _ ↦ hp x z y)))
  simp only [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, ← mul_sum] at h
  simpa [size, triple, hole, mul_assoc] using h

private lemma triple_sum_le (i j : Q) : (∑ k, P.triple G i j k) ≤ ∑ x ∈ P.part i, ∑ z ∈ P.part j, co G x z := by
  unfold triple
  rw [sum_comm]
  refine sum_le_sum fun x _ ↦ ?_
  rw [sum_comm]
  exact sum_le_sum fun _ _ ↦ P.sum_parts_le _ fun _ ↦ mul_nonneg (val_nn ..) (val_nn ..)

private lemma coarse_codeg_lower {η l : ℝ} (hl : ∀ k, l ≤ P.size k) (he : 2*η ≤ 1) (i j : Q) :
    co (P.coarse G η) i j * ( (1-2*η)*l * (P.size i*P.size j)) ≤ ∑ x ∈ P.part i, ∑ z ∈ P.part j, co G x z := by
  classical
  have hp (k : Q) : (val (P.coarse G η) i k * val (P.coarse G η) j k) *
                    ((1-2*η)*l * (P.size i*P.size j)) ≤ P.triple G i j k := by
    unfold val
    split_ifs with hi hj hj <;> try simpa using P.triple_nn G i j k
    simp only [mul_one,one_mul]
    have mk (a : Q) (h : (P.coarse G η).Adj a k) : P.hole G a k ≤ η*(P.size a*P.size k) := by
      have hd := h.2
      nlinarith [P.block_add_hole G a k]
    have h₁ := mul_le_mul_of_nonneg_left (mk i hi) (P.size_nn j)
    have h₂ := mul_le_mul_of_nonneg_left (mk j hj) (P.size_nn i)
    have h₃ : (1-2*η)*l * (P.size i*P.size j) ≤ (1-2*η)*P.size k * (P.size i*P.size j) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hl k) (by linarith)) (mul_nonneg (P.size_nn i) (P.size_nn j))
    nlinarith [P.bound_triple G i j k]
  have h := (sum_le_sum fun k (_ : k ∈ univ) ↦ hp k).trans (P.triple_sum_le G i j)
  simpa only [co, sum_mul] using h

/-- Total mass of codegrees in excess of a real threshold on all ordered pairs,
including the diagonal. -/
def excess (t : ℝ) := ∑ x, ∑ z, max (co G x z - t) 0

/-- Ordered codegree mass on pairs with at least two common neighbors (diagonal
included). Useful since it bounds the number of multiply covered ordered pairs. -/
def multi := ∑ x, ∑ z, if 2 ≤ co G x z then co G x z else 0

/-- Input pair-codegree upper tails around cluster size `t` control the multiple-
join mass in the nearly-linear quotient. Typically `η` is small, `l ≈ t` is a
lower bound for cluster sizes, and the factor on the left is of order `l³`.
-/
theorem codeg_transfer {l η t : ℝ} (hl0 : 0 ≤ l) (ht : 0 ≤ t) (he : 2*η ≤ 1)
    (hl : ∀ i, l ≤ P.size i) (hslack : t/2 ≤ (1-2*η)*l) :
    multi (P.coarse G η) * (((1-2*η)*l-t/2)*l^2) ≤ excess G t := by
  classical
  let H := P.coarse G η
  let W (i j : Q) := ∑ x ∈ P.part i, ∑ y ∈ P.part j, max (co G x y - t) 0
  have hw (i j : Q) : 0 ≤ W i j := by
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ le_max_right _ _
  have hu (i j : Q) : ∑ x ∈ P.part i, ∑ y ∈ P.part j, co G x y ≤ W i j + (P.size i * P.size j) * t := by
    have hb (x y : V) : co G x y ≤ max (co G x y - t) 0 + t := by linarith [le_max_left (co G x y - t) 0]
    have hh := sum_le_sum (s := P.part i) (fun x _ ↦ sum_le_sum (s := P.part j) (fun y _ ↦ hb x y))
    simpa [W, size, sum_add_distrib, mul_assoc] using hh
  have hp (i j : Q) : (if 2 ≤ co H i j then co H i j else 0) * (((1-2*η)*l-t/2)*l^2) ≤ W i j := by
    split_ifs with h
    · have harea : l^2 ≤ P.size i*P.size j := by rw [pow_two]; exact mul_le_mul (hl i) (hl j) hl0 (P.size_nn i)
      have hden := mul_le_mul_of_nonneg_left harea (sub_nonneg.mpr hslack)
      have htail := mul_le_mul_of_nonneg_right h (mul_nonneg (div_nonneg ht (by norm_num : 0 ≤ (2:ℝ)))
        (mul_nonneg (P.size_nn i) (P.size_nn j)))
      have hco := (P.coarse_codeg_lower G hl he i j).trans (hu i j)
      change co H i j * _ ≤ _ at hco
      nlinarith [mul_le_mul_of_nonneg_left hden (co_nn H i j)]
    · simpa using hw i j
  have h := sum_le_sum (s := univ) (fun i _ ↦ sum_le_sum (s := univ) (fun j _ ↦ hp i j))
  simp only [← sum_mul] at h
  refine h.trans ?_
  dsimp [W]
  refine (sum_le_sum fun i (_ : i ∈ univ) ↦ ?_).trans (P.sum_parts_le (fun x ↦ ∑ y, max (co G x y - t) 0)
    (fun x ↦ sum_nonneg fun y _ ↦ le_max_right _ _))
  rw [sum_comm]
  exact sum_le_sum fun x _ ↦ P.sum_parts_le _ fun y ↦ le_max_right _ _

lemma dist_eq [DecidableRel G.Adj] [DecidableEq V] (x z : V) :
    dist G x z = (symmDiff (G.neighborFinset x) (G.neighborFinset z)).card := by
  classical
  let S := symmDiff (G.neighborFinset x) (G.neighborFinset z)
  have hS (y : V) : y ∈ S ↔ G.Adj x y ∧ ¬G.Adj z y ∨ G.Adj z y ∧ ¬G.Adj x y := by
    simp [S, mem_symmDiff]
  calc
    _ = ∑ y, if y ∈ S then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hx : G.Adj x y <;> by_cases hz : G.Adj z y <;> simp [hS,hx,hz,val]
    _ = _ := by simp [S]

lemma dist_symm (x z : V) : dist G x z = dist G z x :=
  sum_congr rfl (fun _ _ ↦ abs_sub_comm ..)

lemma dist_triangle (x y z : V) : dist G x z ≤ dist G x y + dist G y z := by
  unfold dist
  rw [← sum_add_distrib]
  exact sum_le_sum fun w _ ↦ abs_sub_le (val G x w) (val G y w) (val G z w)

lemma deg_le_co_add_dist (x z : V) : deg G x ≤ co G x z + dist G x z := by
  classical
  unfold deg co dist
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ ↦ ?_
  by_cases hx : G.Adj x y <;> by_cases hz : G.Adj z y <;> norm_num [val,hx,hz]

lemma co_eq_fintypeCard [DecidableRel G.Adj] (x z : V) :
    co G x z = Fintype.card (G.commonNeighbors x z) := by
  classical
  rw [co_eq_card, Nat.cast_inj]
  have he : G.neighborFinset x ∩ G.neighborFinset z = (G.commonNeighbors x z).toFinset := by
    ext y
    simp [SimpleGraph.mem_commonNeighbors]
  rw [he, Set.toFinset_card]

def support [DecidableEq V] := univ.biUnion P.part

lemma card_support [DecidableEq V] : ((P.support.card : ℕ) : ℝ) = ∑ i, P.size i := by
  rw [support, card_biUnion, Nat.cast_sum]
  · rfl
  · intro _ _ _ _ h; exact P.pw h

lemma block_sum_eq [DecidableEq V] : (∑ i, ∑ j, P.block G i j) = ∑ x ∈ P.support, ∑ y ∈ P.support, val G x y := by
  have hpw : (↑(univ : Finset Q) : Set Q).PairwiseDisjoint P.part := fun _ _ _ _ h ↦ P.pw h
  simp only [support, block, sum_biUnion hpw]
  exact sum_congr rfl (fun i _ ↦ sum_comm)

/-- The host darts not counted by the block partition are at most twice the
total degree of the vertices outside any subset covered by the clusters. -/
lemma loss_of_cover [DecidableEq V] {T : Finset V} (hT : T ⊆ P.support) :
    mass G ≤ ∑ i, ∑ j, P.block G i j + 2 * ∑ x ∈ Tᶜ, deg G x := by
  classical
  let S := P.support
  have hdnn (x : V) : 0 ≤ deg G x := sum_nonneg (fun _ _ ↦ val_nn ..)
  have hc : (∑ x ∈ Sᶜ, deg G x) ≤ ∑ x ∈ Tᶜ, deg G x := by
    exact sum_le_sum_of_subset_of_nonneg (compl_subset_compl.mpr hT) (fun x _ _ ↦ hdnn x)
  have hp : (∑ x ∈ S, ∑ y ∈ Sᶜ, val G x y) ≤ ∑ y ∈ Sᶜ, deg G y := by
    rw [sum_comm]
    exact sum_le_sum fun y _ ↦ (sum_congr rfl (fun x _ ↦ val_symm G x y)).le.trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ val_nn ..))
  rw [P.block_sum_eq, mass, ← sum_add_sum_compl S]
  have hdeg : (∑ x ∈ S, deg G x) = (∑ x ∈ S, ∑ y ∈ S, val G x y) + ∑ x ∈ S, ∑ y ∈ Sᶜ, val G x y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun x _ ↦ (sum_add_sum_compl S (val G x)).symm)
  change _ ≤ (∑ x ∈ S, ∑ y ∈ S, val G x y) + _
  linarith

end Clusters
end
end Erdos713.Cluster
