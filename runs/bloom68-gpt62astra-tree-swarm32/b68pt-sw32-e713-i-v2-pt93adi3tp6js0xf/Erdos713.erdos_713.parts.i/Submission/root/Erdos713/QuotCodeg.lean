import FormalConjecturesUtil

/-! Transfer of unweighted and weighted codegree counts to a quotient by disjoint finite cells. -/

namespace Lac713
open Finset SimpleGraph

private lemma dist_sum_le {D : Type*} (s : Finset D) (f g : D → ℕ) :
    Nat.dist (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤ ∑ i ∈ s, Nat.dist (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    unfold Nat.dist at *
    omega

private lemma dist_prod_le (a b c d : ℕ) :
    Nat.dist (a * b) (c * d) ≤ Nat.dist a c * b + c * Nat.dist b d := by
  simpa only [Nat.dist_mul_left, Nat.dist_mul_right] using
    Nat.dist.triangle_inequality (a*b) (c*b) (c*d)

section Finite
variable {V : Type*} [Fintype V] [DecidableEq V] (G W : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel W.Adj]

/-- Common-neighbor count, including the diagonal. -/
noncomputable def qcCodeg (x z : V) : ℕ := (G.neighborFinset x ∩ G.neighborFinset z).card

/-- Number of edge discrepancies incident at the given vertex. -/
noncomputable def editNgh (y : V) : ℕ :=
  (G.neighborFinset y \ W.neighborFinset y).card + (W.neighborFinset y \ G.neighborFinset y).card

private def bit (x y : V) : ℕ := if G.Adj x y then 1 else 0
private lemma bit_comm (x y : V) : bit G x y = bit G y x := by
  classical
  by_cases h : G.Adj x y
  · simp [bit,h,h.symm]
  · have h' : ¬ G.Adj y x := fun e => h e.symm
    simp [bit,h,h']

private lemma degree_eq_bits (x : V) : G.degree x = ∑ y, bit G x y := by
  classical
  unfold bit
  rw [← G.card_neighborFinset_eq_degree, Finset.sum_boole]
  congr 1
  ext y
  simp

private lemma qcCodeg_eq_bits (x z : V) : qcCodeg G x z = ∑ y, bit G x y * bit G z y := by
  classical
  let P (y : V) := G.Adj x y ∧ G.Adj z y
  have he (y : V) : bit G x y * bit G z y = (if P y then 1 else 0) := by
    by_cases h : G.Adj x y <;> by_cases h' : G.Adj z y <;> simp [bit,P,h,h']
  simp_rw [he]
  rw [Finset.sum_boole, qcCodeg]
  congr 1
  ext y
  simp [P]

private lemma editNgh_eq_bits (y : V) : editNgh G W y = ∑ x, Nat.dist (bit G y x) (bit W y x) := by
  classical
  let P (x : V) := G.Adj y x ∧ ¬W.Adj y x
  let R (x : V) := W.Adj y x ∧ ¬G.Adj y x
  have he (x : V) : Nat.dist (bit G y x) (bit W y x) =
      (if P x then 1 else 0) + (if R x then 1 else 0) := by
    by_cases h : G.Adj y x <;> by_cases h' : W.Adj y x <;>
      simp [bit,P,R,h,h',Nat.dist]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, editNgh]
  congr 2 <;> ext x <;> simp [P,R]

private lemma single_middle (y : V) :
    (∑ x : V, ∑ z : V, Nat.dist (bit G y x * bit G y z) (bit W y x * bit W y z)) ≤
    (G.degree y + W.degree y) * editNgh G W y := by
  calc
    _ ≤ ∑ x : V, ∑ z : V, (Nat.dist (bit G y x) (bit W y x) * bit G y z +
        bit W y x * Nat.dist (bit G y z) (bit W y z)) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => dist_prod_le ..
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
      rw [degree_eq_bits G, degree_eq_bits W, editNgh_eq_bits]
      ring

/-- Every changed incidence affects at most the sum of the old and new degrees through that vertex. -/
theorem totalCodegEdit :
    (∑ x : V, ∑ z : V, Nat.dist (qcCodeg G x z) (qcCodeg W x z)) ≤
      ∑ y : V, (G.degree y + W.degree y) * editNgh G W y := by
  classical
  have h (x z : V) : Nat.dist (qcCodeg G x z) (qcCodeg W x z) ≤
      ∑ y : V, Nat.dist (bit G y x * bit G y z) (bit W y x * bit W y z) := by
    simp only [qcCodeg_eq_bits]
    calc
      _ ≤ _ := dist_sum_le _ _ _
      _ = _ := sum_congr rfl fun y _ => by
        rw [bit_comm G x y, bit_comm G z y, bit_comm W x y, bit_comm W z y]
  calc
    _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun z _ => h x z
    _ = _ := by
      change (∑ x : V, ∑ z : V, ∑ y : V, _) = ∑ y : V, ∑ x : V, ∑ z : V, _
      rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset V))
        (f := fun y x => ∑ z : V, Nat.dist (bit G y x * bit G y z) (bit W y x * bit W y z))]
      exact sum_congr rfl fun x _ => sum_comm
    _ ≤ _ := sum_le_sum fun y _ => single_middle G W y
end Finite

section Cells
variable {I V : Type*} (Q : SimpleGraph I) (B : I → Finset V)

/-- A simple host is the (possibly partial) blowup on `B` if exactly the quotient edges
induce complete rectangles. Vertices outside the cells are isolated. -/
def IsCellBlowup (W : SimpleGraph V) : Prop :=
  ∀ x z, W.Adj x z ↔ ∃ i j, x ∈ B i ∧ z ∈ B j ∧ Q.Adj i j

private lemma cell_unique (hd : Pairwise fun i k => Disjoint (B i) (B k))
    {i k : I} {x : V} (hi : x ∈ B i) (hk : x ∈ B k) : i = k := by
  by_contra h
  exact Finset.disjoint_left.mp (hd h) hi hk

/-- Blow up each quotient vertex to its (possibly empty) disjoint cell. -/
def cellBlowup (hd : Pairwise fun i k => Disjoint (B i) (B k)) : SimpleGraph V where
  Adj x z := ∃ i j, x ∈ B i ∧ z ∈ B j ∧ Q.Adj i j
  symm := ⟨fun _ _ ⟨i, j, hi, hj, h⟩ => ⟨j, i, hj, hi, h.symm⟩⟩
  loopless := ⟨fun x ⟨i, j, hi, hj, h⟩ => h.ne (cell_unique B hd hi hj)⟩

theorem isCellBlowup_self (hd : Pairwise fun i k => Disjoint (B i) (B k)) :
    IsCellBlowup Q B (cellBlowup Q B hd) := fun _ _ => Iff.rfl

variable [Fintype I] [DecidableEq I] [DecidableRel Q.Adj]
  [Fintype V] [DecidableEq V] (W : SimpleGraph V) [DecidableRel W.Adj]

/-- Exact neighborhood of any vertex of a blowup cell. -/
theorem neighborFinset_of_cells (hd : Pairwise fun i k => Disjoint (B i) (B k))
    (hW : IsCellBlowup Q B W) {i : I} {x : V} (hi : x ∈ B i) :
    W.neighborFinset x = (Q.neighborFinset i).biUnion B := by
  ext y
  simp only [mem_neighborFinset, mem_biUnion]
  constructor
  · intro e
    obtain ⟨k, j, hk, hj, h⟩ := (hW x y).mp e
    obtain rfl := cell_unique B hd hi hk
    exact ⟨j,h,hj⟩
  · rintro ⟨j,h,hj⟩
    exact (hW x y).mpr ⟨i,j,hi,hj,h⟩

/-- Degree on a cell equals the sum of incident cell sizes. -/
theorem degree_of_cells (hd : Pairwise fun i k => Disjoint (B i) (B k))
    (hW : IsCellBlowup Q B W) {i : I} {x : V} (hi : x ∈ B i) :
    W.degree x = ∑ j ∈ Q.neighborFinset i, (B j).card := by
  rw [← W.card_neighborFinset_eq_degree, neighborFinset_of_cells Q B W hd hW hi]
  exact card_biUnion fun _ _ _ _ h => hd h

/-- Common-neighbor count on a pair of cells is the weighted quotient codegree. -/
theorem qcCodeg_of_cells (hd : Pairwise fun i k => Disjoint (B i) (B k))
    (hW : IsCellBlowup Q B W) {i k : I} {x z : V} (hi : x ∈ B i) (hk : z ∈ B k) :
    qcCodeg W x z = ∑ j ∈ Q.neighborFinset i ∩ Q.neighborFinset k, (B j).card := by
  rw [qcCodeg, neighborFinset_of_cells Q B W hd hW hi, neighborFinset_of_cells Q B W hd hW hk]
  have he : ((Q.neighborFinset i).biUnion B ∩ (Q.neighborFinset k).biUnion B) =
      (Q.neighborFinset i ∩ Q.neighborFinset k).biUnion B := by
    ext y
    simp only [mem_inter, mem_biUnion]
    constructor
    · rintro ⟨⟨a,ha,hya⟩,⟨b,hb,hyb⟩⟩
      obtain rfl := cell_unique B hd hya hyb
      exact ⟨a,⟨ha,hb⟩,hya⟩
    · rintro ⟨a,⟨ha,hb⟩,hya⟩
      exact ⟨⟨a,ha,hya⟩,⟨a,hb,hya⟩⟩
  rw [he]
  exact card_biUnion fun _ _ _ _ h => hd h

/-- Double-count the total weight of all common quotient neighborhoods. -/
theorem sum_common_weight (f : I → ℕ) :
    (∑ i : I, ∑ k : I, ∑ j ∈ Q.neighborFinset i ∩ Q.neighborFinset k, f j) =
      ∑ j, f j * Q.degree j ^ 2 := by
  classical
  have h (i k : I) : (∑ j ∈ Q.neighborFinset i ∩ Q.neighborFinset k, f j) =
      ∑ j, bit Q j i * bit Q j k * f j := by
    have hs : Q.neighborFinset i ∩ Q.neighborFinset k =
        univ.filter fun j => Q.Adj i j ∧ Q.Adj k j := by ext; simp
    rw [hs, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rw [bit_comm Q j i, bit_comm Q j k]
    by_cases ha : Q.Adj i j <;> by_cases hb : Q.Adj k j <;> simp [bit,ha,hb]
  simp_rw [h]
  calc
    _ = ∑ j, ∑ i, ∑ k, bit Q j i * bit Q j k * f j := by
      rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset I))
        (f := fun j i => ∑ k, bit Q j i * bit Q j k * f j)]
      exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [degree_eq_bits Q, pow_two]
      simp only [sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Restriction of a nonnegative sum to disjoint cells of size at least `lo`. -/
private lemma index_le_cells (lo : ℕ) (hd : Pairwise fun i k => Disjoint (B i) (B k))
    (hlo : ∀ i, lo ≤ (B i).card) (F : I → ℕ) (f : V → ℕ)
    (hf : ∀ i x, x ∈ B i → F i ≤ f x) : lo * (∑ i, F i) ≤ ∑ x, f x := by
  calc
    _ = ∑ i, lo * F i := mul_sum _ _ _
    _ ≤ ∑ i, (B i).card * F i := sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hlo i)
    _ = ∑ i, ∑ _ ∈ B i, F i := by simp
    _ ≤ ∑ i, ∑ x ∈ B i, f x := sum_le_sum fun i _ => sum_le_sum fun x hx => hf i x hx
    _ = ∑ x ∈ univ.biUnion B, f x := (sum_biUnion fun _ _ _ _ h => hd h).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

/-- Transfer the complete matrix's L1 defect to the quotient. The second term accounts for
cell-size fluctuations, weighted by the number of quotient two-walks through each cell. -/
theorem quotientCodegL1 (t lo : ℕ) (hd : Pairwise fun i k => Disjoint (B i) (B k))
    (hlo : ∀ i, lo ≤ (B i).card) (hW : IsCellBlowup Q B W) :
    t * lo^2 * (∑ i : I, ∑ k : I, Nat.dist (qcCodeg Q i k) 1) ≤
      (∑ x : V, ∑ z : V, Nat.dist (qcCodeg W x z) t) +
        lo^2 * ∑ j, Nat.dist ((B j).card) t * Q.degree j ^ 2 := by
  classical
  let N (i k : I) := Q.neighborFinset i ∩ Q.neighborFinset k
  let D (i k : I) := Nat.dist (∑ j ∈ N i k, (B j).card) t
  let E (i k : I) := ∑ j ∈ N i k, Nat.dist ((B j).card) t
  have h (i k : I) : t * Nat.dist (qcCodeg Q i k) 1 ≤ D i k + E i k := by
    have h1 : Nat.dist (t * qcCodeg Q i k) (∑ j ∈ N i k, (B j).card) ≤ E i k := by
      rw [Nat.dist_comm]
      simpa only [E, N, qcCodeg, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm _ t] using
        dist_sum_le (N i k) (fun j => (B j).card) (fun _ => t)
    have h2 := Nat.dist.triangle_inequality (t * qcCodeg Q i k) (∑ j ∈ N i k, (B j).card) t
    have h3 : Nat.dist (t * qcCodeg Q i k) t = t * Nat.dist (qcCodeg Q i k) 1 := by
      simpa only [Nat.mul_one] using (Nat.dist_mul_left t (qcCodeg Q i k) 1)
    dsimp only [D]
    omega
  have hD : lo^2 * (∑ i : I, ∑ k : I, D i k) ≤
      ∑ x : V, ∑ z : V, Nat.dist (qcCodeg W x z) t := by
    rw [pow_two, Nat.mul_assoc, mul_sum]
    apply index_le_cells B lo hd hlo
    intro i x hx
    apply index_le_cells B lo hd hlo
    intro k z hz
    simp only [D, N, qcCodeg_of_cells Q B W hd hW hx hz]
    exact le_rfl
  calc
    _ = lo^2 * (∑ i : I, ∑ k : I, t * Nat.dist (qcCodeg Q i k) 1) := by
      simp only [← mul_sum]; ring
    _ ≤ lo^2 * (∑ i : I, ∑ k : I, (D i k + E i k)) :=
      Nat.mul_le_mul_left _ <| sum_le_sum fun i _ => sum_le_sum fun k _ => h i k
    _ = lo^2 * (∑ i : I, ∑ k : I, D i k) + lo^2 * ∑ j, Nat.dist ((B j).card) t * Q.degree j ^ 2 := by
      simp only [sum_add_distrib, Nat.mul_add, E, N, sum_common_weight]
    _ ≤ _ := Nat.add_le_add_right hD _

end Cells
end Lac713
