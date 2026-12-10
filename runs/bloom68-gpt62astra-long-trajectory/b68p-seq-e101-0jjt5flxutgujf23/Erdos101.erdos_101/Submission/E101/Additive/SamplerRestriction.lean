import Submission.DenseSums
import Mathlib

/-! # An assigned dense two-law graph, with no full-sumset hypothesis

One-sided BSG suffices. Apply it to high-degree left vertices, then take
popular right vertices. Two successive averages on these *same* vertices
pin a sum name of each kind (not necessarily on the same edge). This puts
both a large right set and its scalar dilate in reflected translates of the
small-difference left set, without losing the original assigned edges.
-/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace E101.Terminal.Sampler

/-- Use the private homogeneous vectors themselves as names. `cells` is not
implicitly completed to all pairs whose outputs happen to be in the lists. -/
structure Table (V : Type*) [AddCommGroup V] [Module ℝ V] (t : ℝ) (k n : ℕ) where
  A : Finset V
  B : Finset V
  C : Finset V
  D : Finset V
  cells : Finset (V × V)
  sizeA : A.card ≤ n
  sizeB : B.card ≤ n
  sizeC : C.card ≤ n
  sizeD : D.card ≤ n
  banks : cells ⊆ A ×ˢ B
  laws : ∀ p ∈ cells, p.1 + p.2 ∈ C ∧ p.1 + t • p.2 ∈ D
  mass : n*n ≤ k*cells.card

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Prune by degree before a one-sided structure theorem. -/
private theorem rich {α : Type*} (A : Finset α) (f : α → ℕ) {n k : ℕ}
    (ha : A.card ≤ n) (hd : n*n ≤ k * ∑ a ∈ A, f a) :
    let S := A.filter fun a => n ≤ (2*k)*f a
    n*n ≤ (2*k) * ∑ a ∈ S, f a := by
  classical
  let p a := n ≤ (2*k)*f a
  have bad : (2*k)*(∑ a ∈ A.filter (fun x => ¬p x), f a) ≤ n*n := calc
    _ = ∑ a ∈ A.filter (fun x => ¬p x), (2*k)*f a := mul_sum ..
    _ ≤ ∑ _ ∈ A.filter (fun x => ¬p x), n := sum_le_sum fun _ h => (lt_of_not_ge (mem_filter.mp h).2).le
    _ ≤ n*n := by simpa using Nat.mul_le_mul_right n ((card_filter_le ..).trans ha)
  have part := sum_filter_add_sum_filter_not A p f
  have e : (2*k)*((A.filter p).sum f) + (2*k)*((A.filter (fun x => ¬p x)).sum f) =
      2*(k*A.sum f) := by
    rw [←mul_add,←mul_assoc,part]
  change n*n ≤ k*A.sum f at hd
  change (2*k)*((A.filter (fun x => ¬p x)).sum f) ≤ n*n at bad
  dsimp only
  have main : n*n ≤ (2*k)*((A.filter p).sum f) := by omega
  exact main

omit [Module ℝ V] in
/-- Pin one output across many popular columns. This is just double counting
in the graph on columns and output names. -/
private theorem pin (U S Z : Finset V) (q : V → V) {n P : ℕ}
    (hz : Z.card ≤ n) (hne : Z.Nonempty)
    (h : ∀ b ∈ S, n ≤ P*(Z.filter (fun z => z-q b ∈ U)).card) :
    ∃ z ∈ Z, S.card ≤ P * (S.filter (fun b => z-q b ∈ U)).card := by
  let r b z := z - q b ∈ U
  have hm : S.card*n ≤ P*∑ z ∈ Z, (S.bipartiteBelow r z).card := calc
    _ = ∑ _ ∈ S, n := by simp
    _ ≤ ∑ b ∈ S, P*(Z.bipartiteAbove r b).card := sum_le_sum h
    _ = _ := by rw [←mul_sum,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  have hh : (∑ _ ∈ Z, S.card) ≤ ∑ z ∈ Z, P*(S.bipartiteBelow r z).card := by
    rw [←mul_sum]; simp only [sum_const,nsmul_eq_mul]
    exact (Nat.mul_le_mul_right _ hz).trans ((Nat.mul_comm ..) ▸ hm)
  exact exists_le_of_sum_le hne hh

/-- Bound for both the reciprocal retained density and the structural losses. -/
def restrictionCost (k : ℕ) := (32*k^2)^4 + 16384*(2*k)^6 + 8*k + 1

/-- `U` has bounded difference constant; both `V'` and `t • V'` are in
reflected translates of `U`. Only the normed *counts* use `n`. -/
theorem restrict_table {t : ℝ} {k n : ℕ} (T : Table V t k n) (hk : 0 < k) (hn : 0 < n) :
    let M := restrictionCost k
    ∃ (U V' : Finset V) (c d : V), U ⊆ T.A ∧ V' ⊆ T.B ∧
      n ≤ M*U.card ∧ n ≤ M*V'.card ∧ (U-U).card ≤ M*U.card ∧
      (∀ b ∈ V', c-b ∈ U ∧ d-t • b ∈ U) ∧
      n*n ≤ M*((U ×ˢ V').filter (· ∈ T.cells)).card := by
  classical
  let row a := (T.B.filter fun b => (a,b) ∈ T.cells).card
  let H := T.A.filter fun a => n ≤ (2*k)*row a
  have er : T.cells = (T.A ×ˢ T.B).filter (· ∈ T.cells) := by
    ext p; exact ⟨fun h => mem_filter.mpr ⟨T.banks h,h⟩, fun h => (mem_filter.mp h).2⟩
  have sumrow (X : Finset V) : ((X ×ˢ T.B).filter (· ∈ T.cells)).card = ∑ a ∈ X, row a := by
    simp only [row,card_eq_sum_ones,sum_filter,sum_product]
  have hmass := T.mass
  rw [er,sumrow] at hmass
  have hH := rich T.A row T.sizeA hmass
  change n*n ≤ (2*k)*(∑ a ∈ H, row a) at hH
  rw [←sumrow] at hH
  have sub : (H ×ˢ T.B).filter (· ∈ T.cells) ⊆ (H ×ˢ T.B).filter (fun w => w.1+w.2 ∈ T.C) := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (T.laws _ (mem_filter.mp hp).2).1⟩
  have hBSG := hH.trans (Nat.mul_le_mul_left _ (card_le_card sub))
  obtain ⟨U,uH,usize,udiff⟩ := Erdos101Research.dense_graph_bsg_explicit (2*k) (by omega)
    H T.B T.C n hn ((card_filter_le ..).trans T.sizeA) T.sizeB T.sizeC hBSG
  let col b := (U.filter fun a => (a,b) ∈ T.cells).card
  have sumcol (Y : Finset V) : ((U ×ˢ Y).filter (· ∈ T.cells)).card = ∑ b ∈ Y, col b := by
    simp only [col,card_eq_sum_ones,sum_filter,sum_product_right]
  have left : U.card*n ≤ (2*k)*∑ a ∈ U, row a := by
    calc _ = ∑ _ ∈ U, n := by simp
         _ ≤ ∑ a ∈ U, (2*k)*row a := sum_le_sum fun _ ha => (mem_filter.mp (uH ha)).2
         _ = _ := (mul_sum ..).symm
  let Q := 16*k^2
  let P := 2*Q
  have ub : n ≤ (8*k)*U.card := by convert usize using 1; ring
  have ee : n*n ≤ Q*∑ b ∈ T.B, col b := calc
    _ ≤ ((8*k)*U.card)*n := Nat.mul_le_mul_right _ ub
    _ = (8*k)*(U.card*n) := by ring
    _ ≤ (8*k)*((2*k)*∑ a ∈ U, row a) := Nat.mul_le_mul_left _ left
    _ = _ := by rw [←sumrow,←sumcol]; dsimp [Q]; ring
  let Y := T.B.filter fun b => n ≤ P * col b
  have hY := rich T.B col T.sizeB ee
  change n*n ≤ P*∑ b ∈ Y, col b at hY
  have uA := uH.trans (filter_subset ..)
  have un : U.card ≤ n := (card_le_card uA).trans T.sizeA
  have ysize : n ≤ P*Y.card := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ hn
    calc n*n ≤ _ := hY
         _ ≤ P*(∑ _ ∈ Y, n) := Nat.mul_le_mul_left _ (sum_le_sum fun _ _ => (card_filter_le ..).trans un)
         _ = _ := by simp [mul_assoc]
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.mul_pos hn hn).trans_le T.mass))
  have get (Z : Finset V) (q : V → V) (S : Finset V) (hS : S ⊆ Y) (zsize : Z.card ≤ n)
      (hz : ∀ w ∈ T.cells, w.1+q w.2 ∈ Z) :
      ∃ z ∈ Z, S.card ≤ P*(S.filter fun b => z-q b ∈ U).card := by
    apply pin U S Z q zsize ⟨_, hz p hp⟩
    intro b hb
    refine (mem_filter.mp (hS hb)).2.trans (Nat.mul_le_mul_left _ ?_)
    apply card_le_card_of_injOn (fun a => a+q b)
    · intro a ha
      obtain ⟨hu,he⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hz (a,b) he,by simpa using hu⟩
    · exact (add_left_injective (q b)).injOn
  obtain ⟨c,_,hc⟩ := get T.C id Y Subset.rfl T.sizeC (fun w h => (T.laws w h).1)
  let Y₁ := Y.filter fun b => c-b ∈ U
  change Y.card ≤ P*Y₁.card at hc
  obtain ⟨d,_,hd⟩ := get T.D (t • ·) Y₁ (filter_subset ..) T.sizeD (fun w h => (T.laws w h).2)
  let Z := Y₁.filter fun b => d-t • b ∈ U
  change Y₁.card ≤ P*Z.card at hd
  have zY : Z ⊆ Y := (filter_subset ..).trans (filter_subset ..)
  have zs : n ≤ P^3*Z.card := calc
    _ ≤ _ := ysize
    _ ≤ P*(P*Y₁.card) := Nat.mul_le_mul_left _ hc
    _ ≤ P*(P*(P*Z.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
    _ = _ := by ring
  have edges : n*n ≤ P^4*((U ×ˢ Z).filter (· ∈ T.cells)).card := calc
    _ ≤ (P^3*Z.card)*n := Nat.mul_le_mul_right _ zs
    _ = P^3*(∑ _ ∈ Z, n) := by simp [mul_assoc]
    _ ≤ P^3*(∑ b ∈ Z, P*col b) := Nat.mul_le_mul_left _ (sum_le_sum fun _ h => (mem_filter.mp (zY h)).2)
    _ = _ := by rw [←mul_sum,sumcol]; ring
  have p4 : P^4 ≤ restrictionCost k := by dsimp [P,Q,restrictionCost]; ring_nf; omega
  have p3 : P^3 ≤ P^4 := Nat.pow_le_pow_right (by dsimp [P,Q]; positivity) (by decide)
  exact ⟨U,Z,c,d,uA,zY.trans (filter_subset ..),ub.trans (Nat.mul_le_mul_right _ (by unfold restrictionCost; omega)),
    zs.trans (Nat.mul_le_mul_right _ (p3.trans p4)),udiff.trans (Nat.mul_le_mul_right _ (by unfold restrictionCost; omega)),
    fun _ hb => ⟨(mem_filter.mp (mem_filter.mp hb).1).2,(mem_filter.mp hb).2⟩,
    edges.trans (Nat.mul_le_mul_right _ p4)⟩

end E101.Terminal.Sampler
