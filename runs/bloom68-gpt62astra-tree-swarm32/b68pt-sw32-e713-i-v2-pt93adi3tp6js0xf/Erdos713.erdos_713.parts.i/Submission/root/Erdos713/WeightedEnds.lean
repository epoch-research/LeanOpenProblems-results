import FormalConjecturesUtil

/-! Weighted finite bipartite endpoint selection, with mutually distinct endpoints. -/

namespace Lac713.WeightedEnds
open Finset
open scoped Classical

private theorem union_mass_le {α : Type*} [DecidableEq α] (w : α → ℕ) (s t : Finset α) :
    ∑ x ∈ s ∪ t, w x ≤ (∑ x ∈ s, w x) + ∑ x ∈ t, w x :=
  (Nat.le_add_right _ (∑ x ∈ s ∩ t, w x)).trans (Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := w)).le

private theorem biUnion_mass_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : α → ℕ) (s : Finset β) (B : β → Finset α) :
    ∑ x ∈ s.biUnion B, w x ≤ ∑ y ∈ s, ∑ x ∈ B y, w x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    exact (union_mass_le w (B a) _).trans (Nat.add_le_add_left ih _)

private theorem mass_le {α : Type*} (w : α → ℕ) (s : Finset α) {M : ℕ} (hw : ∀ x, w x ≤ M) :
    ∑ x ∈ s, w x ≤ s.card * M := by
  simpa using Finset.sum_le_sum (s := s) (fun x _ => hw x)

private theorem pos_mass {α : Type*} (w : α → ℕ) (s : Finset α) :
    ∑ x ∈ s.filter (fun a => 0 < w a), w x = ∑ x ∈ s, w x := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> omega

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two disjoint sets of size `k`, with no bad pair between them. `B x` is the set of
forbidden partners of `x`, and `u,v` are the respective vertex weights. -/
theorem select_sets (u v : α → ℕ) (B : α → Finset α) (k M : ℕ)
    (hu : ∀ x, u x ≤ M) (hv : ∀ y, v y ≤ M)
    (hu' : 2*k*M < ∑ x, u x) (hv' : 4*k*M < ∑ y, v y)
    (hbad : 4*k*(∑ x, u x * ∑ y ∈ B x, v y) ≤ (∑ x, u x)*(∑ y, v y)) :
    ∃ X Y : Finset α, X.card = k ∧ Y.card = k ∧ Disjoint X Y ∧
      (∀ x ∈ X, 0 < u x) ∧ (∀ y ∈ Y, 0 < v y) ∧ ∀ x ∈ X, ∀ y ∈ Y, y ∉ B x := by
  let V := ∑ y, v y
  let U := ∑ x, u x
  let R (x : α) := ∑ y ∈ B x, v y
  let W := ∑ x, u x * R x
  change 4*k*W ≤ U*V at hbad
  change 4*k*M < V at hv'
  change 2*k*M < U at hu'
  let H := univ.filter (fun x => V < 2*k*R x)
  have heavy : ∀ x ∈ H, V ≤ 2*k*R x := fun x hx => ((mem_filter.mp hx).2).le
  have hmass : (∑ x ∈ H, u x) * V ≤ 2*k*W := by
    calc
      _ = ∑ x ∈ H, u x * V := Finset.sum_mul _ _ _
      _ ≤ ∑ x ∈ H, u x * (2*k*R x) := Finset.sum_le_sum (fun x hx => Nat.mul_le_mul_left _ (heavy x hx))
      _ = 2*k * ∑ x ∈ H, u x * R x := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
      _ ≤ _ := Nat.mul_le_mul_left (2*k) (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have hH : 2*(∑ x ∈ H, u x) ≤ U := by
    apply Nat.le_of_mul_le_mul_right (c := V) _ (by omega)
    calc
      _ = 2 * ((∑ x ∈ H, u x)*V) := Nat.mul_assoc _ _ _
      _ ≤ 2 * (2*k*W) := Nat.mul_le_mul_left 2 hmass
      _ = 4*k*W := by ring
      _ ≤ _ := hbad
  have eqH : (∑ x ∈ univ \ H, u x) + ∑ x ∈ H, u x = U := Finset.sum_sdiff (Finset.subset_univ _)
  let GoodX := (univ \ H).filter (fun a => 0 < u a)
  have lsize : k ≤ GoodX.card := by
    by_contra! h
    have hl := (mass_le u GoodX hu).trans (Nat.mul_le_mul_right M h.le)
    dsimp only [GoodX] at hl
    rw [pos_mass] at hl
    rw [Nat.mul_assoc] at hu'
    omega
  obtain ⟨X,hX,hXk⟩ := Finset.exists_subset_card_eq lsize
  have hx (x) (hx : x ∈ X) : 2*k*R x ≤ V := by
    have hnot := (mem_sdiff.mp (mem_filter.mp (hX hx)).1).2
    simpa [H] using hnot
  let BadY := X.biUnion B
  have badYmass : 2*(∑ y ∈ BadY, v y) ≤ V := by
    by_cases hk : k=0
    · have hxx : X = ∅ := Finset.card_eq_zero.mp (hXk.trans hk)
      simp [BadY,hxx]
    · have hsum := Finset.sum_le_sum (s := X) hx
      have h : k*(2*(∑ x ∈ X, R x)) ≤ k*V := by
        simpa only [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hXk, Nat.mul_assoc,
          Nat.mul_left_comm k 2] using hsum
      exact (Nat.mul_le_mul_left 2 (biUnion_mass_le v X B)).trans (Nat.le_of_mul_le_mul_left h (Nat.pos_of_ne_zero hk))
  let Y0 := univ \ (X ∪ BadY)
  let GoodY := Y0.filter (fun a => 0 < v a)
  have ysize : k ≤ GoodY.card := by
    by_contra! h
    have ysmall := (mass_le v GoodY hv).trans (Nat.mul_le_mul_right M h.le)
    dsimp only [GoodY] at ysmall
    rw [pos_mass] at ysmall
    have eq : (∑ y ∈ Y0,v y) + ∑ y ∈ X ∪ BadY,v y = V := Finset.sum_sdiff (Finset.subset_univ _)
    have hXu := union_mass_le v X BadY
    have hXm := mass_le v X hv
    rw [hXk] at hXm
    rw [Nat.mul_assoc] at hv'
    omega
  obtain ⟨Y,hY,hYk⟩ := Finset.exists_subset_card_eq ysize
  have hY0 (y) (hy : y ∈ Y) : y ∉ X ∪ BadY := (mem_sdiff.mp (mem_filter.mp (hY hy)).1).2
  refine ⟨X,Y,hXk,hYk, Finset.disjoint_left.mpr (fun y hx hy => hY0 y hy (mem_union_left _ hx)),
    fun _ hx => (mem_filter.mp (hX hx)).2,fun _ hy => (mem_filter.mp (hY hy)).2,?_⟩
  intro x hx y hy hxy
  exact hY0 y hy (mem_union_right _ (mem_biUnion.mpr ⟨x,hx,hxy⟩))

/-- Function form, with `k` distinct supported endpoints on either side, two disjoint ranges,
and no forbidden pair, using the joint bad mass directly. -/
theorem select_embeddings (u v : α → ℕ) (bad : α → α → Prop) [DecidableRel bad] (k M : ℕ)
    (hu : ∀ x, u x ≤ M) (hv : ∀ y, v y ≤ M)
    (hu' : 2*k*M < ∑ x, u x) (hv' : 4*k*M < ∑ y, v y)
    (hbad : 4*k*(∑ x, ∑ y, if bad x y then u x * v y else 0) ≤ (∑ x, u x)*(∑ y, v y)) :
    ∃ x y : Fin k ↪ α, (∀ i j, x i ≠ y j) ∧ (∀ i, 0 < u (x i)) ∧ (∀ j, 0 < v (y j)) ∧
      ∀ i j, ¬bad (x i) (y j) := by
  let B (x) := univ.filter (bad x)
  have h (x : α) : u x * ∑ y ∈ B x, v y = ∑ y, if bad x y then u x * v y else 0 := by
    rw [Finset.mul_sum,Finset.sum_filter]
  obtain ⟨X,Y,hX,hY,hd,huX,hvY,hXY⟩ := select_sets u v B k M hu hv hu' hv' (by simpa only [h] using hbad)
  let ex := (Fintype.equivFinOfCardEq (α := (X : Type _)) (by simpa using hX : Fintype.card X = k)).symm
  let ey := (Fintype.equivFinOfCardEq (α := (Y : Type _)) (by simpa using hY : Fintype.card Y = k)).symm
  let x : Fin k ↪ α := ex.toEmbedding.trans (Function.Embedding.subtype _)
  let y : Fin k ↪ α := ey.toEmbedding.trans (Function.Embedding.subtype _)
  have hx (i) : x i ∈ X := (ex i).property
  have hy (j) : y j ∈ Y := (ey j).property
  refine ⟨x,y,fun i j e => Finset.disjoint_left.mp hd (hx i) (e ▸ hy j),
    fun i => huX _ (hx i),fun j => hvY _ (hy j),?_⟩
  intro i j hij
  exact hXY _ (hx i) _ (hy j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)

end Lac713.WeightedEnds
