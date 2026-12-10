import FormalConjecturesUtil

/-! # Uniform-family bounds from random disjoint sets -/

open scoped BigOperators Pointwise Classical
open Finset Set
namespace Erdos1020.Partition

/-- Double-counting images of one point under a transitive finite group. -/
lemma orbit_sum (G : Type*) [Fintype G] [Group G] {X : Type*} [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (f : X → ℕ) (a : X) :
    Fintype.card X * ∑ g : G, f (g • a) = Fintype.card G * ∑ x : X, f x := by
  classical
  have hconst (x : X) : ∑ g : G, f (g • x) = ∑ g : G, f (g • a) := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G a x
    simpa only [← mul_smul, Equiv.coe_mulRight, Function.comp_apply, MulOpposite.smul_eq_mul_unop] using Equiv.sum_comp (Equiv.mulRight g) (fun t : G => f (t • a))
  calc
    _ = ∑ x : X, ∑ g : G, f (g • x) := by simp [hconst]
    _ = ∑ g : G, ∑ x : X, f (g • x) := Finset.sum_comm
    _ = _ := by
      have (g : G) : ∑ x : X, f (g • x) = ∑ x : X, f x := Equiv.sum_comp (MulAction.toPerm g) f
      simp [this]

/-- Test a family against random translates of a fixed tuple of sets. -/
lemma average_test (G : Type*) [Fintype G] [Group G] {X I : Type*} [Fintype X] [Fintype I]
    [MulAction G X] [MulAction.IsPretransitive G X] (f : X → ℕ) (a : I → X) {d : ℕ}
    (h : ∀ g : G, ∑ i, f (g • a i) ≤ d) :
    Fintype.card I * ∑ x : X, f x ≤ Fintype.card X * d := by
  classical
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card G) _ Fintype.card_pos
  calc
    _ = ∑ i : I, Fintype.card G * ∑ x : X, f x := by simp [mul_left_comm]
    _ = ∑ i : I, Fintype.card X * ∑ g : G, f (g • a i) := by
      exact sum_congr rfl (fun i _ => (orbit_sum G f (a i)).symm)
    _ = Fintype.card X * ∑ g : G, ∑ i : I, f (g • a i) := by rw [← mul_sum, sum_comm]
    _ ≤ Fintype.card X * ∑ _ : G, d := by gcongr; exact h _
    _ = _ := by simp [mul_left_comm]

/-- For a uniform set family, its indicator on combinations sums to its cardinality. -/
lemma sum_indicator_uniform {n r : ℕ} (E : Set (Set (Fin n))) (hu : ∀ e ∈ E, e.ncard = r) :
    (∑ x : powersetCard (Fin n) r, if (x : Set (Fin n)) ∈ E then 1 else 0 : ℕ) = E.ncard := by
  classical
  let eqv : {x : powersetCard (Fin n) r // (x : Set (Fin n)) ∈ E} ≃ E := {
    toFun x := ⟨_, x.2⟩
    invFun x := ⟨⟨x.1.toFinset, powersetCard.mem_iff.mpr (by
      rw [← Set.ncard_eq_toFinset_card']; exact hu _ x.2)⟩, by
      change ((x.1.toFinset : Finset (Fin n)) : Set (Fin n)) ∈ E
      simp⟩
    left_inv x := by apply Subtype.ext; apply Subtype.ext; ext y; exact Set.mem_toFinset
    right_inv x := by apply Subtype.ext; exact Set.coe_toFinset _ }
  rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype]
  simpa [Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card] using Nat.card_congr eqv

/-- A family without a `k`-matching can contain at most `k-1` sets in a disjoint tuple. -/
lemma tuple_bound {n r k q : ℕ} (hr : 0 < r) (E : Set (Set (Fin n)))
    (hM : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id)
    (a : Fin q → powersetCard (Fin n) r) (hd : Pairwise fun i j =>
      Disjoint ((a i : Set (Fin n))) (a j : Set (Fin n))) :
    (∑ i : Fin q, if (a i : Set (Fin n)) ∈ E then 1 else 0 : ℕ) ≤ k - 1 := by
  classical
  rw [Finset.sum_boole, Nat.cast_id]
  by_contra! hn
  let D : Finset (Fin q) := Finset.univ.filter fun i => (a i : Set (Fin n)) ∈ E
  obtain ⟨S, hS, hSk⟩ := D.exists_subset_card_eq (n := k) (by dsimp [D]; omega)
  let b := fun i : Fin q => (a i : Set (Fin n))
  have hi : Function.Injective b := by
    intro i j h
    by_contra hij
    have hdij : Disjoint (b i) (b j) := hd hij
    rw [h, disjoint_self] at hdij
    exact (powersetCard.coe_nonempty_iff (s := a j)).mpr hr |>.ne_empty hdij
  refine hM ⟨b '' (↑S : Set (Fin q)), ?_, ?_, ?_⟩
  · rintro e ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp (hS hi)).2
  · simpa [Set.ncard_image_of_injective _ hi] using hSk
  · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ hij; exact hd (fun h => hij (congrArg b h))

/-- A random tuple of `q` disjoint `r`-sets gives the classical sampling bound. -/
lemma set_family_sampling {n r k q : ℕ} (hr : 0 < r) (hroom : r * q ≤ n)
    (E : Set (Set (Fin n))) (hu : ∀ e ∈ E, e.ncard = r)
    (hM : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    q * E.ncard ≤ n.choose r * (k - 1) := by
  classical
  let T : Fin r × Fin q ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hroom)
  let block (i : Fin q) : Fin r ↪ Fin n :=
    ⟨fun j => T (j,i), fun a b h => congrArg Prod.fst (T.injective h)⟩
  let A (i : Fin q) := powersetCard.ofFinEmb r (Fin n) (block i)
  have hd : Pairwise fun i j => Disjoint (A i : Set (Fin n)) (A j : Set (Fin n)) := by
    intro i j hij
    simp only [A, powersetCard.coe_ofFinEmb, Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    exact hij (congrArg Prod.snd (T.injective h.symm))
  let f := fun x : powersetCard (Fin n) r => if (x : Set (Fin n)) ∈ E then 1 else 0
  let : MulAction.IsPretransitive (Equiv.Perm (Fin n)) (powersetCard (Fin n) r) :=
    powersetCard.isPretransitive
  have hs := average_test (Equiv.Perm (Fin n)) f A (d := k-1) (fun g =>
    tuple_bound hr E hM (fun i => g • A i) (by
      intro i j hij
      rw [← powersetCard.coe_coe, ← powersetCard.coe_coe (s := g • A j)]
      simpa only [powersetCard.coe_smul, Finset.coe_smul_finset, powersetCard.coe_coe,
        Set.disjoint_smul_set] using hd hij))
  simpa only [Fintype.card_fin, f, sum_indicator_uniform E hu, ← Nat.card_eq_fintype_card,
    powersetCard.card, Nat.card_fin] using hs

/-- Kleitman's sharp upper bound at a perfect matching. -/
lemma set_family_perfect {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (E : Set (Set (Fin (r*k)))) (hu : ∀ e ∈ E, e.ncard = r)
    (hM : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ (r*k-1).choose r := by
  have h := set_family_sampling hr le_rfl E hu hM
  have hpos : 1 ≤ r*k := Nat.mul_pos hr hk
  have H := Nat.choose_mul_succ_eq (r*k-1) r
  rw [Nat.sub_add_cancel hpos, show r*k - r = r*(k-1) by rw [Nat.mul_sub, Nat.mul_one]] at H
  apply Nat.le_of_mul_le_mul_left (c := k) _ hk
  apply Nat.le_of_mul_le_mul_left (c := r) _ hr
  calc
    r * (k * E.ncard) ≤ r * ((r*k).choose r * (k-1)) := Nat.mul_le_mul_left _ h
    _ = (r*k-1).choose r * (r*k) := by convert H.symm using 1; ring
    _ = _ := by ring

end Erdos1020.Partition
