import FormalConjecturesUtil
import Submission.TreeCount

/-! Counting fixed-length vertex-vector walks under maximum-degree bounds. -/

open Finset Fintype

set_option maxHeartbeats 400000

namespace Erdos571.PathCounting

variable {V : Type*} (G : SimpleGraph V)

/-- A walk is represented by its ordered vertex vector. -/
def IsWalk {n : ℕ} (p : Fin (n + 1) → V) : Prop :=
  ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)

/-- Walk vectors of length `n` with prescribed initial vertex. -/
abbrev From (n : ℕ) (x : V) :=
  {p : Fin (n + 1) → V // p 0 = x ∧ IsWalk G p}

lemma isWalk_tail {n : ℕ} {p : Fin (n + 2) → V} (h : IsWalk G p) :
    IsWalk G (Fin.tail p) := by
  intro i
  exact h i.succ

lemma isWalk_cons {n : ℕ} (x : V) {p : Fin (n + 1) → V} (h : IsWalk G p)
    (hfirst : G.Adj x (p 0)) : IsWalk G (Fin.cons x p) := by
  intro i
  induction i using Fin.cases with
  | zero => simpa using hfirst
  | succ i => simpa using h i

/-- Removing the first edge gives a neighbour and a shorter walk. -/
def fromSuccEquiv (n : ℕ) (x : V) :
    From G (n + 1) x ≃ Σ y : G.neighborSet x, From G n y := by
  refine {
    toFun := fun p => ⟨⟨p.1 1, ?_⟩, ⟨Fin.tail p.1, rfl, isWalk_tail G p.2.2⟩⟩
    invFun := fun q => ⟨Fin.cons x q.2.1, by simp, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · simpa [p.2.1] using p.2.2 0
  · apply isWalk_cons G x q.2.2.2
    rw [q.2.2.1]
    exact q.1.property
  · intro p
    apply Subtype.ext
    funext i
    induction i using Fin.cases with
    | zero => simpa using p.2.1.symm
    | succ i => rfl
  · rintro ⟨⟨y, hy⟩, ⟨p, hp, hw⟩⟩
    change p 0 = y at hp
    subst y
    rfl


@[simp] lemma from_start {n : ℕ} {x : V} (p : From G n x) : p.1 0 = x := p.2.1

/-- Move a predicate on the second coordinate through a dependent sum. -/
def subtypeSigmaRight {A : Type*} {B : A → Type*} (P : ∀ a, B a → Prop) :
    {q : Σ a, B a // P q.1 q.2} ≃ Σ a, {b : B a // P a b} where
  toFun q := ⟨q.1.1, ⟨q.1.2, q.2⟩⟩
  invFun q := ⟨⟨q.1, q.2.1⟩, q.2.2⟩
  left_inv := by rintro ⟨⟨a, b⟩, h⟩; rfl
  right_inv := by rintro ⟨a, b, h⟩; rfl

def fromFixedSuccEquiv (n : ℕ) (x y : V) (i : Fin (n + 1)) :
    {p : From G (n + 1) x // p.1 i.succ = y} ≃
      Σ z : G.neighborSet x, {p : From G n z // p.1 i = y} :=
  ((fromSuccEquiv G n x).subtypeEquiv (fun _ => Iff.rfl)).trans
    (subtypeSigmaRight (fun (z : G.neighborSet x) (p : From G n z) => p.1 i = y))


lemma isWalk_iff_pathGraph_hom {n : ℕ} (p : Fin (n + 1) → V) :
    IsWalk G p ↔ ∀ i j, (SimpleGraph.pathGraph (n + 1)).Adj i j → G.Adj (p i) (p j) := by
  constructor
  · intro hp i j hij
    rw [SimpleGraph.pathGraph_adj] at hij
    rcases hij with hij | hji
    · let t : Fin n := ⟨i, by have := j.isLt; omega⟩
      have ht₁ : t.castSucc = i := Fin.ext rfl
      have ht₂ : t.succ = j := Fin.ext hij
      simpa only [ht₁, ht₂] using hp t
    · let t : Fin n := ⟨j, by have := i.isLt; omega⟩
      have ht₁ : t.castSucc = j := Fin.ext rfl
      have ht₂ : t.succ = i := Fin.ext hji
      simpa only [ht₁, ht₂] using (hp t).symm
  · intro hp i
    apply hp
    simp [SimpleGraph.pathGraph_adj]

def copyWalkEquiv (n : ℕ) : SimpleGraph.Copy (SimpleGraph.pathGraph (n + 1)) G ≃
    {p : Fin (n + 1) → V // Function.Injective p ∧ IsWalk G p} where
  toFun f := ⟨f, f.injective, (isWalk_iff_pathGraph_hom G f).mpr (fun _ _ => f.toHom.map_adj)⟩
  invFun p := ⟨⟨p.1, (isWalk_iff_pathGraph_hom G p.1).mp p.2.2 _ _⟩, p.2.1⟩
  left_inv f := by apply SimpleGraph.Copy.ext; intro i; rfl
  right_inv p := rfl

/-- The explicit edge enumeration for a path. -/
def pathEdge (n : ℕ) (i : Fin n) : (SimpleGraph.pathGraph (n + 1)).edgeSet :=
  ⟨s(i.castSucc, i.succ), by
    change (SimpleGraph.pathGraph (n + 1)).Adj i.castSucc i.succ
    simp [SimpleGraph.pathGraph_adj]⟩

lemma pathEdge_bijective (n : ℕ) : Function.Bijective (pathEdge n) := by
  constructor
  · intro i j hij
    have h := congrArg Subtype.val hij
    simp only [pathEdge, Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h₁, h₂⟩
    · exact Fin.castSucc_injective _ h
    · have h₁ := congrArg Fin.val h₁
      have h₂ := congrArg Fin.val h₂
      simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
      omega
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ i j =>
      change (SimpleGraph.pathGraph (n + 1)).Adj i j at he
      rw [SimpleGraph.pathGraph_adj] at he
      rcases he with h | h
      · let t : Fin n := ⟨i, by have := j.isLt; omega⟩
        refine ⟨t, ?_⟩
        apply Subtype.ext
        apply Sym2.eq_iff.mpr
        exact Or.inl ⟨Fin.ext rfl, Fin.ext h⟩
      · let t : Fin n := ⟨j, by have := i.isLt; omega⟩
        refine ⟨t, ?_⟩
        apply Subtype.ext
        apply Sym2.eq_iff.mpr
        exact Or.inr ⟨Fin.ext rfl, Fin.ext h⟩

lemma pathGraph_isTree (n : ℕ) : (SimpleGraph.pathGraph (n + 1)).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨SimpleGraph.pathGraph_connected n, ?_⟩
  have hc := Nat.card_congr (Equiv.ofBijective (pathEdge n) (pathEdge_bijective n))
  simpa only [Nat.card_fin] using congrArg (· + 1) hc.symm

section Finite

variable [Fintype V]
open scoped Classical

lemma from_card_zero (x : V) : Fintype.card (From G 0 x) = 1 := by
  classical
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨fun _ => x, rfl, fun i => Fin.elim0 i⟩, ?_⟩
  intro p
  apply Subtype.ext
  funext i
  have hi : i = 0 := Fin.ext (by omega)
  simp [hi, p.2.1]

lemma from_card_succ (n : ℕ) (x : V) :
    Fintype.card (From G (n + 1) x) = ∑ y : G.neighborSet x, Fintype.card (From G n y) := by
  classical
  rw [Fintype.card_congr (fromSuccEquiv G n x), Fintype.card_sigma]

/-- At most `D^n` walks start at a prescribed vertex when every degree is at most `D`. -/
lemma from_card_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (n : ℕ) (x : V) :
    Fintype.card (From G n x) ≤ D ^ n := by
  classical
  induction n generalizing x with
  | zero => simp [from_card_zero]
  | succ n ih =>
    rw [from_card_succ]
    calc
      _ ≤ ∑ _y : G.neighborSet x, D ^ n := Finset.sum_le_sum (fun y _ => ih y)
      _ = G.degree x * D ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [G.card_neighborSet_eq_degree]
      _ ≤ D * D ^ n := Nat.mul_le_mul_right _ (hD x)
      _ = D ^ (n + 1) := (pow_succ' _ _).symm


lemma from_card_fixed_zero (n : ℕ) (x y : V) :
    Fintype.card {p : From G n x // p.1 0 = y} =
      if x = y then Fintype.card (From G n x) else 0 := by
  classical
  rw [Fintype.card_subtype]
  simp only [from_start]
  split_ifs with h <;> simp [h]

lemma from_card_fixed_succ (n : ℕ) (x y : V) (i : Fin (n + 1)) :
    Fintype.card {p : From G (n + 1) x // p.1 i.succ = y} =
      ∑ z : G.neighborSet x, Fintype.card {p : From G n z // p.1 i = y} := by
  classical
  rw [Fintype.card_congr (fromFixedSuccEquiv G n x y i), Fintype.card_sigma]

/-- Prescribing any vertex after the start saves one maximum-degree factor. -/
lemma from_card_fixed_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (n : ℕ) (x y : V) (j : Fin (n + 1)) (hj : 0 < j.val) :
    Fintype.card {p : From G n x // p.1 j = y} ≤ D ^ (n - 1) := by
  classical
  induction n generalizing x y with
  | zero => have := j.isLt; omega
  | succ n ih =>
    induction j using Fin.cases with
    | zero => simp at hj
    | succ i =>
      rw [from_card_fixed_succ]
      by_cases hi : i = 0
      · subst i
        simp only [from_card_fixed_zero, Nat.add_sub_cancel]
        by_cases hz : ∃ z : G.neighborSet x, z.val = y
        · obtain ⟨z, hz⟩ := hz
          have he (w : G.neighborSet x) : w.val = y ↔ w = z := by
            rw [← hz]
            exact Subtype.val_inj
          simpa only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true] using
            from_card_le G D hD n z
        · have he (z : G.neighborSet x) : z.val ≠ y := fun h => hz ⟨z, h⟩
          simp only [he, if_false, Finset.sum_const_zero, Nat.zero_le]
      · have hip : 0 < i.val := by
          have hine : i.val ≠ 0 := fun h => hi (Fin.ext h)
          omega
        have hn : 1 ≤ n := by have := i.isLt; omega
        calc
          _ ≤ ∑ _z : G.neighborSet x, D ^ (n - 1) :=
            Finset.sum_le_sum (fun z _ => ih z y i hip)
          _ = G.degree x * D ^ (n - 1) := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            rw [G.card_neighborSet_eq_degree]
          _ ≤ D * D ^ (n - 1) := Nat.mul_le_mul_right _ (hD x)
          _ = D ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
          _ = D ^ (n + 1 - 1) := by simp


/-- Union bound for finite predicates, phrased without finset representation choices. -/
lemma card_exists_le_sum {A I : Type*} [Fintype A] [Fintype I] (P : I → A → Prop) :
    Fintype.card {a : A // ∃ i, P i a} ≤ ∑ i, Fintype.card {a : A // P i a} := by
  classical
  let f : (Σ i, {a : A // P i a}) → {a : A // ∃ i, P i a} :=
    fun x => ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨a, i, hi⟩
    exact ⟨⟨i, ⟨a, hi⟩⟩, rfl⟩
  simpa only [Fintype.card_sigma] using Fintype.card_le_of_surjective f hf

/-- At most `n |Z| D^(n-1)` walks hit a forbidden vertex after the prescribed start. -/
lemma from_card_hits_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (n : ℕ) (x : V) (Z : Finset V) :
    Fintype.card {p : From G n x // ∃ j : Fin n, p.1 j.succ ∈ Z} ≤
      n * Z.card * D ^ (n - 1) := by
  classical
  let P : (Fin n × Z) → From G n x → Prop := fun q p => p.1 q.1.succ = q.2.1
  have he (p : From G n x) : (∃ j : Fin n, p.1 j.succ ∈ Z) ↔ ∃ q, P q p := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨(j, ⟨p.1 j.succ, hj⟩), rfl⟩
    · rintro ⟨⟨j, y⟩, h⟩
      refine ⟨j, ?_⟩
      simpa only [P, h] using y.property
  have hcard : Fintype.card {p : From G n x // ∃ j : Fin n, p.1 j.succ ∈ Z} =
      Fintype.card {p : From G n x // ∃ q, P q p} :=
    Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) he)
  rw [hcard]
  calc
    _ ≤ ∑ q, Fintype.card {p : From G n x // P q p} := card_exists_le_sum P
    _ ≤ ∑ _q : Fin n × Z, D ^ (n - 1) := by
      apply Finset.sum_le_sum
      rintro ⟨j, y⟩ _
      exact from_card_fixed_le G D hD n x y j.succ (by simp)
    _ = n * Z.card * D ^ (n - 1) := by simp [Fintype.card_prod]

/-- A degree bound for any finite family of walk vectors with a prescribed start. -/
lemma family_card_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (n : ℕ) (x : V)
    (s : Finset (Fin (n + 1) → V))
    (hstart : ∀ p ∈ s, p 0 = x) (hwalk : ∀ p ∈ s, IsWalk G p) :
    s.card ≤ D ^ n := by
  classical
  let f : s → From G n x := fun p => ⟨p.1, hstart p.1 p.2, hwalk p.1 p.2⟩
  have hf : Function.Injective f := by
    intro p q h
    exact Subtype.ext (congrArg (fun r : From G n x => r.1) h)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe] at hc
  exact hc.trans (from_card_le G D hD n x)

/-- The same estimate with a second prescribed vertex at any noninitial position. -/
lemma family_fixed_card_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (n : ℕ) (x y : V)
    (j : Fin (n + 1)) (hj : 0 < j.val) (s : Finset (Fin (n + 1) → V))
    (hstart : ∀ p ∈ s, p 0 = x) (hwalk : ∀ p ∈ s, IsWalk G p)
    (hfixed : ∀ p ∈ s, p j = y) :
    s.card ≤ D ^ (n - 1) := by
  classical
  let f : s → {p : From G n x // p.1 j = y} :=
    fun p => ⟨⟨p.1, hstart p.1 p.2, hwalk p.1 p.2⟩, hfixed p.1 p.2⟩
  have hf : Function.Injective f := by
    intro p q h
    exact Subtype.ext (congrArg (fun p => p.1.1) h)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe] at hc
  exact hc.trans (from_card_fixed_le G D hD n x y j hj)

/-- The maximum-degree contamination bound for an arbitrary walk family. -/
lemma family_hits_card_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (n : ℕ) (x : V)
    (s : Finset (Fin (n + 1) → V)) (Z : Finset V)
    (hstart : ∀ p ∈ s, p 0 = x) (hwalk : ∀ p ∈ s, IsWalk G p) :
    (s.filter (fun p => ∃ j : Fin n, p j.succ ∈ Z)).card ≤
      n * Z.card * D ^ (n - 1) := by
  classical
  let t := s.filter (fun p => ∃ j : Fin n, p j.succ ∈ Z)
  let f : t → {p : From G n x // ∃ j : Fin n, p.1 j.succ ∈ Z} := fun p =>
    ⟨⟨p.1, hstart _ (Finset.mem_filter.mp p.2).1, hwalk _ (Finset.mem_filter.mp p.2).1⟩,
      (Finset.mem_filter.mp p.2).2⟩
  have hf : Function.Injective f := by
    intro p q h
    exact Subtype.ext (congrArg (fun p => p.1.1) h)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe] at hc
  exact hc.trans (from_card_hits_le G D hD n x Z)


/-- All simple length-`n` paths, in ordered vertex-vector form. -/
noncomputable def paths (n : ℕ) : Finset (Fin (n + 1) → V) :=
  Finset.univ.filter (fun p => Function.Injective p ∧ IsWalk G p)

@[simp] lemma mem_paths (n : ℕ) (p : Fin (n + 1) → V) :
    p ∈ paths G n ↔ Function.Injective p ∧ IsWalk G p := by simp [paths]

/-- Quantitative greedy lower bound for all simple paths. -/
lemma paths_card_lower (d n : ℕ) (hdeg : ∀ v, d + (n + 1) ≤ G.degree v) :
    Fintype.card V * d ^ n ≤ (paths G n).card := by
  classical
  have h := TreeCounting.tree_copy_count_lower (G := G) (pathGraph_isTree n) d
    (by simpa only [Fintype.card_fin] using hdeg)
  have heq : G.labelledCopyCount (SimpleGraph.pathGraph (n + 1)) = (paths G n).card := by
    calc
      _ = Fintype.card (SimpleGraph.Copy (SimpleGraph.pathGraph (n + 1)) G) := by
        unfold SimpleGraph.labelledCopyCount
        exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
      _ = Fintype.card {p : Fin (n + 1) → V // Function.Injective p ∧ IsWalk G p} :=
        Fintype.card_congr (copyWalkEquiv G n)
      _ = _ := by rw [Fintype.card_subtype]; rfl
  simpa only [Fintype.card_fin, Nat.add_sub_cancel, heq] using h

end Finite
end Erdos571.PathCounting
