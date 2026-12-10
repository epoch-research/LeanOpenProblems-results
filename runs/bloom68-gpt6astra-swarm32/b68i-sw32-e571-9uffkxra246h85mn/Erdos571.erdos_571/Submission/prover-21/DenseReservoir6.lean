import FormalConjecturesUtil

/-!
# A constant-side common-neighborhood lemma

Counting injective tuples gives a common neighborhood whose relative size is independent
of the size of the opposite vertex class.
-/

open Finset

namespace Erdos571.DenseReservoir

variable {X Y : Type*}

/-- Embeddings whose images lie in a neighborhood are embeddings into that neighborhood. -/
def neighborhoodEmbeddingEquiv (R : X → Y → Prop) (y : Y) (k : ℕ) :
    {f : Fin k ↪ X // ∀ i, R (f i) y} ≃ (Fin k ↪ {x : X // R x y}) where
  toFun f :=
    ⟨fun i => ⟨f.1 i, f.2 i⟩, fun i j hij => f.1.injective (congrArg Subtype.val hij)⟩
  invFun f := ⟨f.trans (Function.Embedding.subtype _), fun i => (f i).2⟩
  left_inv f := by ext i; rfl
  right_inv f := by ext i; rfl

open scoped Classical in
/-- Double count pairs consisting of an injective tuple and one of its common neighbors. -/
theorem common_neighbors_sum [Fintype X] [Fintype Y] (R : X → Y → Prop) (k : ℕ) :
    (∑ f : Fin k ↪ X, Fintype.card {y : Y // ∀ i, R (f i) y}) =
      ∑ y : Y, (Fintype.card {x : X // R x y}).descFactorial k := by
  have he (y : Y) :
      Fintype.card {f : Fin k ↪ X // ∀ i, R (f i) y} =
        (Fintype.card {x : X // R x y}).descFactorial k := by
    rw [Fintype.card_congr (neighborhoodEmbeddingEquiv R y k), Fintype.card_embedding_eq,
      Fintype.card_fin]
  simp_rw [← he]
  simp_rw [Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_comm

open scoped Classical in
/-- A fixed-size injective tuple has a large common neighborhood, provided every column
has a positive-density neighborhood and the tuple is small compared to that degree. -/
theorem exists_large_common_neighborhood [Fintype X] [Fintype Y]
    (R : X → Y → Prop) (k : ℕ) {η : ℝ}
    (hη : 0 ≤ η) (hk : k ≤ Fintype.card X)
    (hsize : 2 * (k : ℝ) ≤ η * Fintype.card X)
    (hdegree : ∀ y : Y, η * Fintype.card X ≤
      (Fintype.card {x : X // R x y} : ℝ)) :
    ∃ f : Fin k ↪ X,
      (η / 2) ^ k * (Fintype.card Y : ℝ) ≤
        (Fintype.card {y : Y // ∀ i, R (f i) y} : ℝ) := by
  letI : Nonempty (Fin k ↪ X) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hk)
  have hlocal (y : Y) :
      (η * Fintype.card X / 2) ^ k ≤
        ((Fintype.card {x : X // R x y}).descFactorial k : ℝ) := by
    let d := Fintype.card {x : X // R x y}
    have hd : η * Fintype.card X ≤ (d : ℝ) := hdegree y
    have hkd : k ≤ d := by
      have : (k : ℝ) ≤ (d : ℝ) := by linarith
      exact_mod_cast this
    have hsub : η * Fintype.card X / 2 ≤ ((d + 1 - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ d + 1), Nat.cast_add, Nat.cast_one]
      linarith
    exact (pow_le_pow_left₀ (by positivity) hsub k).trans
      (by exact_mod_cast Nat.pow_sub_le_descFactorial d k)
  have hsum :
      (η / 2) ^ k * (Fintype.card Y : ℝ) * (Fintype.card X : ℝ) ^ k ≤
        ∑ f : Fin k ↪ X, (Fintype.card {y : Y // ∀ i, R (f i) y} : ℝ) := by
    have h := Finset.sum_le_sum (fun y (_hy : y ∈ (Finset.univ : Finset Y)) => hlocal y)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    have hc := common_neighbors_sum R k
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hc
    simp only [Nat.cast_sum] at hcast
    rw [hcast]
    calc
      (η / 2) ^ k * (Fintype.card Y : ℝ) * (Fintype.card X : ℝ) ^ k =
          (Fintype.card Y : ℝ) * (η * Fintype.card X / 2) ^ k := by
            rw [show η * (Fintype.card X : ℝ) / 2 =
                (η / 2) * Fintype.card X by ring, mul_pow]
            ring
      _ ≤ _ := h
  have hecard : (Fintype.card (Fin k ↪ X) : ℝ) ≤ (Fintype.card X : ℝ) ^ k := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow (Fintype.card X) k
  have havg :
      ∑ _f : Fin k ↪ X, ((η / 2) ^ k * (Fintype.card Y : ℝ)) ≤
        ∑ f : Fin k ↪ X, (Fintype.card {y : Y // ∀ i, R (f i) y} : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hecard (by positivity)).trans
      (by simpa [mul_comm, mul_left_comm, mul_assoc] using hsum)
  obtain ⟨f, _, hf⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty) havg
  exact ⟨f, hf⟩

open scoped Classical in
/-- Finset form of `exists_large_common_neighborhood`. -/
theorem exists_large_common_finset [Fintype X] [Fintype Y]
    (s : Finset X) (t : Finset Y) (R : X → Y → Prop) (k : ℕ) {η : ℝ}
    (hη : 0 ≤ η) (hk : k ≤ s.card)
    (hsize : 2 * (k : ℝ) ≤ η * s.card)
    (hdegree : ∀ y ∈ t, η * s.card ≤ ((s.filter fun x => R x y).card : ℝ)) :
    ∃ A ⊆ s, ∃ B ⊆ t, A.card = k ∧
      (η / 2) ^ k * (t.card : ℝ) ≤ (B.card : ℝ) ∧
      ∀ x ∈ A, ∀ y ∈ B, R x y := by
  have hdegree' (y : t) : η * Fintype.card s ≤
      (Fintype.card {x : s // R x.1 y.1} : ℝ) := by
    have hc : Fintype.card {x : s // R x.1 y.1} = (s.filter fun x => R x y.1).card := by
      rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun x => x ∈ s) (fun x => R x y.1)), Fintype.card_subtype]
      congr 1
      ext x
      simp
    simpa only [Fintype.card_coe, hc] using hdegree y.1 y.2
  obtain ⟨f, hf⟩ := exists_large_common_neighborhood
    (fun (x : s) (y : t) => R x.1 y.1) k hη (by simpa using hk)
    (by simpa using hsize) hdegree'
  let A : Finset X := Finset.univ.map (f.trans (Function.Embedding.subtype (· ∈ s)))
  let B : Finset Y := t.filter fun y => ∀ i, R (f i).1 y
  have hcB : Fintype.card {y : t // ∀ i, R (f i).1 y.1} = B.card := by
    rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun y => y ∈ t) (fun y => ∀ i, R (f i).1 y)), Fintype.card_subtype]
    change (Finset.filter (fun y => y ∈ t ∧ ∀ i, R (f i).1 y) Finset.univ).card = B.card
    congr 1
    ext y
    simp [B]
  refine ⟨A, ?_, B, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
    exact hi ▸ (f i).2
  · simp [A]
  · simpa only [Fintype.card_coe, hcB] using hf
  · intro x hx y hy
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
    exact hi ▸ (Finset.mem_filter.mp hy).2 i

open scoped Classical in
/-- A positive-density family of bounded nonnegative degrees has many popular columns. -/
theorem popular_card_lower (t : Finset Y) (w : Y → ℝ) {η S : ℝ}
    (hη : 0 ≤ η) (hS : 0 < S)
    (hmax : ∀ y ∈ t, w y ≤ S)
    (hmass : η * S * t.card ≤ ∑ y ∈ t, w y) :
    (η / 2) * (t.card : ℝ) ≤
      ((t.filter fun y => η * S / 2 ≤ w y).card : ℝ) := by
  let P := t.filter fun y => η * S / 2 ≤ w y
  have hup : (∑ y ∈ t, w y) ≤ η * S / 2 * t.card + S * P.card := by
    calc
      (∑ y ∈ t, w y) ≤ ∑ y ∈ t, (η * S / 2 + if y ∈ P then S else 0) := by
        apply Finset.sum_le_sum
        intro y hy
        by_cases hp : y ∈ P
        · simp only [hp, if_pos]
          have := hmax y hy
          have : 0 ≤ η * S / 2 := by positivity
          linarith
        · simp only [hp, if_false, add_zero]
          have : w y < η * S / 2 := by
            simpa only [P, Finset.mem_filter, hy, true_and, not_le] using hp
          exact this.le
      _ = η * S / 2 * t.card + S * P.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_filter]
        have hfilter : (t.filter fun y => y ∈ P) = P := by ext y; simp [P]
        rw [hfilter, Finset.sum_const, nsmul_eq_mul]
        ring
  change η / 2 * (t.card : ℝ) ≤ (P.card : ℝ)
  apply (mul_le_mul_iff_right₀ hS).mp
  nlinarith

open scoped Classical in
/-- Dense-relation version. The common-neighborhood factor depends on `η,k`, not on
`#s`, so it remains a fixed positive constant as the ambient sets grow. -/
theorem exists_dense_reservoir [Fintype X] [Fintype Y]
    (s : Finset X) (t : Finset Y) (R : X → Y → Prop) (k : ℕ) {η : ℝ}
    (hs : s.Nonempty) (hη : 0 < η) (hηone : η ≤ 1)
    (hsize : 4 * (k : ℝ) ≤ η * s.card)
    (hmass : η * (s.card : ℝ) * t.card ≤
      ∑ y ∈ t, ((s.filter fun x => R x y).card : ℝ)) :
    ∃ A ⊆ s, ∃ B ⊆ t, A.card = k ∧
      ((η / 2) * (η / 4) ^ k) * (t.card : ℝ) ≤ (B.card : ℝ) ∧
      ∀ x ∈ A, ∀ y ∈ B, R x y := by
  let P := t.filter fun y => η * s.card / 2 ≤ ((s.filter fun x => R x y).card : ℝ)
  have hspos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hpop : (η / 2) * (t.card : ℝ) ≤ (P.card : ℝ) :=
    popular_card_lower t (fun y => ((s.filter fun x => R x y).card : ℝ)) hη.le hspos
      (fun y _ => by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hmass
  have hk : k ≤ s.card := by
    have hηs : η * (s.card : ℝ) ≤ (s.card : ℝ) := by nlinarith
    exact_mod_cast (show (k : ℝ) ≤ (s.card : ℝ) by linarith)
  obtain ⟨A, hAs, B, hBP, hAk, hBcard, hcomplete⟩ :=
    exists_large_common_finset s P R k (show 0 ≤ η / 2 by positivity) hk
      (by linarith) (by
        intro y hy
        have h := (Finset.mem_filter.mp hy).2
        nlinarith)
  refine ⟨A, hAs, B, hBP.trans (Finset.filter_subset _ _), hAk, ?_, hcomplete⟩
  calc
    ((η / 2) * (η / 4) ^ k) * (t.card : ℝ) =
        (η / 4) ^ k * ((η / 2) * t.card) := by ring
    _ ≤ (η / 4) ^ k * P.card := mul_le_mul_of_nonneg_left hpop (by positivity)
    _ ≤ (B.card : ℝ) := by convert hBcard using 1 <;> congr 2 <;> ring

end Erdos571.DenseReservoir
