import Submission.HTPatchLinksCount713

/-! Bounding all walks having a high same-sort diagonal. Equality of the two labels
is charged separately, since the tail controls only distinct labels. -/
open Finset
open scoped Classical
namespace HTTrain713.Links
variable {V : Type*} [Fintype V]

lemma in_hood {G : SimpleGraph V} {x y : V} : y ∈ hood G x ↔ G.Adj x y := by simp [hood]

lemma high_diagonals (G : SimpleGraph V) (L D : ℕ) (hD : ∀ x, (hood G x).card ≤ D) :
    (∑ x, ∑ y, if L ≤ cd G x y then cd G x y else 0) ≤ tail G L + Fintype.card V * D := by
  rw [tail, sum_rel (fun x y => x ≠ y ∧ L ≤ cd G x y) (cd G)]
  calc
    _ ≤ ∑ x, ∑ y, ((if x ≠ y ∧ L ≤ cd G x y then cd G x y else 0) +
        (if x = y then D else 0)) := by
      apply sum_le_sum; intro x _
      apply sum_le_sum; intro y _
      by_cases he : x = y
      · subst y
        have hc : cd G x x ≤ D := by simpa [cd] using hD x
        by_cases hh : L ≤ cd G x x <;> simp [hh, hc]
      · simp [he]
    _ = _ := by
      simp [sum_add_distrib]
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _
      split_ifs <;> rfl

/-- For a fixed high pair x,y, the third label is a common neighbor and the fourth
has at most D choices. The location of the latter neighborhood may depend on x,y. -/
lemma heavy_sum (G : SimpleGraph V) (L D : ℕ) (hD : ∀ x, (hood G x).card ≤ D)
    (F : V → V → V → V → Prop) (k : V → V → V)
    (hF : ∀ x y z u, F x y z u → L ≤ cd G x y ∧
      z ∈ hood G x ∩ hood G y ∧ u ∈ hood G (k x y)) :
    (∑ x, ∑ y, (relset (F x y)).card) ≤ (tail G L + Fintype.card V * D) * D := by
  calc
    _ ≤ ∑ x, ∑ y, (if L ≤ cd G x y then cd G x y else 0) * D := by
      apply sum_le_sum; intro x _
      apply sum_le_sum; intro y _
      by_cases hh : L ≤ cd G x y
      · rw [if_pos hh]
        exact (rel_rect (F x y) (hood G x ∩ hood G y) (hood G (k x y))
          (fun z u h => (hF x y z u h).2)).trans (Nat.mul_le_mul_left _ (hD (k x y)))
      · have hz : relset (F x y) = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
            hh (hF x y p.1 p.2 (mem_rel.mp hp)).1
        simp [hh, hz]
    _ = (∑ x, ∑ y, if L ≤ cd G x y then cd G x y else 0) * D := by simp only [sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (high_diagonals G L D hD)

def byLeftOrder : Quad V ≃ Quad V where
  toFun q := ((q.1.1, q.2.2), (q.2.1, q.1.2))
  invFun q := ((q.1.1, q.2.2), (q.2.1, q.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def byRightOrder : Quad V ≃ Quad V where
  toFun q := ((q.2.2, q.1.2), (q.1.1, q.2.1))
  invFun q := ((q.2.1, q.1.2), (q.2.2, q.1.1))
  left_inv _ := rfl
  right_inv _ := rfl

lemma high_left (G : SimpleGraph V) (L D : ℕ) (hD : ∀ x, (hood G x).card ≤ D)
    (E : V → V → Prop) (he : ∀ x y, E x y → G.Adj x y) :
    mass (fun a b v w => Walk E a b v w ∧ L ≤ cd G a w) ≤
      (tail G L + Fintype.card V * D) * D := by
  rw [regroup _ byLeftOrder]
  apply heavy_sum G L D hD _ (fun _ w => w)
  intro a w v b h
  change Walk E a b v w ∧ L ≤ cd G a w at h
  exact ⟨h.2, mem_inter.mpr ⟨in_hood.mpr (he _ _ h.1.1), in_hood.mpr (he _ _ h.1.2.1)⟩,
    in_hood.mpr (he _ _ h.1.2.2)⟩

lemma high_right (G : SimpleGraph V) (L D : ℕ) (hD : ∀ x, (hood G x).card ≤ D)
    (E : V → V → Prop) (he : ∀ x y, E x y → G.Adj x y) :
    mass (fun a b v w => Walk E a b v w ∧ L ≤ cd G v b) ≤
      (tail G L + Fintype.card V * D) * D := by
  rw [regroup _ byRightOrder]
  apply heavy_sum G L D hD _ (fun v _ => v)
  intro v b w a h
  change Walk E a b v w ∧ L ≤ cd G v b at h
  exact ⟨h.2, mem_inter.mpr ⟨in_hood.mpr (he _ _ h.1.2.1).symm,
    in_hood.mpr (he _ _ h.1.2.2).symm⟩, in_hood.mpr (he _ _ h.1.1).symm⟩

end HTTrain713.Links
