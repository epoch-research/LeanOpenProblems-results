import FormalConjecturesUtil

/-! # A coordinate grid from disjoint blocks of distinct vectors

If there are many distinct tagged `b`-tuples, their total set of scalar coordinates
has cardinality greater than a prescribed degree. Applied separately to each block,
this supplies a product grid on which a nonzero polynomial cannot vanish identically. -/

namespace Erdos571.Lower
open Function MvPolynomial

/-- Select one petal and one scalar coordinate of that petal in each block, so that a
nonzero polynomial evaluates nontrivially on the resulting vector. -/
theorem exists_grid_choice {L J B K : Type*} [Finite L] [Fintype J] [Fintype B]
    [CommRing K] [IsDomain K] (Q : MvPolynomial L K) (hQ : Q ≠ 0) (D : ℕ)
    (hD : Q.totalDegree ≤ D) (hmany : 2 * D ^ Fintype.card B < Fintype.card J)
    (v : L × J → Bool × (B → K)) (hv : Injective v) :
    ∃ (u : L → J) (j : L → B), eval (fun l ↦ (v (l, u l)).2 (j l)) Q ≠ 0 := by
  classical
  let S (l : L) := Finset.univ.image (fun p : J × B ↦ (v (l, p.1)).2 p.2)
  have hS (l : L) : D < (S l).card := by
    by_contra! h
    let w (d : J) := ((v (l,d)).1, fun i : B ↦ (⟨(v (l,d)).2 i,
      Finset.mem_image_of_mem _ (Finset.mem_univ (d,i))⟩ : S l))
    have hw : Injective w := by
      intro i j hij
      have hv' : v (l,i) = v (l,j) := Prod.ext (congrArg (fun a : Bool × (B → S l) ↦ a.1) hij)
        (funext fun b ↦ congrArg Subtype.val (congrFun (congrArg Prod.snd hij) b))
      exact congrArg Prod.snd (hv hv')
    have hc := Fintype.card_le_of_injective w hw
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_coe] at hc
    exact (not_lt_of_ge (hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)))) hmany
  have hx : ∃ x : L → K, (∀ l, x l ∈ S l) ∧ eval x Q ≠ 0 := by
    by_contra! hn
    exact hQ (eq_zero_of_eval_zero_at_prod_finset Q S (fun l ↦
      (Q.degreeOf_le_totalDegree l).trans_lt (hD.trans_lt (hS l))) hn)
  obtain ⟨x, hxS, hx⟩ := hx
  choose p hp using fun l ↦ Finset.mem_image.1 (hxS l)
  exact ⟨fun l ↦ (p l).1, fun l ↦ (p l).2, by simpa only [funext fun l ↦ (hp l).2] using hx⟩

/-- Unstructured version for a supply of petals indexed by `I`: choose distinct petals
and one coordinate from each so as to witness nonvanishing. -/
theorem exists_petal_choice {L I B K : Type*} [Fintype L] [Fintype I] [Fintype B]
    [CommRing K] [IsDomain K] (Q : MvPolynomial L K) (hQ : Q ≠ 0) (D : ℕ)
    (hD : Q.totalDegree ≤ D)
    (hmany : Fintype.card L * (2 * D ^ Fintype.card B + 1) ≤ Fintype.card I)
    (tag : I → Bool) (v : I → B → K) (hv : Injective fun i ↦ (tag i, v i)) :
    ∃ (e : L ↪ I) (j : L → B), eval (fun l ↦ v (e l) (j l)) Q ≠ 0 := by
  classical
  let J := Fin (2 * D ^ Fintype.card B + 1)
  have hcard : Fintype.card (L × J) ≤ Fintype.card I := by simpa [J] using hmany
  obtain ⟨f⟩ := Function.Embedding.nonempty_iff_card_le.mpr hcard
  obtain ⟨u, j, hu⟩ := exists_grid_choice (J := J) Q hQ D hD (by simp [J])
    (fun p ↦ (tag (f p), v (f p))) (hv.comp f.injective)
  exact ⟨⟨fun l ↦ f (l, u l), fun i j h ↦ congrArg Prod.fst (f.injective h)⟩, j, hu⟩

end Erdos571.Lower
