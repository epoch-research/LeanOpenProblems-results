import Submission.Basic

/-! Dependent random choice without probabilities: the sample space is the
finite square `T ×ˢ T`, and we sum the number of surviving vertices and bad
ordered pairs over that square. -/
namespace EG.ClusterFindAux

/-- Indices for which both samples landed in the specified set. -/
private def hits {ι : Type*} (I : Finset ι) (f : ι → VS) (p : Edge) : Finset ι :=
  I.filter (fun i => p.1 ∈ f i ∧ p.2 ∈ f i)

private lemma sum_hits {ι : Type*} (I : Finset ι) (f : ι → VS) (T : VS)
    (hsub : ∀ i ∈ I, f i ⊆ T) :
    ∑ p ∈ T ×ˢ T, (hits I f p).card = ∑ i ∈ I, (f i).card ^ 2 := by
  calc
    _ = ∑ i ∈ I, ((T ×ˢ T).filter (fun p => p.1 ∈ f i ∧ p.2 ∈ f i)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun (p : Edge) i => p.1 ∈ f i ∧ p.2 ∈ f i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have heq : (T ×ˢ T).filter (fun p => p.1 ∈ f i ∧ p.2 ∈ f i) = f i ×ˢ f i := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨And.right, fun h => ⟨⟨hsub i hi h.1, hsub i hi h.2⟩, h⟩⟩
      rw [heq, Finset.card_product, pow_two]

/-- A sample large enough even after deleting one endpoint of every surviving
bad ordered pair. The strict budget inequality is the unnormalized average. -/
private lemma extract {R T : VS} (f : ℕ → VS) {s k : ℕ} (hf : ∀ x ∈ R, f x ⊆ T)
    (hbudget : T.card^2 * s + R.card^2 * k^2 < ∑ x ∈ R, (f x).card^2) :
    ∃ C : VS, C ⊆ R ∧ s ≤ C.card ∧ ∀ x ∈ C, ∀ y ∈ C, k ≤ (f x ∩ f y).card := by
  let common (e : Edge) := f e.1 ∩ f e.2
  let bad := (R ×ˢ R).filter (fun e => (common e).card < k)
  have hbsub {e : Edge} (he : e ∈ bad) : common e ⊆ T :=
    Finset.inter_subset_left.trans (hf _ (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1)
  have hbad : ∑ p ∈ T ×ˢ T, (hits bad common p).card ≤ R.card^2 * k^2 := by
    rw [sum_hits bad common T (fun _ => hbsub)]
    calc
      _ ≤ ∑ _e ∈ bad, k^2 := Finset.sum_le_sum fun e he =>
        Nat.pow_le_pow_left (Finset.mem_filter.mp he).2.le _
      _ = bad.card * k^2 := by simp
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_product, pow_two])
  have havg : ∃ p ∈ T ×ˢ T, s + (hits bad common p).card ≤ (hits R f p).card := by
    by_contra! h
    have hle := Finset.sum_le_sum (fun p hp => (h p hp).le)
    rw [sum_hits R f T hf, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.card_product, ← pow_two] at hle
    omega
  obtain ⟨p, _, hp⟩ := havg
  let D := (hits bad common p).image Prod.fst
  refine ⟨hits R f p \ D, Finset.sdiff_subset.trans (Finset.filter_subset _ _), ?_, ?_⟩
  · have hdel : D.card ≤ (hits bad common p).card := Finset.card_image_le
    have hrem := Finset.card_le_card_sdiff_add_card (s := hits R f p) (t := D)
    omega
  · intro x hx y hy
    by_contra! hxy
    have hx' := (Finset.mem_sdiff.mp hx).1
    have hy' := (Finset.mem_sdiff.mp hy).1
    have hb : (x,y) ∈ hits bad common p := by
      simp only [hits, bad, common, Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at hx' hy' ⊢
      exact ⟨⟨⟨hx'.1, hy'.1⟩, hxy⟩, ⟨hx'.2.1, hy'.2.1⟩, hx'.2.2, hy'.2.2⟩
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image_of_mem Prod.fst hb)

set_option exponentiation.threshold 300 in
/-- The squared degrees dominate the costs of `q^92` retained vertices and of
all pairs with fewer than `4*q^40+40` common neighbours. -/
lemma oneCluster {R T : VS} {q : ℕ} (f : ℕ → VS) (hq : 2^120 ≤ q)
    (hR : q^100 ≤ 8 * R.card) (hR' : R.card ≤ q^101) (hT : T.card ≤ 3*q^101)
    (hf : ∀ x ∈ R, f x ⊆ T) (hd : ∀ x ∈ R, q^98 ≤ 2 * (f x).card) :
    ∃ C : VS, C ⊆ R ∧ q^92 ≤ C.card ∧
      ∀ x ∈ C, ∀ y ∈ C, 4*q^40+40 ≤ (f x ∩ f y).card := by
  apply extract f hf
  have hqpos : 0 < q := by omega
  have hk : 4*q^40+40 ≤ q^41 := by
    calc
      _ ≤ 44*q^40 := by have := Nat.one_le_pow 40 q hqpos; omega
      _ ≤ q*q^40 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hkeep : T.card^2*q^92 ≤ 9*q^294 := by
    calc
      _ ≤ (3*q^101)^2*q^92 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hT 2)
      _ = _ := by ring
  have hpair : R.card^2*(4*q^40+40)^2 ≤ q^294 := by
    calc
      _ ≤ (q^101)^2*(q^41)^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hR' _) (Nat.pow_le_pow_left hk _)
      _ = q^284 := by rw [← pow_mul, ← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (n := q) hqpos (by decide : 284 ≤ 294)
  have hcost : 32 * (T.card^2*q^92 + R.card^2*(4*q^40+40)^2) < q^296 := by
    calc
      _ ≤ 320*q^294 := by omega
      _ < q*q^294 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hqpos _)
      _ = q^295 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (n := q) hqpos (by decide : 295 ≤ 296)
  have hcount : q^296 ≤ 8 * (R.card*q^196) := by
    calc
      _ = q^100*q^196 := by ring
      _ ≤ (8*R.card)*q^196 := Nat.mul_le_mul_right _ hR
      _ = _ := by ring
  have hsum : R.card*q^196 ≤ 4 * ∑ x ∈ R, (f x).card^2 := by
    calc
      _ = ∑ _x ∈ R, q^196 := by simp
      _ ≤ ∑ x ∈ R, 4*(f x).card^2 := by
        apply Finset.sum_le_sum
        intro x hx
        calc
          _ = (q^98)^2 := by ring
          _ ≤ (2 * (f x).card)^2 := Nat.pow_le_pow_left (hd x hx) 2
          _ = _ := by ring
      _ = _ := (Finset.mul_sum ..).symm
  omega

end EG.ClusterFindAux
