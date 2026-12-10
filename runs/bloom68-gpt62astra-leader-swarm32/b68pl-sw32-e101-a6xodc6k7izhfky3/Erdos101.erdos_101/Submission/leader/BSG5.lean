import FormalConjecturesUtil

/-! Graph Balog–Szemerédi lemma, with constants arranged to avoid rounding. -/

namespace Erdos101.BSG

open Finset
open scoped Finset Pointwise BigOperators

private lemma swap_count {α β : Type*} (s : Finset α) (t : Finset β)
    (R : α → β → Prop) [DecidableRel R] :
    (∑ i ∈ s, (t.filter (R i)).card) = ∑ j ∈ t, (s.filter fun i => R i j).card := by
  simp_rw [Finset.card_filter]; exact Finset.sum_comm

private lemma prod_count {α β : Type*} (s : Finset α) (t : Finset β)
    (R : α × β → Prop) [DecidablePred R] :
    ((s ×ˢ t).filter R).card = ∑ i ∈ s, (t.filter fun j => R (i,j)).card := by
  simp_rw [Finset.card_filter]; rw [Finset.sum_product]

/-- Total multiplicity of any set of differences is at most the total number of pairs. -/
private lemma diff_total {G : Type*} [AddCommGroup G] [DecidableEq G] (X D : Finset G) :
    ∑ d ∈ D, ((X ×ˢ X).filter fun xy => xy.1 - xy.2 = d).card ≤ X.card^2 := by
  rw [Finset.sum_card_fiberwise_eq_card_filter (X ×ˢ X) D (fun xy => xy.1 - xy.2)]
  exact (card_filter_le _ _).trans (by simp [sq])

set_option maxHeartbeats 1000000 in
/-- If many pairs have sum in a small target, the first vertex set has a large subset
of small doubling. No regularity or positivity of the elements is required. -/
theorem subset_small_doubling {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n K : ℕ} (hn : 0 < n) (hK : 0 < K) (A B T : Finset G)
    (hA : A.card ≤ n) (hB : B.card ≤ n) (hT : T.card ≤ n)
    (hd : n^2 ≤ K * ((A ×ˢ B).filter fun ab => ab.1 + ab.2 ∈ T).card) :
    ∃ W ⊆ A, n ≤ (4*K)*W.card ∧
      (W+W).card ≤ ((4*K)^2 * (64*K^2)^2)^2 * W.card := by
  classical
  let N := fun (b : G) => A.filter fun a => a+b ∈ T
  let Co := fun (x : G × G) => B.filter fun b => x.1+b ∈ T ∧ x.2+b ∈ T
  let P := 64*K^2
  let Bad := fun x : G × G => P*(Co x).card < n
  let F := (A ×ˢ A).filter Bad
  let F_at := fun b : G => F.filter fun x => x.1+b ∈ T ∧ x.2+b ∈ T
  have hPN : 0 < P := by dsimp [P]; positivity
  have hsum_deg : n^2 ≤ K * ∑ b ∈ B, (N b).card := by
    simpa [N, ← swap_count A B (fun a b => a+b ∈ T), ← prod_count A B (fun ab => ab.1+ab.2 ∈ T)] using hd
  have hsum_bad : P * ∑ b ∈ B, (F_at b).card ≤ n^3 := calc
    _ = ∑ x ∈ F, P * (Co x).card := by rw [← mul_sum, ← swap_count F B]
    _ ≤ ∑ _x ∈ F, n := sum_le_sum fun x hx => le_of_lt (mem_filter.mp hx).2
    _ ≤ n^3 := by
      have hf : F.card ≤ n*n := (card_filter_le _ _).trans (by simpa using Nat.mul_le_mul hA hA)
      simp; nlinarith [Nat.mul_le_mul_right n hf]
  have hBn : B.Nonempty := by
    by_contra! h
    simp_all
  have hmidd : ∑ b ∈ B, (n^2 + P*(F_at b).card) ≤ ∑ b ∈ B, (2*K*n*(N b).card) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]; simp only [sum_const, smul_eq_mul]
    nlinarith [Nat.mul_le_mul_right (n^2) hB, Nat.mul_le_mul_left (2*n) hsum_deg]
  obtain ⟨b,hb,hb'⟩ := exists_le_of_sum_le hBn hmidd
  let U := N b
  have hU : n ≤ 2*K*U.card := by
    apply Nat.le_of_mul_le_mul_right ?_ hn
    change _ ≤ (2*K*(N b).card)*n
    nlinarith
  have hUpos : U.Nonempty := card_pos.mp (by by_contra! h; simp_all)
  let BadN := fun (a : G) => U.filter fun x => Bad (a,x)
  have hSumBadN : ∑ a ∈ U, (BadN a).card = (F_at b).card := by
    change (∑ a ∈ U, (U.filter fun x => Bad (a,x)).card) = _
    rw [←prod_count U U Bad]
    congr 1; ext x
    simp only [U,N,F_at,F, mem_filter, mem_product]; tauto
  have hPrune : 16 * ∑ a ∈ U, (BadN a).card ≤ U.card^2 := by
    rw [hSumBadN]
    apply Nat.le_of_mul_le_mul_left ?_ (show 0 < 4*K^2 by positivity)
    calc
      _ = P*(F_at b).card := by dsimp [P]; ring
      _ ≤ 2*K*n*U.card := by change _ ≤ 2*K*n*(N b).card; omega
      _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (2*K*U.card) hU]
  let W := U.filter fun a => 4*(BadN a).card ≤ U.card
  have hsmall : U.card ≤ 2*W.card := by
    let H := U \ W
    have hc : H.card + W.card = U.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have hH : H.card * U.card ≤ 4* ∑ a ∈ U, (BadN a).card := calc
      _ = ∑ _a ∈ H, U.card := by simp
      _ ≤ ∑ a ∈ H, 4*(BadN a).card := by
        apply sum_le_sum; intro a ha
        have h := mem_sdiff.mp ha
        simpa [W, h.1] using le_of_lt (lt_of_not_ge (fun hh => h.2 (mem_filter.mpr ⟨h.1,hh⟩)))
      _ ≤ _ := by rw [←mul_sum]; gcongr; exact sdiff_subset
    by_contra! h
    have hp := hUpos.card_pos
    nlinarith [Nat.mul_lt_mul_of_pos_right (show 2*W.card < U.card from h) hp,
      congrArg (· * U.card) hc]
  have hsize : n ≤ (4*K)*W.card := by nlinarith [Nat.mul_le_mul_left (2*K) hsmall]
  let diffa := fun (X : Finset G) (d : G) => (X ×ˢ X).filter fun xy => xy.1-xy.2=d
  let D := (T-T).filter fun d => n ≤ P*(diffa T d).card
  have hDsize : D.card ≤ P*n := by
    apply Nat.le_of_mul_le_mul_right ?_ hn
    calc
      _ = ∑ _d ∈ D, n := by simp
      _ ≤ ∑ d ∈ D, P*(diffa T d).card := sum_le_sum fun _ hd => (mem_filter.mp hd).2
      _ ≤ _ := by rw [←mul_sum]; nlinarith [Nat.mul_le_mul_left P ((diff_total T D).trans (Nat.pow_le_pow_left hT 2))]
  have hDmem (a v : G) (hgood : ¬Bad (a,v)) : a-v ∈ D := by
    have hco : n ≤ P*(Co (a,v)).card := le_of_not_gt hgood
    have hcc : (Co (a,v)).card ≤ (diffa T (a-v)).card := by
      refine card_le_card_of_injOn (fun r : G => (a+r,v+r)) ?_ ?_
      · intro r hr
        have hh := (mem_filter.mp hr).2
        exact mem_filter.mpr ⟨mem_product.mpr hh, by dsimp; abel⟩
      · intro r hr s hs he
        exact add_left_cancel (congrArg Prod.fst he)
    have hne : (Co (a,v)).Nonempty := card_pos.mp <| by by_contra! hh; simp_all
    obtain ⟨r, hr⟩ := hne
    have hh := (mem_filter.mp hr).2
    exact mem_filter.mpr ⟨mem_sub.mpr ⟨a+r,hh.1,v+r,hh.2,by abel⟩, hco.trans (Nat.mul_le_mul_left _ hcc)⟩
  have hDiffBig (d : G) (hd : d ∈ W-W) : n ≤ (4*K)*(diffa D d).card := by
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hd
    let X := U \ (BadN u ∪ BadN v)
    have hxSize : U.card ≤ 2*X.card := by
      have h1 : U.card ≤ X.card + (BadN u ∪ BadN v).card := card_le_card_sdiff_add_card
      have h2 := card_union_le (BadN u) (BadN v)
      have h3 := (mem_filter.mp hu).2
      have h4 := (mem_filter.mp hv).2
      omega
    have hrep : X.card ≤ (diffa D (u-v)).card := by
      refine card_le_card_of_injOn (fun w : G => (u-w,v-w)) ?_ ?_
      · intro w hw
        obtain ⟨hwU,hw'⟩ := mem_sdiff.mp hw
        have hwgood (a : G) (hh : w ∉ BadN a) : ¬Bad (a,w) := fun ha => hh (mem_filter.mpr ⟨hwU,ha⟩)
        obtain ⟨hw1,hw2⟩ := not_or.mp (mt mem_union.mpr hw')
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hDmem _ _ (hwgood _ hw1), hDmem _ _ (hwgood _ hw2)⟩, by dsimp; abel⟩
      · intro r hr s hs he
        exact sub_right_inj.mp (congrArg Prod.fst he)
    nlinarith [Nat.mul_le_mul_left (2*K) hxSize, Nat.mul_le_mul_left (4*K) hrep]
  have hDiffLe : (W-W).card ≤ (4*K)*P^2*n := by
    apply Nat.le_of_mul_le_mul_right ?_ hn
    calc
      _ = ∑ _d ∈ W-W, n := by simp
      _ ≤ ∑ d ∈ W-W, (4*K)*(diffa D d).card := sum_le_sum hDiffBig
      _ ≤ _ := by
        rw [←mul_sum]; nlinarith [Nat.mul_le_mul_left (4*K) ((diff_total D (W-W)).trans (Nat.pow_le_pow_left hDsize 2))]
  have hDiffFin : (W-W).card ≤ ((4*K)^2*P^2)*W.card := by
    nlinarith [Nat.mul_le_mul_left ((4*K)*P^2) hsize]
  have hR := ruzsa_triangle_inequality_add_sub_sub W W W
  refine ⟨W, (filter_subset _ _).trans (filter_subset _ _), hsize, ?_⟩
  apply Nat.le_of_mul_le_mul_right ?_ (show 0 < W.card by by_contra! h; simp_all)
  change (W+W).card * W.card ≤ (((4*K)^2 * P^2)^2 * W.card) * W.card
  nlinarith [Nat.mul_le_mul hDiffFin hDiffFin]

end Erdos101.BSG