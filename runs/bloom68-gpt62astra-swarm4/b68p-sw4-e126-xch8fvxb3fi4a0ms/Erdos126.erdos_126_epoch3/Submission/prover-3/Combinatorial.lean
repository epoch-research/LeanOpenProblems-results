import Submission.Height

/-! # Cardinal bound via signed prime weights

A large height edge has a large sum-collision weight at some prime (discounting the
unavoidable depth one at the prime two). A block of high weight neighbors yields a
difference-collision excess throughout the block, bounded by the signed-kernel estimate.
Applying this observation at a pair of diameter endpoints covers the entire set.
-/

namespace E126

private theorem nonneg_lam (p a b : ℕ) : 0 ≤ lam p a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

private theorem nonneg_del (p a b : ℕ) : 0 ≤ del p a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

private theorem E_flip (a b : ℕ) : E a b = E b a := by
  simp only [E, Nat.gcd_comm, add_comm (a:ℝ) (b:ℝ)]

section
variable
  (hkern : ∀ (B : Finset ℕ) {p : ℕ}, p.Prime → (∀ x ∈ B, x ≠ 0) → ∀ {H : ℝ},
    0 ≤ H → (∀ x ∈ B, ∀ y ∈ B, x ≠ y → lam p x y ≤ H ∧ del p x y ≤ H) →
    -(B.card : ℝ)*H ≤ ∑ z ∈ B.offDiag, (del p z.1 z.2 - lam p z.1 z.2))
  (hgap : ∀ {p x y z : ℕ}, p.Prime → x ≠ 0 → y ≠ 0 → z ≠ 0 → y ≠ z → ∀ {t : ℝ},
    0 < t → t ≤ lam p x y - (if p = 2 then Real.log 2 else 0) →
      t ≤ lam p x z - (if p = 2 then Real.log 2 else 0) → t ≤ del p y z - lam p y z)

include hkern hgap in
private theorem cluster_card_le {A S B : Finset ℕ} (hA : ∀ x ∈ A, x ≠ 0)
    (hS : ∀ p ∈ S, Nat.Prime p) (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S)
    {H : ℝ} (hH : 0 < H) (hdiam : ∀ x ∈ A, ∀ y ∈ A, E x y ≤ H)
    {p x : ℕ} (hp : p ∈ S) (hx : x ≠ 0) (hBA : B ⊆ A)
    (hB : ∀ y ∈ B, H / (4*(S.card+1)) ≤ lam p x y - (if p = 2 then Real.log 2 else 0)) :
    B.card ≤ 1 + 4*(S.card+1)^2 := by
  classical
  let m : ℝ := B.card
  let s : ℝ := S.card
  let t : ℝ := H / (4*(s+1))
  let V (q : ℕ) := ∑ z ∈ B.offDiag, (del q z.1 z.2 - lam q z.1 z.2)
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hs' : 0 < 4*(s+1) := by linarith
  have ht : 0 < t := div_pos hH hs'
  have hsum : (∑ q ∈ S, V q) ≤ 0 := by
    unfold V
    rw [Finset.sum_comm]
    refine Finset.sum_nonpos fun z hz ↦ ?_
    obtain ⟨hy,hz,hne⟩ := Finset.mem_offDiag.mp hz
    rw [Finset.sum_sub_distrib, sum_lam (hA _ (hBA hy)) (hA _ (hBA hz)) S (hs _ (hBA hy) _ (hBA hz) hne)]
    exact sub_nonpos.mpr (sum_del_le (hA _ (hBA hy)) (hA _ (hBA hz)) hne S)
  have hv (q : ℕ) (hq : q ∈ S) : -m*H ≤ V q := by
    refine hkern B (hS _ hq) (fun a ha ↦ hA _ (hBA ha)) hH.le ?_
    intro y hy z hz hyz
    have hyA := hBA hy
    have hzA := hBA hz
    have hl := sum_lam (hA _ hyA) (hA _ hzA) S (hs _ hyA _ hzA hyz)
    have hd := sum_del_le (hA _ hyA) (hA _ hzA) hyz S
    exact ⟨(Finset.single_le_sum (fun q _ ↦ nonneg_lam q y z) hq).trans (hl.le.trans (hdiam _ hyA _ hzA)),
           (Finset.single_le_sum (fun q _ ↦ nonneg_del q y z) hq).trans (hd.trans (hdiam _ hyA _ hzA))⟩
  have hrest : -m*H*s ≤ ∑ q ∈ S.erase p, V q := by
    have hsc : ((S.erase p).card : ℝ) ≤ s := by dsimp [s]; exact_mod_cast Finset.card_erase_le
    calc
      _ ≤ -m*H*((S.erase p).card : ℝ) :=
        mul_le_mul_of_nonpos_left hsc (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Nat.cast_nonneg _)) hH.le)
      _ = ∑ _q ∈ S.erase p, -m*H := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun q hq ↦ hv q (Finset.mem_of_mem_erase hq)
  have hvp : V p ≤ m*H*s := by
    linarith [Finset.sum_erase_add S V hp]
  by_cases hm₀ : B.card = 0
  · simp [hm₀]
  have hm1 : 1 ≤ B.card := by omega
  have hmpos : 0 < m := by dsimp [m]; exact_mod_cast Nat.zero_lt_of_ne_zero hm₀
  have hc : (B.offDiag.card : ℝ) = m*(m-1) := by
    have : B.card ≤ B.card*B.card := by simpa using Nat.mul_le_mul_left B.card hm1
    rw [Finset.offDiag_card, Nat.cast_sub this, Nat.cast_mul]
    dsimp [m]
    ring
  have hlarge : m*(m-1)*t ≤ V p := by
    rw [← hc]
    calc
      _ = ∑ _z ∈ B.offDiag, t := by simp
      _ ≤ _ := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        obtain ⟨hy,hz,hne⟩ := Finset.mem_offDiag.mp hz
        exact hgap (hS _ hp) hx (hA _ (hBA hy)) (hA _ (hBA hz)) hne ht (hB _ hy) (hB _ hz)
  have hprod : m*(m-1)*H ≤ m*H*s*(4*(s+1)) := (div_le_iff₀ hs').mp
    (by rw [mul_div_assoc]; exact hlarge.trans hvp)
  have hmle : m-1 ≤ s*(4*(s+1)) := (mul_le_mul_iff_right₀ (mul_pos hmpos hH)).mp (by
    nlinarith only [hprod])
  have : m ≤ 1 + 4*(s+1)^2 := by nlinarith
  dsimp [m,s] at this
  exact_mod_cast this

include hkern hgap in
/-- The global packing bound, using just the two local statements supplied as arguments. -/
theorem main_bound_of_local (A S : Finset ℕ) (hA : ∀ x ∈ A, x ≠ 0) (hS : ∀ p ∈ S, Nat.Prime p)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S) :
    A.card ≤ 1024 + 10*(S.card+1)^3 := by
  classical
  by_cases hsmall : ∀ x ∈ A, ∀ y ∈ A, E x y ≤ 4*Real.log 2
  · exact (small_E_card A hA hsmall).trans (Nat.le_add_right _ _)
  push Not at hsmall
  obtain ⟨u, hu, v, hv, huv⟩ := hsmall
  obtain ⟨⟨x,z⟩, hxz, hmax⟩ := (A ×ˢ A).exists_max_image (fun ab ↦ E ab.1 ab.2)
    ⟨(u,v), Finset.mem_product.mpr ⟨hu,hv⟩⟩
  obtain ⟨hx,hz⟩ := Finset.mem_product.mp hxz
  set H := E x z with hHeq
  have hdiam (y : ℕ) (hy : y ∈ A) (w : ℕ) (hw : w ∈ A) : E y w ≤ H :=
    hmax (y,w) (Finset.mem_product.mpr ⟨hy,hw⟩)
  have hHbig := lt_of_lt_of_le huv (hdiam _ hu _ hv)
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH : 0 < H := by linarith
  let s : ℝ := S.card
  let t : ℝ := H/(4*(s+1))
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have ht' : 0 < (4*(s+1)) := by linarith
  have ht : 0 < t := div_pos hH ht'
  have htt : 4 * (s+1) * t = H := mul_div_cancel₀ _ ht'.ne'
  let B (w p : ℕ) := A.filter fun y ↦ t ≤ lam p w y - (if p = 2 then Real.log 2 else 0)
  have hcluster (w : ℕ) (hw : w ∈ A) (p : ℕ) (hp : p ∈ S) :
      (B w p).card ≤ 1 + 4*(S.card+1)^2 :=
    cluster_card_le hkern hgap hA hS hs hH hdiam hp (hA _ hw) (Finset.filter_subset _ _)
      (fun y hy ↦ (Finset.mem_filter.mp hy).2)
  have hcover (w : ℕ) (hw : w ∈ A) (y : ℕ) (hy : y ∈ A) (hwy : w ≠ y)
      (hfar : H/2 ≤ E w y) : y ∈ S.biUnion (B w) := by
    by_contra hnot
    have hlow (p : ℕ) (hp : p ∈ S) : lam p w y ≤ t + (if p = 2 then Real.log 2 else 0) := by
      have hnp : y ∉ B w p := fun hy' ↦ hnot (Finset.mem_biUnion.mpr ⟨p,hp,hy'⟩)
      simp only [B, Finset.mem_filter, hy, true_and, not_le] at hnp
      linarith
    have hsum := Finset.sum_le_sum hlow
    rw [sum_lam (hA _ hw) (hA _ hy) S (hs _ hw _ hy hwy), Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq'] at hsum
    change E w y ≤ s*t + (if 2 ∈ S then Real.log 2 else 0) at hsum
    split_ifs at hsum <;> nlinarith only [hsum, ht, htt, hHbig, hfar, hL]
  have hunion : A ⊆ ({x,z} ∪ S.biUnion (B x)) ∪ S.biUnion (B z) := by
    intro y hy
    by_cases hx' : x = y
    · simp [hx']
    by_cases hz' : z = y
    · simp [hz']
    have htri := E_triangle (hA _ hx) (hA _ hy) (hA _ hz)
    rw [← hHeq, E_flip y z] at htri
    rcases le_or_gt (H/2) (E x y) with hfar | hnear
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hcover _ hx _ hy hx' hfar))
    · exact Finset.mem_union_right _ (hcover _ hz _ hy hz' (by linarith))
  have hcard (w : ℕ) (hw : w ∈ A) : (S.biUnion (B w)).card ≤ S.card*(1+4*(S.card+1)^2) := by
    apply Finset.card_biUnion_le.trans
    exact (Finset.sum_le_sum (hcluster w hw)).trans_eq (by simp)
  have h2 : ({x,z} : Finset ℕ).card ≤ 2 := by
    by_cases hxz : x = z <;> simp [hxz]
  calc
    A.card ≤ (({x,z} ∪ S.biUnion (B x)) ∪ S.biUnion (B z)).card := Finset.card_le_card hunion
    _ ≤ (({x,z} : Finset ℕ).card + (S.biUnion (B x)).card) + (S.biUnion (B z)).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ 2 + S.card*(1+4*(S.card+1)^2) + S.card*(1+4*(S.card+1)^2) := by
      gcongr <;> first | exact h2 | exact hcard _ hx | exact hcard _ hz
    _ ≤ _ := by nlinarith
end

end E126
