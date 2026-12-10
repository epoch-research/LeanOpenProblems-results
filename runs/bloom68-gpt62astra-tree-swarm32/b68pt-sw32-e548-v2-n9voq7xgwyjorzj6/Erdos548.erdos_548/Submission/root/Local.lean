import FormalConjecturesUtil

/-!
# Coupling two one-step weights

A vector of possible extensions at a history has a spare slot: its total
plus any one of its entries is bounded by the weight of the history. Two
such vectors admit a subcoupling with distinct new labels. Slack at least
each entry is retained in every row and column, and the global loss of mass
is at most the sum of the two initial losses.
-/

namespace Erdos548

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform weight on a set together with one empty slot. -/
def slackUnif (s : Finset V) (i : V) : ℚ := if i ∈ s then 1 / (s.card + 1) else 0

/-- A simultaneous extension of two one-step weights satisfying the needed
pointwise caps and global lower bound. -/
structure SlackCoupling (r c : V → ℚ) (m : ℚ) where
  J : V → V → ℚ
  nonneg : ∀ i j, 0 ≤ J i j
  offdiag : ∀ i, J i i = 0
  row_cap : ∀ i j, (∑ k, J i k) + J i j ≤ r i
  col_cap : ∀ i j, (∑ k, J k j) + J i j ≤ c j
  mass : (∑ i, r i) + (∑ j, c j) - m ≤ ∑ i, ∑ j, J i j

/-- Every capped weight is a mixture of the uniform weights with a spare slot. -/
theorem rowMix (m : ℚ) (hm : 0 ≤ m)
    (r : V → ℚ) (hr0 : ∀ v, 0 ≤ r v) (hr : ∀ v, (∑ w, r w) + r v ≤ m) :
    ∃ l : Finset V → ℚ, (∀ s, 0 ≤ l s) ∧ (∑ s, l s) = m ∧
      ∀ v, r v = ∑ s, l s * slackUnif s v := by
  classical
  generalize hn : (univ.filter fun v => 0 < r v).card = n
  induction n using Nat.strong_induction_on generalizing m r with
  | h n ih =>
    let s := univ.filter fun v => 0 < r v
    have hs (v) : v ∈ s ↔ 0 < r v := by simp [s]
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx, hmin⟩ := s.exists_min_image r hne
      let u := fun v ↦ if v ∈ s then r x else 0
      let q := fun v ↦ r v - u v
      let b : ℚ := (s.card + 1) * r x
      have hq0 (v) : 0 ≤ q v := by
        by_cases hv : v ∈ s
        · simpa [q, u, hv] using hmin v hv
        · simpa [q, u, hv] using hr0 v
      have hu : (∑ v, u v) = (s.card : ℚ) * r x := by
        simp [u, sum_ite_mem, nsmul_eq_mul]
      have hq : (∑ v, q v) = (∑ v, r v) - s.card * r x := by
        simp [q, Finset.sum_sub_distrib, hu]
      have hb : 0 ≤ b := mul_nonneg (by positivity) (hr0 _)
      have hle (v) : (∑ w, q w) + q v ≤ m - b := by
        by_cases hv : v ∈ s
        · simp only [hq, q, u, if_pos hv, b]
          nlinarith [hr v]
        · have hz : r v = 0 := le_antisymm (le_of_not_gt ((hs v).not.mp hv)) (hr0 v)
          simp only [hq, q, u, if_neg hv, hz, b]
          nlinarith [hr x]
      have hn' : (univ.filter fun v => 0 < q v).card < n := by
        rw [← hn]
        apply card_lt_card
        apply (ssubset_iff_of_subset (show (univ.filter fun v => 0 < q v) ⊆ s from ?_)).2
        · refine ⟨x, hx, ?_⟩
          simp [q, u, hx]
        · intro v hv
          by_contra! hvs
          have hvzero : r v = 0 := le_antisymm (le_of_not_gt ((hs v).not.mp hvs)) (hr0 v)
          simp [q, u, hvs, hvzero] at hv
      obtain ⟨l, hl, hlm, hlq⟩ := ih _ hn' (m - b)
        (le_trans (add_nonneg (sum_nonneg fun i _ ↦ hq0 i) (hq0 x)) (hle x)) q hq0 hle rfl
      refine ⟨fun t ↦ l t + if t = s then b else 0, fun t ↦ add_nonneg (hl t) (by positivity),
        ?_, ?_⟩
      · simp [Finset.sum_add_distrib, hlm]
      · intro v
        simp_rw [add_mul, Finset.sum_add_distrib, ← hlq, ite_mul, zero_mul]
        suffices h : b * slackUnif s v = u v by simp [h, q]
        by_cases hv : v ∈ s
        · have hsc : (s.card : ℚ) + 1 ≠ 0 := by positivity
          simp [b, slackUnif, u, hv, hsc, mul_comm]
        · simp [slackUnif, hv, u]
    · have hrz (v) : r v = 0 := by
        have hn := hne ∘ (fun hv : v ∈ s ↦ show s.Nonempty from ⟨v, hv⟩)
        exact le_antisymm (le_of_not_gt <| (hs v).not.mp hn) (hr0 v)
      refine ⟨fun t ↦ if t = ∅ then m else 0, fun t ↦ by positivity, by simp, fun v ↦ ?_⟩
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true]
      simp [hrz, slackUnif]

private def rectRaw (a b : Finset V) (i j : V) : ℚ :=
  (if i ∈ a then if j ∈ b.erase i then 1 else 0 else 0) +
  (if i ∈ a ∩ b then if j ∈ (a ∩ b).erase i then (1:ℚ)/(a ∩ b).card else 0 else 0)

omit [Fintype V] in
private theorem rect_symm (a b : Finset V) (i j : V) :
    rectRaw a b i j = rectRaw b a j i := by
  by_cases h : i = j
  · subst j; simp [rectRaw]
  · simp only [rectRaw, mem_inter, mem_erase, inter_comm b a]
    split_ifs <;> tauto

private theorem rect_row (a b : Finset V) (i : V) :
    (∑ j, rectRaw a b i j) =
      (if i ∈ a then (b.card : ℚ) else 0) - (if i ∈ a ∩ b then (1 : ℚ)/(a ∩ b).card else 0) := by
  have hind (s : Finset V) (q : ℚ) : (∑ j, if j ∈ s then q else 0) = s.card * q := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  by_cases hia : i ∈ a
  · by_cases hib : i ∈ b
    · have hic : i ∈ a ∩ b := mem_inter.mpr ⟨hia,hib⟩
      simp only [rectRaw, if_pos hia, if_pos hic, sum_add_distrib, hind, mul_one]
      have h : (0 : ℚ) < (a ∩ b).card := by exact_mod_cast card_pos.mpr ⟨_,hic⟩
      have hb' : ((b.erase i).card : ℚ) + 1 = b.card := by exact_mod_cast card_erase_add_one hib
      have hc' : (((a ∩ b).erase i).card : ℚ) + 1 = (a∩b).card := by exact_mod_cast card_erase_add_one hic
      field_simp
      nlinarith
    · have hic : i ∉ a∩b := by simp [hib]
      simp [rectRaw,hia,hib,hic,hind]
  · have hic : i ∉ a∩b := by simp [hia]
    simp [rectRaw,hia,hic]

private theorem rect_bound (a b : Finset V) (i j : V) :
    (∑ k, rectRaw a b i k) + rectRaw a b i j ≤
      (if i ∈ a then (b.card : ℚ) + 1 else 0) := by
  rw [rect_row]
  by_cases hi : i ∈ a
  · have h1 : (if j ∈ b.erase i then (1:ℚ) else 0) ≤ 1 := by split <;> norm_num
    have h2 : (if i ∈ a ∩ b then if j ∈ (a ∩ b).erase i then (1:ℚ)/(a∩b).card else 0 else 0) ≤ (if i∈a∩b then (1:ℚ)/(a∩b).card else 0) := by
      split_ifs <;> first | rfl | positivity
    simp only [rectRaw,if_pos hi]
    linarith
  · have hic : i ∉ a∩b := by simp [hi]
    simp [rectRaw,hi,hic]

private theorem rect_total (a b : Finset V) :
    (a.card : ℚ)*b.card - 1 ≤ ∑ i, ∑ j, rectRaw a b i j := by
  simp_rw [rect_row]
  simp only [sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  by_cases h : (a∩b).card = 0
  · simp [h]
  · have h' : ((a∩b).card:ℚ) ≠ 0 := by exact_mod_cast h
    simp [h']

private theorem slackUnif_total (a : Finset V) :
    (∑ i,slackUnif a i) = (a.card : ℚ)/(a.card+1) := by
  simp [slackUnif, sum_ite_mem, nsmul_eq_mul, div_eq_mul_inv]

/-- The uniform cell: restore all but one unit of forbidden diagonal weight by
putting it on distinct pairs in the common part. -/
theorem uniformCell (a b : Finset V) : Nonempty (SlackCoupling (slackUnif a) (slackUnif b) 1) := by
  let D : ℚ := ((a.card : ℚ)+1)*(b.card+1)
  have hA : 0 < (a.card : ℚ)+1 := by positivity
  have hB : 0 < (b.card : ℚ)+1 := by positivity
  have hD : 0 < D := mul_pos hA hB
  refine ⟨⟨fun i j ↦ rectRaw a b i j / D, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j
    apply div_nonneg _ hD.le
    unfold rectRaw
    split_ifs <;> positivity
  · intro i; simp [rectRaw]
  · intro i j
    rw [←sum_div, ←add_div, div_le_iff₀ hD]
    refine (rect_bound a b i j).trans_eq ?_
    by_cases h : i ∈ a
    · simp [slackUnif,h,D,(ne_of_gt hA)]
    · simp [slackUnif,h]
  · intro i j
    simp_rw [rect_symm a b]
    rw [←sum_div, ←add_div, div_le_iff₀ hD]
    refine (rect_bound b a j i).trans_eq ?_
    by_cases h : j ∈ b
    · simp [slackUnif,h,D,(ne_of_gt hB),mul_comm]
    · simp [slackUnif,h]
  · simp_rw [←sum_div]
    rw [le_div_iff₀ hD, slackUnif_total, slackUnif_total]
    apply le_trans _ (rect_total a b)
    dsimp [D]
    field_simp
    ring_nf
    rfl

/-- Coupling two arbitrary weights while losing at most the sum of their
losses of total mass relative to `m`. -/
theorem localSubcoupling {X : Type*} [Fintype X] (m : ℚ) (hm : 0 ≤ m) (r c : X → ℚ)
    (hr0 : ∀ i, 0 ≤ r i) (hc0 : ∀ i, 0 ≤ c i)
    (hr : ∀ i, (∑ j, r j) + r i ≤ m) (hc : ∀ j, (∑ i, c i) + c j ≤ m) :
    ∃ J : X → X → ℚ, (∀ i j, 0 ≤ J i j) ∧ (∀ i, J i i = 0) ∧
    (∀ i j, (∑ k, J i k) + J i j ≤ r i) ∧ (∀ i j, (∑ k, J k j) + J i j ≤ c j) ∧
    (∑ i, r i) + (∑ j, c j) - m ≤ ∑ i, ∑ j, J i j := by
  classical
  by_cases hz : m = 0
  · have aux (p : X → ℚ) (hp0 : ∀ i, 0 ≤ p i) (hp : ∀ i, (∑ j, p j) + p i ≤ m) :
        ∀ i, p i = 0 := by
      intro i
      have hs : 0 ≤ ∑ j, p j := Finset.sum_nonneg fun j _ => hp0 j
      linarith [hp i, hp0 i]
    refine ⟨fun _ _ => 0, ?_⟩
    simp [hz, aux r hr0 hr, aux c hc0 hc]
  have hn : m ≠ 0 := hz
  obtain ⟨l, hl, hlm, hlr⟩ := rowMix m hm r hr0 hr
  obtain ⟨h, hh, hhm, hhc⟩ := rowMix m hm c hc0 hc
  let H (a b : Finset X) := Classical.choice (uniformCell a b)
  let W (a b : Finset X) := l a * h b / m
  have hW (a b) : 0 ≤ W a b := div_nonneg (mul_nonneg (hl a) (hh b)) hm
  have hWr (a) : ∑ b, W a b = l a := by
    dsimp [W]
    rw [← Finset.sum_div, ← Finset.mul_sum, hhm, mul_div_cancel_right₀ _ hn]
  have hWc (b) : ∑ a, W a b = h b := by
    dsimp [W]
    rw [← Finset.sum_div, ← Finset.sum_mul, hlm, mul_comm, mul_div_cancel_right₀ _ hn]
  let M (f : Finset X → Finset X → ℚ) : ℚ := ∑ a, ∑ b, W a b * f a b
  have monoM {f g} (hfg : ∀ a b, f a b ≤ g a b) : M f ≤ M g := by
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hfg a b) (hW a b)
  have addM (f g) : M (fun a b => f a b + g a b) = M f + M g := by
    simp [M, mul_add, Finset.sum_add_distrib]
  have subM (f g) : M (fun a b => f a b - g a b) = M f - M g := by
    simp [M, mul_sub, Finset.sum_sub_distrib]
  have sumM (f : X → Finset X → Finset X → ℚ) :
      M (fun a b => ∑ i, f i a b) = ∑ i, M (f i) := by
    simp only [M, Finset.mul_sum]
    calc ∑ a, ∑ b, ∑ i, W a b * f i a b = ∑ a, ∑ i, ∑ b, W a b * f i a b :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have rowM (i : X) : M (fun a _ => slackUnif a i) = r i := by
    dsimp [M]
    simp only [← Finset.sum_mul, hWr, ← hlr]
  have colM (j : X) : M (fun _ b => slackUnif b j) = c j := by
    dsimp [M]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hWc, ← hhc]
  have oneM : M (fun _ _ => 1) = m := by simp [M, hWr, hlm]
  let J (i j : X) := M (fun a b => (H a b).J i j)
  refine ⟨J, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (hW a b) ((H a b).nonneg i j)
  · intro i
    simp [J, M, SlackCoupling.offdiag]
  · intro i j
    have hh := monoM fun a b => (H a b).row_cap i j
    simpa only [addM, sumM, rowM, J] using hh
  · intro i j
    have hh := monoM fun a b => (H a b).col_cap i j
    simpa only [addM, sumM, colM, J] using hh
  · have hh := monoM fun a b => (H a b).mass
    simpa only [subM, addM, oneM, sumM, rowM, colM, J] using hh

end Erdos548
