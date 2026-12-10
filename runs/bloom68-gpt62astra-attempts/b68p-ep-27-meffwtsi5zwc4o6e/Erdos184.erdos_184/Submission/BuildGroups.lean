import Submission.Stage

/-! Pack compatible groups inside individual bags, then count the uncovered terminals
against the total bag order. Only the terminal sets must be disjoint across bags;
the permitted middles need not be. -/

namespace EG
namespace GroupsProof

variable {S : VS} {E : ES} {q A : ℝ} {W : Window S E q}

/-- Keep the bag in the codegree bound: even the common middles counted here
are in the same bag as the two terminals. -/
private structure BagPack (t : Targets W A) (b : Bag) (F : Finset VS) : Prop where
  dis : (F : Set VS).PairwiseDisjoint id
  group : ∀ G ∈ F, G ⊆ t.X ∩ b.1 ∧ q^800 ≤ (G.card : ℝ) ∧
    ∀ x ∈ G, ∀ y ∈ G, x ≠ y → q^500 ≤ ((b.1 ∩ Lift.common t.reserve t.Z x y).card : ℝ)
  missed : (((t.X ∩ b.1) \ F.biUnion id).card : ℝ) < b.1.card / q^10 ∨ b.1 = ∅

private lemma inter_nb (R : ES) (V Z : VS) (x : ℕ) :
    V ∩ Thin.nb R x Z = Thin.nb R x (Z ∩ V) := by
  ext z; simp only [Thin.nb, Finset.mem_inter, Finset.mem_filter]; tauto

private lemma inter_common (R : ES) (V Z : VS) (x y : ℕ) :
    V ∩ Thin.nb R x Z ∩ Thin.nb R y Z = V ∩ Lift.common R Z x y := by
  ext z; simp only [Thin.nb, Lift.common, Finset.mem_inter, Finset.mem_filter]; tauto

private lemma pack_bag (t : Targets W A) (hq : 2 ≤ q) (b : Bag) (hb : b ∈ W.bags) :
    ∃ F, BagPack t b F := by
  by_cases he : b.1 = ∅
  · exact ⟨∅, by constructor <;> simp [he]⟩
  have h₁ : 1 ≤ q := by linarith only [hq]
  have h₀ := zero_le_one.trans h₁
  have scale (r : ℝ) (n : ℕ) (hr : 1000*r = n) : (q^1000)^r = q^n := by
    rw [← Real.rpow_natCast_mul h₀, Nat.cast_ofNat, hr, Real.rpow_natCast]
  have hd : (2 : ℝ)^100 ≤ q^1000 :=
    (pow_le_pow_left₀ (by norm_num) hq 100).trans (pow_le_pow_right₀ h₁ (by decide))
  have hs : (b.1.card : ℝ) ≤ 2*(q^1000)^(1.02 : ℝ) := by
    rw [scale _ 1020 (by norm_num)]
    exact (Nat.cast_le.mpr (W.div.small b hb)).trans W.order_small
  have hn (x) (hx : x ∈ t.X ∩ b.1) :
      (q^1000)^(0.98 : ℝ) ≤ ((b.1 ∩ Thin.nb t.reserve x t.Z).card : ℝ) := by
    rw [scale _ 980 (by norm_num), inter_nb]
    exact t.neighbors b hb x hx
  obtain ⟨F, dis, groups, left, _⟩ := bag_groups (t.X ∩ b.1) b.1 (fun x ↦ Thin.nb t.reserve x t.Z)
    hd (Finset.nonempty_iff_ne_empty.mpr he) (Finset.card_le_card Finset.inter_subset_right) hs hn
  refine ⟨F, dis, ?_, Or.inl ?_⟩
  · simpa only [scale 0.80 800 (by norm_num), scale 0.50 500 (by norm_num), inter_common] using groups
  · simpa only [scale 0.01 10 (by norm_num)] using left

/-- Two bags containing the same eligible terminal must coincide. The overlap
used by `eligible` counts list positions, including repetitions. -/
private lemma same_bag (t : Targets W A) {x : ℕ} (hx : x ∈ t.X) {b c : Bag}
    (hb : b ∈ W.bags.toFinset) (hc : c ∈ W.bags.toFinset) (hxb : x ∈ b.1) (hxc : x ∈ c.1) : b = c := by
  obtain ⟨hB, hout⟩ := Finset.mem_sdiff.mp (t.eligible hx)
  obtain ⟨_, _, _, unique, _⟩ := W.div.whole_star (W.b_sub hB) (fun h ↦ hout (Finset.mem_union_right _ h))
  exact (unique b (List.mem_toFinset.mp hb) hxb).trans (unique c (List.mem_toFinset.mp hc) hxc).symm

private lemma packs_disjoint (t : Targets W A) (F : Bag → Finset VS)
    (pack : ∀ b ∈ W.bags.toFinset, BagPack t b (F b)) :
    (↑(W.bags.toFinset.biUnion F) : Set VS).PairwiseDisjoint id := by
  intro G hG H hH hne
  obtain ⟨b, hb, hG⟩ := Finset.mem_biUnion.mp hG
  obtain ⟨c, hc, hH⟩ := Finset.mem_biUnion.mp hH
  by_cases he : b = c
  · subst c; exact (pack b hb).dis hG hH hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hxX, hxb⟩ := Finset.mem_inter.mp (((pack b hb).group G hG).1 hx)
  have hxc := (Finset.mem_inter.mp (((pack c hc).group H hH).1 hy)).2
  exact he (same_bag t hxX hb hc hxb hxc)

/-- Summing over distinct bag values costs at most the sum over list positions. -/
private lemma distinct_order_le (bs : List Bag) : ∑ b ∈ bs.toFinset, b.1.card ≤ bagOrder bs := by
  induction bs with
  | nil => simp [bagOrder]
  | cons b bs ih =>
    rw [List.toFinset_cons, bagOrder_cons]
    by_cases hb : b ∈ bs.toFinset
    · rw [Finset.insert_eq_of_mem hb]; exact ih.trans (Nat.le_add_left ..)
    · rw [Finset.sum_insert hb]; exact Nat.add_le_add_left ih _

private lemma packs_missed (t : Targets W A) (hq : 0 ≤ q) (F : Bag → Finset VS)
    (pack : ∀ b ∈ W.bags.toFinset, BagPack t b (F b)) :
    ((t.X \ (W.bags.toFinset.biUnion F).biUnion id).card : ℝ) ≤ 2 * W.T.card / q^10 := by
  let rest (b : Bag) := (t.X ∩ b.1) \ (F b).biUnion id
  have cover : t.X \ (W.bags.toFinset.biUnion F).biUnion id ⊆ W.bags.toFinset.biUnion rest := by
    intro x hx
    obtain ⟨hX, hnot⟩ := Finset.mem_sdiff.mp hx
    have ht := W.b_sub (Finset.mem_sdiff.mp (t.eligible hX)).1
    rw [← W.div.vertex_cover] at ht
    obtain ⟨b, hb, hxb⟩ := mem_bagVerts.mp ht
    have hb' := List.mem_toFinset.mpr hb
    refine Finset.mem_biUnion.mpr ⟨b, hb', Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hX, hxb⟩, ?_⟩⟩
    exact fun h ↦ hnot (Finset.biUnion_subset_biUnion_of_subset_left id (Finset.subset_biUnion_of_mem F hb') h)
  calc
    _ ≤ ∑ b ∈ W.bags.toFinset, ((rest b).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card cover).trans Finset.card_biUnion_le
    _ ≤ ∑ b ∈ W.bags.toFinset, (b.1.card : ℝ) / q^10 := by
      apply Finset.sum_le_sum
      intro b hb
      rcases (pack b hb).missed with h | he
      · exact h.le
      · simp [rest, he]
    _ = (∑ b ∈ W.bags.toFinset, (b.1.card : ℝ)) / q^10 := (Finset.sum_div ..).symm
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast (distinct_order_le W.bags).trans W.sum_small)
      (pow_nonneg hq 10)

/-- At most one quarter of the band is lost during packing, in addition to the
quarter already accounted for when the targets were chosen. -/
private lemma many_of_missed (t : Targets W A) {U : VS} (hq : 1 ≤ q) (hC : 8*bandC ≤ q)
    (hm : ((t.X \ U).card : ℝ) ≤ 2 * W.T.card / q^10) : W.B.card ≤ 2*U.card := by
  have hp := pow_pos (zero_lt_one.trans_le hq) 10
  have hb : 8*(W.T.card : ℝ) ≤ W.B.card*q^10 := calc
    _ ≤ 8*(bandC*W.B.card) := mul_le_mul_of_nonneg_left W.tail (by norm_num)
    _ = W.B.card*(8*bandC) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC.trans (le_self_pow₀ hq (by decide : 10 ≠ 0))) (Nat.cast_nonneg _)
  have hquarter : 4*((t.X \ U).card : ℝ) ≤ W.B.card := by
    apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [(le_div_iff₀ hp).mp hm, hb]
  have hXmiss : 4*(t.X \ U).card ≤ W.B.card := by exact_mod_cast hquarter
  have hBmiss := t.missed
  have hB := Finset.card_le_card_sdiff_add_card (s := W.B) (t := t.X)
  have hX := Finset.card_le_card_sdiff_add_card (s := t.X) (t := U)
  omega

/-- Absorb rounding of `D` and the constants in both lifting requirements. -/
private lemma degree_allowances (hq : 1000 ≤ q) :
    100*((⌈q^260⌉₊ : ℝ) + 1)^2 ≤ q^800 ∧ 10*((⌈q^260⌉₊ : ℝ) + 1) ≤ q^500 := by
  have h₁ : 1 ≤ q := by linarith only [hq]
  have h₀ := zero_le_one.trans h₁
  have hD : (⌈q^260⌉₊ : ℝ) + 1 ≤ 3*q^260 := by
    linarith only [Nat.ceil_lt_add_one (pow_nonneg h₀ 260), one_le_pow₀ h₁ (n := 260)]
  have step {c : ℝ} {i j : ℕ} (hc : c ≤ q) (hij : i+1 ≤ j) : c*q^i ≤ q^j := calc
    _ ≤ q*q^i := mul_le_mul_of_nonneg_right hc (pow_nonneg h₀ _)
    _ = q^(i+1) := (pow_succ' ..).symm
    _ ≤ _ := pow_le_pow_right₀ h₁ hij
  constructor
  · calc
      _ ≤ 100*(3*q^260)^2 := by gcongr
      _ = 900*q^520 := by ring
      _ ≤ _ := step ((by norm_num : (900 : ℝ) ≤ 1000).trans hq) (by decide)
  · calc
      _ ≤ 10*(3*q^260) := mul_le_mul_of_nonneg_left hD (by norm_num)
      _ = 30*q^260 := by ring
      _ ≤ _ := step ((by norm_num : (30 : ℝ) ≤ 1000).trans hq) (by decide)

end GroupsProof

open GroupsProof in
/-- Pack the targets without changing their body, reserve, middles, or cost coefficient. -/
theorem buildGroups : ∃ Q : ℝ, ∀ {S E q A}, Q ≤ q → ∀ (W : Window S E q),
    Targets W A → Nonempty (Grouped W A) := by
  classical
  refine ⟨max 1000 (8*bandC), ?_⟩
  intro S E q A hq W t
  have hq' : 1000 ≤ q := (le_max_left ..).trans hq
  have h₂ : 2 ≤ q := (by norm_num : (2 : ℝ) ≤ 1000).trans hq'
  have h₁ : 1 ≤ q := (by norm_num : (1 : ℝ) ≤ 2).trans h₂
  choose! F pack using fun b (hb : b ∈ W.bags.toFinset) ↦ pack_bag t h₂ b (List.mem_toFinset.mp hb)
  let groups := W.bags.toFinset.biUnion F
  have data (G) (hG : G ∈ groups) : G ⊆ t.X ∧ q^800 ≤ (G.card : ℝ) ∧
      ∀ x ∈ G, ∀ y ∈ G, x ≠ y → q^500 ≤ ((Lift.common t.reserve t.Z x y).card : ℝ) := by
    obtain ⟨b, hb, hGb⟩ := Finset.mem_biUnion.mp hG
    obtain ⟨hsub, hsize, hpair⟩ := (pack b hb).group G hGb
    refine ⟨hsub.trans Finset.inter_subset_left, hsize, fun x hx y hy hxy ↦ ?_⟩
    exact (hpair x hx y hy hxy).trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
  have subX : groups.biUnion id ⊆ t.X := Finset.biUnion_subset.mpr fun G hG ↦ (data G hG).1
  obtain ⟨big, compat⟩ := degree_allowances hq'
  refine ⟨{
    body := t.body, reserve := t.reserve, Z := t.Z, groups := groups, D := ⌈q^260⌉₊
    body_sub := t.sub, separated := t.dis, cleared := t.clear
    disjoint_groups := packs_disjoint t F pack
    locations := ?_
    many := many_of_missed t h₁ ((le_max_right ..).trans hq) (packs_missed t (zero_le_one.trans h₁) F pack)
    big := fun G hG ↦ by exact_mod_cast big.trans (data G hG).2.1
    bounded := fun x hx ↦ t.bounded x (subX hx)
    compatible := fun G hG x hx y hy hxy ↦ by exact_mod_cast compat.trans ((data G hG).2.2 x hx y hy hxy)
    pay := t.pay
  }⟩
  intro x hx
  obtain ⟨hb, hout⟩ := Finset.mem_sdiff.mp (t.eligible (subX hx))
  exact Finset.mem_sdiff.mpr ⟨hb, fun hz ↦ hout (Finset.mem_union_left _ hz)⟩

end EG
