import Submission.Core

/-!
# Groups by deterministic counting of tuples

Count ordered tuples with replacement. From the candidates surviving a tuple,
delete one chosen member of each bad unordered pair. The division-free size
bound uses the exact number `X.card.choose 2` of potential pairs. Distinct
groups need not use disjoint middle sets.
-/

namespace EG
namespace Reserve

private lemma discard {ι : Type*} (U : Finset ι) (B : Finset (Finset ι))
    (hne : ∀ P ∈ B, P.Nonempty) : ∃ G ⊆ U, U.card ≤ G.card+B.card ∧ ∀ P ∈ B, ¬P ⊆ G := by
  classical
  let pick (P : B) := (hne P P.2).choose
  let K := Finset.univ.image pick
  have hK : K.card ≤ B.card := Finset.card_image_le.trans (by simp)
  refine ⟨U \ K, Finset.sdiff_subset, (Finset.card_le_card_sdiff_add_card ..).trans
    (Nat.add_le_add_left hK _), ?_⟩
  intro P hP inc
  have hh := inc (hne P hP).choose_spec
  exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_image.mpr ⟨⟨P,hP⟩, by simp, rfl⟩)

end Reserve

/-- Deterministic dependent choice at any tuple length `l`, with the size
bound cleared of denominators. Each pair in `G` has at least `L` distinct
permitted middles, counted *within* `V`. -/
theorem tuple_group {ι α : Type*} [DecidableEq α] (X : Finset ι) (V : Finset α)
    (N : ι → Finset α) (l D L : ℕ) (hv : V.Nonempty)
    (hn : ∀ x ∈ X, D ≤ (V ∩ N x).card) :
    ∃ G ⊆ X, X.card*D^l ≤ G.card*V.card^l + X.card.choose 2*L^l ∧
      ∀ x ∈ G, ∀ y ∈ G, x ≠ y → L ≤ (V ∩ N x ∩ N y).card := by
  classical
  let tuples (A : Finset α) := Fintype.piFinset (fun _ : Fin l ↦ A)
  have tc (A : Finset α) : (tuples A).card = A.card^l := Fintype.card_piFinset_const A l
  let cand (z : Fin l → α) := X.filter fun x ↦ ∀ i, z i ∈ N x
  let common (P : Finset ι) := V.filter fun v ↦ ∀ x ∈ P, v ∈ N x
  let B := (X.powersetCard 2).filter fun P ↦ (common P).card < L
  let bad (z : Fin l → α) := B.filter (· ⊆ cand z)
  -- Incidences of candidates with tuples in their neighborhoods.
  let r := fun x (z : Fin l → α) ↦ ∀ i, z i ∈ N x
  have per (x) (hx : x ∈ X) : D^l ≤ ((tuples V).bipartiteAbove r x).card := by
    apply (Nat.pow_le_pow_left (hn x hx) _).trans
    rw [← tc]; apply Finset.card_le_card
    intro z hz; have hz' := Fintype.mem_piFinset.mp hz
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i ↦ (Finset.mem_inter.mp (hz' i)).1),
      fun i ↦ (Finset.mem_inter.mp (hz' i)).2⟩
  have positive : X.card*D^l ≤ ∑ z ∈ tuples V, (cand z).card := by
    change _ ≤ ∑ z ∈ tuples V, (X.bipartiteBelow r z).card
    rw [← Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    simpa using Finset.sum_le_sum per
  -- Each bad pair costs at most `L^l` tuple incidences.
  let s := fun (P : Finset ι) z ↦ P ⊆ cand z
  have perPair (P) (hP : P ∈ B) : ((tuples V).bipartiteAbove s P).card ≤ L^l := by
    apply le_trans _ (Nat.pow_le_pow_left (Finset.mem_filter.mp hP).2.le l)
    rw [← tc]; apply Finset.card_le_card
    intro z hz
    obtain ⟨hV, hin⟩ := Finset.mem_filter.mp hz
    apply Fintype.mem_piFinset.mpr; intro i
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hV i,
      fun x hx ↦ (Finset.mem_filter.mp (hin hx)).2 i⟩
  have negative : ∑ z ∈ tuples V, (bad z).card ≤ X.card.choose 2*L^l := by
    change ∑ z ∈ tuples V, (B.bipartiteBelow s z).card ≤ _
    rw [← Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    apply (Finset.sum_le_sum perPair).trans
    simp only [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_filter_le ..).trans_eq (Finset.card_powersetCard ..))
  let gain (z : Fin l → α) := (cand z).card - (bad z).card
  have htu : (tuples V).Nonempty := hv.piFinset_const
  obtain ⟨z, _, hmax⟩ := (tuples V).exists_max_image gain htu
  have step (y) (hy : y ∈ tuples V) : (cand y).card ≤ gain z + (bad y).card := by
    have h := hmax y hy; dsimp only [gain] at h ⊢; omega
  have total : X.card*D^l ≤ V.card^l*gain z + X.card.choose 2*L^l := by
    apply positive.trans ((Finset.sum_le_sum step).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, tc]; exact Nat.add_le_add_left negative _
  have hne (P) (hP : P ∈ bad z) : P.Nonempty := by
    have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1).2
    exact Finset.card_pos.mp (by omega)
  obtain ⟨G, hG, hsize, clean⟩ := Reserve.discard (cand z) (bad z) hne
  have hgain : gain z ≤ G.card := by dsimp [gain]; omega
  refine ⟨G, hG.trans (Finset.filter_subset ..), total.trans (Nat.add_le_add_right
    ((Nat.mul_le_mul_left _ hgain).trans_eq (Nat.mul_comm ..)) _), ?_⟩
  intro x hx y hy hxy
  by_contra! hsmall
  let P : Finset ι := {x,y}
  have hPG : P ⊆ G := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have eqn : common P = V ∩ N x ∩ N y := by ext v; simp [common, P]
  have hB : P ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨(hPG.trans hG).trans (Finset.filter_subset ..), Finset.card_pair hxy⟩, eqn ▸ hsmall⟩
  exact clean P (Finset.mem_filter.mpr ⟨hB,hPG.trans hG⟩) hPG

/-- The three-tuple bound in its normalized real form. -/
theorem three_tuple_group {ι α : Type*} [DecidableEq α] (X : Finset ι) (V : Finset α)
    (N : ι → Finset α) (D L : ℕ) (hv : V.Nonempty) (hn : ∀ x ∈ X, D ≤ (V ∩ N x).card) :
    ∃ G ⊆ X, (X.card:ℝ)*((D:ℝ)/V.card)^3 - (X.card.choose 2:ℝ)*((L:ℝ)/V.card)^3 ≤ G.card ∧
      ∀ x ∈ G, ∀ y ∈ G, x ≠ y → L ≤ (V ∩ N x ∩ N y).card := by
  obtain ⟨G, hG, size, good⟩ := tuple_group X V N 3 D L hv hn
  refine ⟨G,hG,?_,good⟩
  have vpos : (0:ℝ) < V.card := by exact_mod_cast Finset.card_pos.mpr hv
  have hr : (X.card:ℝ)*(D:ℝ)^3 ≤ (G.card:ℝ)*(V.card:ℝ)^3 + (X.card.choose 2:ℝ)*(L:ℝ)^3 := by exact_mod_cast size
  rw [sub_le_iff_le_add, div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos vpos 3)).2
  rw [add_mul, div_mul_cancel₀ _ (pow_pos vpos 3).ne']
  exact hr

/-- Pack disjoint groups, stopping below `a` residual candidates. The budget
is exactly the cleared-denominator three-tuple bound at the stopping threshold.
The number of groups times their (common) size is at most the original pool. -/
theorem disjoint_three_tuple_groups {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (X : Finset ι) (V : Finset α) (N : ι → Finset α) {D L a g : ℕ} (hg : 0 < g)
    (hv : V.Nonempty) (hn : ∀ x ∈ X, D ≤ (V ∩ N x).card)
    (budget : g*V.card^3 + X.card.choose 2*L^3 ≤ a*D^3) :
    ∃ F : Finset (Finset ι), (F : Set (Finset ι)).PairwiseDisjoint id ∧
      (∀ G ∈ F, G ⊆ X ∧ G.card = g ∧ ∀ x ∈ G, ∀ y ∈ G, x ≠ y → L ≤ (V ∩ N x ∩ N y).card) ∧
      (X \ F.biUnion id).card < a ∧ F.card*g ≤ X.card := by
  classical
  let goodGroup (G : Finset ι) : Prop := ∀ x ∈ G, ∀ y ∈ G, x ≠ y → L ≤ (V ∩ N x ∩ N y).card
  let B := (X.powersetCard g).filter goodGroup
  let pack := B.powerset.filter fun (F : Finset (Finset ι)) ↦ (F : Set (Finset ι)).PairwiseDisjoint id
  obtain ⟨F,hF,hmax⟩ := pack.exists_max_image Finset.card ⟨∅, by simp [pack]⟩
  obtain ⟨hfB,dis⟩ := Finset.mem_filter.mp hF
  have dataG (G) (hG : G ∈ F) : G ⊆ X ∧ G.card = g ∧ ∀ x ∈ G, ∀ y ∈ G, x ≠ y → L ≤ (V ∩ N x ∩ N y).card := by
    obtain ⟨hc,good⟩ := Finset.mem_filter.mp ((Finset.mem_powerset.mp hfB) hG)
    exact ⟨(Finset.mem_powersetCard.mp hc).1,(Finset.mem_powersetCard.mp hc).2,good⟩
  have hc : (F.biUnion id).card = F.card*g := (Finset.card_biUnion dis).trans (Finset.sum_const_nat fun G hG ↦ (dataG G hG).2.1)
  refine ⟨F, dis, dataG, ?_, hc ▸ Finset.card_le_card (Finset.biUnion_subset.mpr fun G hG ↦ (dataG G hG).1)⟩
  by_contra! hlarge
  let Y := X \ F.biUnion id
  obtain ⟨G, hG, size, good⟩ := tuple_group Y V N 3 D L hv fun x hx ↦ hn x (Finset.mem_sdiff.mp hx).1
  have small : g ≤ G.card := by
    apply Nat.le_of_mul_le_mul_right (c := V.card^3) _ (pow_pos (Finset.card_pos.mpr hv) _)
    apply Nat.le_of_add_le_add_right (b := X.card.choose 2 * L^3)
    exact (budget.trans (Nat.mul_le_mul_right (D^3) hlarge)).trans (size.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (Finset.card_le_card (show Y ⊆ X from Finset.sdiff_subset)))) _))
  obtain ⟨P,hP,hpc⟩ := Finset.exists_subset_card_eq small
  have hPY := hP.trans hG
  have disP (H) (hH : H ∈ F) : Disjoint P H := Finset.disjoint_left.mpr fun x hx h ↦
    (Finset.mem_sdiff.mp (hPY hx)).2 (Finset.mem_biUnion.mpr ⟨H,hH,h⟩)
  have hnP : P ∉ F := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (hpc ▸ hg)
    exact fun h ↦ Finset.disjoint_left.mp (disP P h) hx hx
  have hPB : P ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hPY.trans Finset.sdiff_subset,hpc⟩,
    fun x hx y hy ↦ good x (hP hx) y (hP hy)⟩
  have hnew : insert P F ∈ pack := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hPB (Finset.mem_powerset.mp hfB)), ?_⟩
    rw [Finset.coe_insert]; exact dis.insert_of_notMem hnP disP
  have contra := hmax _ hnew
  rw [Finset.card_insert_of_notMem hnP] at contra; omega

/-- The group sizes, codegrees, leftover allowance and group-count bound from
the bag application. `V` can include vertices that are not allowed middles;
each `N x` should list only actual permissible neighbors. -/
theorem bag_groups {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (X : Finset ι) (V : Finset α) (N : ι → Finset α) {d : ℝ}
    (hd : (2:ℝ)^100 ≤ d) (hv : V.Nonempty) (hx : X.card ≤ V.card)
    (hs : (V.card:ℝ) ≤ 2*d^(1.02:ℝ)) (hn : ∀ x ∈ X, d^(0.98:ℝ) ≤ (V ∩ N x).card) :
    ∃ F : Finset (Finset ι), (F : Set (Finset ι)).PairwiseDisjoint id ∧
      (∀ G ∈ F, G ⊆ X ∧ d^(0.80:ℝ) ≤ G.card ∧
        ∀ x ∈ G, ∀ y ∈ G, x ≠ y → d^(0.50:ℝ) ≤ (V ∩ N x ∩ N y).card) ∧
      ((X \ F.biUnion id).card : ℝ) < (V.card:ℝ) / d^(0.01:ℝ) ∧
      (F.card:ℝ)*d^(0.80:ℝ) ≤ V.card := by
  classical
  let q := d^(0.01:ℝ)
  have hd' := (by positivity : (0:ℝ) < 2^100).trans_le hd
  have hq0 : 0 ≤ q := Real.rpow_nonneg hd'.le _
  have qp (n : ℕ) : q^n = d^((n:ℝ)/100) := by
    rw [← Real.rpow_mul_natCast hd'.le]; congr 1; ring
  have qp100 : q^100 = d := by rw [qp]; norm_num
  have hq : 2 ≤ q := by
    by_contra! hlt; have hh := pow_lt_pow_left₀ hlt hq0 (by decide : (100:ℕ) ≠ 0)
    rw [qp100] at hh; exact hd.not_gt hh
  have qp80 : q^80 = d^(0.80:ℝ) := by rw [qp]; norm_num
  have qp50 : q^50 = d^(0.50:ℝ) := by rw [qp]; norm_num
  have qp98 : q^98 = d^(0.98:ℝ) := by rw [qp]; norm_num
  have qp102 : q^102 = d^(1.02:ℝ) := by rw [qp]; norm_num
  let g := ⌈q^80⌉₊; let L := ⌈q^50⌉₊; let D := ⌈q^98⌉₊
  let v : ℝ := V.card
  let a := ⌈v/q⌉₊
  have hq1 : 1 ≤ q := by linarith
  have hv0 : 0 ≤ v := Nat.cast_nonneg _
  have vcap : v ≤ 2*q^102 := qp102 ▸ hs
  have ceilBound (i : ℕ) : (⌈q^i⌉₊:ℝ) ≤ 2*q^i := by
    have hh := one_le_pow₀ hq1 (n := i)
    linarith [Nat.ceil_lt_add_one (pow_nonneg hq0 i)]
  have hg : 0 < g := Nat.ceil_pos.mpr (pow_pos (by linarith : 0 < q) _)
  have dhit (x) (hxx : x ∈ X) : D ≤ (V ∩ N x).card := Nat.ceil_le.mpr (qp98 ▸ hn x hxx)
  have paircount : (X.card.choose 2 : ℝ) ≤ v^2 := by
    dsimp only [v]; exact_mod_cast (Nat.choose_le_pow _ 2).trans (Nat.pow_le_pow_left hx 2)
  have h9 : 24 ≤ q^9 := (by norm_num : (24:ℝ) ≤ 2^9).trans (pow_le_pow_left₀ (by norm_num) hq _)
  have bb : (g:ℝ)*v^3 + (X.card.choose 2 : ℝ)*(L:ℝ)^3 ≤ (a:ℝ)*(D:ℝ)^3 := calc
    _ ≤ (2*q^80)*v^3 + v^2*(2*q^50)^3 := by
      apply add_le_add (mul_le_mul_of_nonneg_right (ceilBound 80) (pow_nonneg hv0 _))
      exact mul_le_mul paircount (pow_le_pow_left₀ (Nat.cast_nonneg _) (ceilBound 50) _) (by positivity) (by positivity)
    _ = v*((2*q^80)*v^2 + v*(2*q^50)^3) := by ring
    _ ≤ v*((2*q^80)*(2*q^102)^2 + (2*q^102)*(2*q^50)^3) := by gcongr
    _ = v*(8*q^284 + 16*q^252) := by ring
    _ ≤ v*(24*q^284) := by
      apply mul_le_mul_of_nonneg_left _ hv0
      linarith only [pow_le_pow_right₀ hq1 (by decide : 252 ≤ 284)]
    _ ≤ v*(q^9*q^284) := by gcongr
    _ = (v/q)*(q^98)^3 := by field_simp
    _ ≤ _ := mul_le_mul (Nat.le_ceil _) (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _) (by positivity) (by positivity)
  have budget : g*V.card^3 + X.card.choose 2*L^3 ≤ a*D^3 := by dsimp only [v] at bb; exact_mod_cast bb
  obtain ⟨F,dis,data,left,num⟩ := disjoint_three_tuple_groups X V N hg hv dhit budget
  refine ⟨F, dis, ?_, Nat.lt_ceil.mp left, ?_⟩
  · intro G hG; obtain ⟨hGX, hsize, pair⟩ := data G hG
    refine ⟨hGX, qp80 ▸ hsize ▸ Nat.le_ceil _, ?_⟩
    intro x hx y hy hne
    rw [← qp50]; exact (Nat.le_ceil _).trans (by exact_mod_cast pair x hx y hy hne)
  · rw [← qp80]; apply (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg F.card : (0:ℝ) ≤ F.card)).trans
    exact_mod_cast num.trans hx

end EG
