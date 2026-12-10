import FormalConjecturesUtil

/-! # Rounding almost-constant adjacency rectangles -/

open Finset Function
open scoped BigOperators
namespace Lac713

set_option linter.unusedSectionVars false

variable {V I : Type*} [Fintype V] [Fintype I]

noncomputable def rectAdj (G : SimpleGraph V) (x y : V) : ℝ :=
  open Classical in if G.Adj x y then 1 else 0

lemma rectAdj_symm (G : SimpleGraph V) (x y : V) : rectAdj G x y = rectAdj G y x := by
  classical
  simp only [rectAdj, G.adj_comm x y]

lemma rectAdj_nonneg (G : SimpleGraph V) (x y : V) : 0 ≤ rectAdj G x y := by
  classical
  unfold rectAdj; split <;> norm_num

lemma rectAdj_le_one (G : SimpleGraph V) (x y : V) : rectAdj G x y ≤ 1 := by
  classical
  unfold rectAdj; split <;> norm_num

noncomputable def rectDensity (G : SimpleGraph V) (S T : Finset V) : ℝ :=
  𝔼 x ∈ S, 𝔼 y ∈ T, rectAdj G x y

lemma rectDensity_symm (G : SimpleGraph V) (S T : Finset V) :
    rectDensity G S T = rectDensity G T S := by
  rw [rectDensity, expect_comm]; unfold rectDensity
  congr 1; funext y; congr 1; funext x; exact rectAdj_symm _ _ _

noncomputable def rectQ (G : SimpleGraph V) (C : I → Finset V) (δ : ℝ) : SimpleGraph I where
  Adj i j := i ≠ j ∧ 1 - δ ≤ rectDensity G (C i) (C j)
  symm := ⟨fun i j h => ⟨h.1.symm, (rectDensity_symm G (C i) (C j)) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def rectLoss (G : SimpleGraph V) (C : I → Finset V) (δ : ℝ) (i j : I) : ℝ :=
  ∑ x ∈ C i, ∑ y ∈ C j, |rectAdj G x y - rectAdj (rectQ G C δ) i j|

noncomputable def rowVar (G : SimpleGraph V) (S T : Finset V) : ℝ :=
  ∑ x ∈ S, 𝔼 z ∈ S, ∑ y ∈ T, |rectAdj G x y - rectAdj G z y|

private lemma abs_sub_mean (x : ℝ) (S : Finset V) (hs : S.Nonempty) (f : V → ℝ) :
    |x - 𝔼 y ∈ S, f y| ≤ 𝔼 y ∈ S, |x - f y| := by
  calc _ = |𝔼 y ∈ S, (x - f y)| := by rw [expect_sub_distrib, expect_const hs]
       _ ≤ _ := abs_expect_le _ _

private lemma pair_resid (G : SimpleGraph V) (S T : Finset V) (hs : S.Nonempty) (ht : T.Nonempty)
    (x y : V) : |rectAdj G x y - rectDensity G S T| ≤
      (𝔼 z ∈ S, |rectAdj G x y - rectAdj G z y|) +
      (𝔼 z ∈ S, 𝔼 w ∈ T, |rectAdj G z y - rectAdj G z w|) := by
  unfold rectDensity
  calc _ ≤ 𝔼 z ∈ S, |rectAdj G x y - 𝔼 w ∈ T, rectAdj G z w| := abs_sub_mean _ _ hs _
       _ ≤ 𝔼 z ∈ S, (|rectAdj G x y - rectAdj G z y| + 𝔼 w ∈ T, |rectAdj G z y - rectAdj G z w|) :=
         expect_le_expect fun z _ => (abs_sub_le _ (rectAdj G z y) _).trans (add_le_add_right (abs_sub_mean _ _ ht _) _)
       _ = _ := expect_add_distrib _ _ _

private lemma sum_resid (G : SimpleGraph V) (S T : Finset V) (hs : S.Nonempty) (ht : T.Nonempty) :
    (∑ x ∈ S, ∑ y ∈ T, |rectAdj G x y - rectDensity G S T|) ≤ rowVar G S T + rowVar G T S := by
  calc _ ≤ ∑ x ∈ S, ∑ y ∈ T, ((𝔼 z ∈ S, |rectAdj G x y - rectAdj G z y|) +
      (𝔼 z ∈ S, 𝔼 w ∈ T, |rectAdj G z y - rectAdj G z w|)) := by
        gcongr with x hx y hy; exact pair_resid G S T hs ht x y
       _ = _ := by
        simp_rw [sum_add_distrib]
        congr 1
        · unfold rowVar
          congr 1; funext x; rw [expect_sum_comm]
        · rw [sum_const, nsmul_eq_mul, ← expect_sum_comm, card_mul_expect, sum_comm]
          unfold rowVar
          congr 1; funext y; rw [expect_sum_comm]
          congr 1; funext z; congr 1; funext w
          rw [rectAdj_symm G z y, rectAdj_symm G z w]

lemma rectLoss_offdiag (G : SimpleGraph V) (C : I → Finset V) {δ : ℝ}
    (_hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) {i j : I} (hne : i ≠ j)
    (hi : (C i).Nonempty) (hj : (C j).Nonempty) :
    δ * rectLoss G C δ i j ≤ rowVar G (C i) (C j) + rowVar G (C j) (C i) := by
  classical
  unfold rectLoss
  simp_rw [mul_sum]
  refine le_trans (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_) (sum_resid G (C i) (C j) hi hj)
  by_cases hg : G.Adj x y <;> by_cases hq : (rectQ G C δ).Adj i j
  · simp [rectAdj, hg, hq]
  · have hd : rectDensity G (C i) (C j) < 1 - δ := lt_of_not_ge (fun h => hq ⟨hne,h⟩)
    simp only [rectAdj, if_pos hg, if_neg hq, sub_zero, abs_one, mul_one]
    exact le_abs_self _ |>.trans' (by linarith)
  · have hd := hq.2
    simp only [rectAdj, if_neg hg, if_pos hq, zero_sub, abs_neg, abs_one, mul_one]
    exact le_abs_self _ |>.trans' (by linarith)
  · simp [rectAdj, hg, hq]

lemma rect_sum_cells_le (C : I → Finset V) (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (f : V → ℝ) (h : ∀ x, 0 ≤ f x) : (∑ i, ∑ x ∈ C i, f x) ≤ ∑ x, f x := by
  classical
  rw [← sum_biUnion (t := C) (by exact fun i _ j _ hne => hdis i j hne)]
  exact sum_le_univ_sum_of_nonneg h

lemma rect_sum_card_le (C : I → Finset V) (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    (∑ i, (#(C i) : ℝ)) ≤ Fintype.card V := by
  simpa using rect_sum_cells_le C hdis (fun _ => 1) (fun _ => zero_le_one)

lemma rowVar_sum_le (G : SimpleGraph V) (C : I → Finset V)
    (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j)) {K : ℝ} (hK : 0 ≤ K)
    (hnear : ∀ i, ∀ x ∈ C i, ∀ z ∈ C i, ∑ y, |rectAdj G x y - rectAdj G z y| ≤ K) :
    (∑ i, ∑ j, rowVar G (C i) (C j)) ≤ Fintype.card V * K := by
  calc _ ≤ ∑ i, #(C i) * K := by
          apply sum_le_sum; intro i _
          simp only [rowVar]; rw [sum_comm]
          calc _ ≤ ∑ _x ∈ C i, K := by
                    apply sum_le_sum; intro x hx
                    rw [← expect_sum_comm]
                    apply expect_le ⟨x,hx⟩; intro z hz
                    exact (rect_sum_cells_le C hdis _ (fun _ => abs_nonneg _)).trans
                      (hnear i x hx z hz)
               _ = _ := by simp
       _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (rect_sum_card_le C hdis) hK

lemma rectLoss_diag_le (G : SimpleGraph V) (C : I → Finset V) (δ : ℝ) (i : I) :
    rectLoss G C δ i i ≤ (#(C i) : ℝ)^2 := by
  classical
  unfold rectLoss
  calc _ ≤ ∑ _x ∈ C i, ∑ _y ∈ C i, (1 : ℝ) := by
          gcongr with x hx y hy
          change |rectAdj G x y - (if (rectQ G C δ).Adj i i then (1:ℝ) else 0)| ≤ _
          rw [if_neg ((rectQ G C δ).loopless.irrefl i), sub_zero, abs_of_nonneg (rectAdj_nonneg G x y)]
          exact rectAdj_le_one G x y
       _ = _ := by simp [pow_two]

lemma rectLoss_sum_le (G : SimpleGraph V) (C : I → Finset V) {δ K U : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hn : ∀ i, (C i).Nonempty) (hu : ∀ i, (#(C i) : ℝ) ≤ U)
    (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hnear : ∀ i, ∀ x ∈ C i, ∀ z ∈ C i, ∑ y, |rectAdj G x y - rectAdj G z y| ≤ K) :
    δ * (∑ i, ∑ j, rectLoss G C δ i j) ≤
      2 * (Fintype.card V : ℝ) * K + δ * U * Fintype.card V := by
  classical
  have hr := rowVar_sum_le G C hdis hK hnear
  have hnvar (i j : I) : 0 ≤ rowVar G (C i) (C j) := by unfold rowVar; positivity
  calc _ = ∑ i, ∑ j, δ * rectLoss G C δ i j := by simp_rw [mul_sum]
       _ ≤ ∑ i, ∑ j, (rowVar G (C i) (C j) + rowVar G (C j) (C i) +
         if j = i then δ * U * #(C i) else 0) := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          by_cases hij : j = i
          · subst j; simp only [if_true]
            have hd := (rectLoss_diag_le G C δ i).trans (show (#(C i):ℝ)^2 ≤ U * #(C i) by
              rw [pow_two]; gcongr; exact hu i)
            linarith [mul_le_mul_of_nonneg_left hd hδ, hnvar i i]
          · rw [if_neg hij, add_zero]; exact rectLoss_offdiag G C hδ hδ' (Ne.symm hij) (hn i) (hn j)
       _ = (∑ i, ∑ j, rowVar G (C i) (C j)) + (∑ i, ∑ j, rowVar G (C i) (C j)) +
         δ * U * ∑ i, (#(C i):ℝ) := by
          simp_rw [sum_add_distrib]; rw [sum_comm (f := fun i j => rowVar G (C j) (C i))]
          simp [mul_sum]
       _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (rect_sum_card_le C hdis) (mul_nonneg hδ hU)]

open scoped Classical symmDiff in
lemma rectAdj_disagreement (G : SimpleGraph V) (x z : V) :
    (∑ y, |rectAdj G x y - rectAdj G z y|) = #(G.neighborFinset x ∆ G.neighborFinset z) := by
  classical
  let N := G.neighborFinset x ∆ G.neighborFinset z
  calc _ = ∑ y ∈ univ.filter (· ∈ N), (1 : ℝ) := by
            rw [sum_filter]; apply sum_congr rfl; intro y _
            by_cases hx : G.Adj x y <;> by_cases hz : G.Adj z y <;>
              simp [rectAdj, N, mem_symmDiff, G.mem_neighborFinset, hx, hz]
       _ = _ := by simp [N]

open scoped Classical in
lemma rectAdj_sum_degree (G : SimpleGraph V) (x : V) : (∑ y, rectAdj G x y) = (G.degree x : ℝ) := by
  classical
  rw [← G.card_neighborFinset_eq_degree x]
  calc _ = ∑ y ∈ univ.filter (· ∈ G.neighborFinset x), (1 : ℝ) := by
            rw [sum_filter]; simp only [G.mem_neighborFinset, rectAdj]
       _ = _ := by
         have h : univ.filter (· ∈ G.neighborFinset x) = G.neighborFinset x := by ext; simp only [mem_filter, mem_univ, true_and]
         rw [h]; simp only [sum_const, nsmul_eq_mul, mul_one]

lemma rectDensity_nonneg (G : SimpleGraph V) (S T : Finset V) : 0 ≤ rectDensity G S T :=
  expect_nonneg fun x _ => expect_nonneg fun y _ => rectAdj_nonneg G x y

open scoped Classical in
lemma rectQ_degree_le (G : SimpleGraph V) (C : I → Finset V) {δ D L : ℝ}
    (hδ : δ ≤ 1) (_hL : 0 ≤ L) (hn : ∀ i, (C i).Nonempty) (hl : ∀ i, L ≤ #(C i))
    (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hd : ∀ i, ∀ x ∈ C i, (G.degree x : ℝ) ≤ D) (i : I) :
    (1-δ) * L * ((rectQ G C δ).degree i : ℝ) ≤ D := by
  classical
  rw [← rectAdj_sum_degree, mul_sum]
  calc _ ≤ ∑ j, (#(C j) : ℝ) * rectDensity G (C i) (C j) := by
          apply sum_le_sum; intro j _
          by_cases hq : (rectQ G C δ).Adj i j
          · rw [rectAdj, if_pos hq, mul_one, mul_comm (1-δ)]
            exact mul_le_mul (hl j) hq.2 (sub_nonneg.mpr hδ) (by positivity)
          · rw [rectAdj, if_neg hq, mul_zero]
            exact mul_nonneg (by positivity) (rectDensity_nonneg ..)
       _ = 𝔼 x ∈ C i, ∑ j, ∑ y ∈ C j, rectAdj G x y := by
          rw [expect_sum_comm]; apply sum_congr rfl; intro j _
          rw [rectDensity, mul_expect]; apply expect_congr rfl; intro x _; rw [card_mul_expect]
       _ ≤ _ := by
          apply expect_le (hn i); intro x hx
          exact (rect_sum_cells_le C hdis (rectAdj G x) (rectAdj_nonneg G x)).trans
            ((rectAdj_sum_degree G x) ▸ hd i x hx)

noncomputable def rectRowDensity (G : SimpleGraph V) (T : Finset V) (x : V) : ℝ :=
  𝔼 y ∈ T, rectAdj G x y

noncomputable def rectBadRows (G : SimpleGraph V) (S T : Finset V) (η : ℝ) : Finset V :=
  open Classical in S.filter fun x => rectRowDensity G T x < 1-η

lemma rect_bad_rows_le (G : SimpleGraph V) (C : I → Finset V) {δ η : ℝ} {i j : I}
    (hj : (C j).Nonempty) (hq : (rectQ G C δ).Adj i j) :
    η * (#(rectBadRows G (C i) (C j) η) : ℝ) ≤ δ * #(C i) := by
  classical
  have hrd (x : V) : rectRowDensity G (C j) x ≤ 1 := expect_le hj (fun y _ => rectAdj_le_one G x y)
  calc _ = ∑ x ∈ C i, if rectRowDensity G (C j) x < 1-η then η else 0 := by
             rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; rfl
       _ ≤ ∑ x ∈ C i, (1 - rectRowDensity G (C j) x) := by
             apply sum_le_sum; intro x _; split_ifs with h <;> linarith [hrd x]
       _ = (#(C i) : ℝ) * (1 - rectDensity G (C i) (C j)) := by
             simp [sum_sub_distrib, mul_sub, rectDensity, card_mul_expect, rectRowDensity]
       _ ≤ _ := by rw [mul_comm δ]; gcongr; linarith [hq.2]

open scoped Classical in
lemma rect_uncovered_degree_le (G : SimpleGraph V) (R : Finset V) :
    (∑ x ∈ R, (G.degree x : ℝ)) ≤
      Real.sqrt (Fintype.card V * ∑ x ∈ R, (G.degree x : ℝ)^2) := by
  apply Real.le_sqrt_of_sq_le
  have h := sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℝ)) (fun x => (G.degree x : ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast card_le_univ R

/-- Vertices belonging to at least one cell. -/
noncomputable def rectCover (C : I → Finset V) : Finset V := open Classical in univ.biUnion C

@[simp] lemma mem_rectCover {C : I → Finset V} {x : V} : x ∈ rectCover C ↔ ∃ i, x ∈ C i := by
  classical
  simp [rectCover]

lemma rectCell_unique {C : I → Finset V} (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    {i j : I} {x : V} (hx : x ∈ C i) (hz : x ∈ C j) : i = j := by
  by_contra H; exact disjoint_left.mp (hdis i j H) hx hz

/-- The exact blowup of `Q` in the cells, with uncovered vertices isolated. -/
noncomputable def rectW (Q : SimpleGraph I) (C : I → Finset V)
    (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j)) : SimpleGraph V where
  Adj x z := ∃ i j, x ∈ C i ∧ z ∈ C j ∧ Q.Adj i j
  symm := ⟨by rintro x z ⟨i,j,hx,hz,hij⟩; exact ⟨j,i,hz,hx,hij.symm⟩⟩
  loopless := ⟨by rintro x ⟨i,j,hx,hz,hij⟩; exact hij.ne (rectCell_unique hdis hx hz)⟩

lemma rectW_blowup (Q : SimpleGraph I) (C : I → Finset V)
    (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (x z : V) :
    (rectW Q C hdis).Adj x z ↔ ∃ i j, x ∈ C i ∧ z ∈ C j ∧ Q.Adj i j := Iff.rfl

lemma rectAdj_of_mem_blowup {Q : SimpleGraph I} {W : SimpleGraph V} {C : I → Finset V}
    (hW : ∀ x z, W.Adj x z ↔ ∃ i j, x ∈ C i ∧ z ∈ C j ∧ Q.Adj i j)
    (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j)) {i j : I} {x z : V}
    (hx : x ∈ C i) (hz : z ∈ C j) : rectAdj W x z = rectAdj Q i j := by
  classical
  have h : W.Adj x z ↔ Q.Adj i j :=
    ⟨fun h => by
        obtain ⟨a,b,ha,hb,hab⟩ := (hW _ _).1 h
        rwa [rectCell_unique hdis ha hx, rectCell_unique hdis hb hz] at hab,
      fun h => (hW _ _).2 ⟨i,j,hx,hz,h⟩⟩
  simp only [rectAdj, h]

open scoped Classical symmDiff in
noncomputable def rectNGDiff (G W : SimpleGraph V) (v : V) : ℕ :=
  #(G.neighborFinset v ∆ W.neighborFinset v)

lemma rectNGDiff_eq (G W : SimpleGraph V) (x : V) :
    (rectNGDiff G W x : ℝ) = ∑ y, |rectAdj G x y - rectAdj W x y| := by
  classical
  open scoped symmDiff in
  let N := G.neighborFinset x ∆ W.neighborFinset x
  calc _ = ∑ y ∈ univ.filter (· ∈ N), (1 : ℝ) := by simp [N, rectNGDiff]
       _ = _ := by
          rw [sum_filter]; apply sum_congr rfl; intro y _
          by_cases hg : G.Adj x y <;> by_cases hw : W.Adj x y <;>
            simp [rectAdj, N, mem_symmDiff, hg, hw]

lemma rect_sum_cover (C : I → Finset V) (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (f : V → ℝ) : ∑ v ∈ rectCover C, f v = ∑ i, ∑ v ∈ C i, f v := by
  classical
  exact sum_biUnion (t := C) (fun i _ j _ hij => hdis i j hij)

open scoped Classical in
/-- The covered cells account exactly for the interior edit cost. The boundary and
uncovered edits cost at most twice the degree mass of the uncovered vertices. -/
lemma rect_edit_le (G W : SimpleGraph V) (C : I → Finset V) (δ : ℝ)
    (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hW : ∀ x z, W.Adj x z ↔ ∃ i j, x ∈ C i ∧ z ∈ C j ∧ (rectQ G C δ).Adj i j) :
    ((∑ x, rectNGDiff G W x : ℕ) : ℝ) ≤
      ∑ i, ∑ j, rectLoss G C δ i j + 2 * (∑ x ∈ (rectCover C)ᶜ, (G.degree x : ℝ)) := by
  classical
  let S := rectCover C
  let E (x y : V) := |rectAdj G x y - rectAdj W x y|
  have hsym (x y : V) : E x y = E y x := by
    dsimp [E]; rw [rectAdj_symm G x y, rectAdj_symm W x y]
  have hout (x : V) (hx : x ∈ Sᶜ) (y : V) : E x y = rectAdj G x y := by
    have h : ¬W.Adj x y := by
      intro h; obtain ⟨i,_,hi,_,_⟩ := (hW _ _).1 h
      exact (mem_compl.1 hx) (mem_rectCover.2 ⟨i,hi⟩)
    dsimp only [E]; change |rectAdj G x y - (if W.Adj x y then 1 else 0)| = _
    rw [if_neg h, sub_zero, abs_of_nonneg (rectAdj_nonneg ..)]
  have hin : ∑ x ∈ S, ∑ y ∈ S, E x y = ∑ i, ∑ j, rectLoss G C δ i j := by
    rw [rect_sum_cover C hdis]; apply sum_congr rfl; intro i _
    simp_rw [show ∀ x, ∑ y ∈ S, E x y = ∑ j, ∑ y ∈ C j, E x y from
      fun x => rect_sum_cover C hdis (E x)]
    rw [sum_comm]; apply sum_congr rfl; intro j _
    dsimp only [rectLoss]; apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
    dsimp only [E]; rw [rectAdj_of_mem_blowup hW hdis hx hy]
  have htail : ∑ x ∈ S, ∑ y ∈ Sᶜ, E x y ≤ ∑ y ∈ Sᶜ, (G.degree y : ℝ) := by
    rw [sum_comm]; apply sum_le_sum; intro y hy
    calc ∑ x ∈ S, E x y = ∑ x ∈ S, rectAdj G y x := by
            apply sum_congr rfl; intro x _; rw [hsym, hout y hy]
         _ ≤ ∑ x, rectAdj G y x := sum_le_univ_sum_of_nonneg (rectAdj_nonneg G y)
         _ = _ := rectAdj_sum_degree G y
  have hfull : ∑ x ∈ Sᶜ, ∑ y, E x y = ∑ x ∈ Sᶜ, (G.degree x : ℝ) := by
    apply sum_congr rfl; intro x hx; simp_rw [hout x hx]; exact rectAdj_sum_degree G x
  calc _ = ∑ x, ∑ y, E x y := by rw [Nat.cast_sum]; simp_rw [rectNGDiff_eq]; rfl
       _ = ((∑ x ∈ S, ∑ y ∈ S, E x y) + ∑ x ∈ S, ∑ y ∈ Sᶜ, E x y) +
         ∑ x ∈ Sᶜ, ∑ y, E x y := by
            rw [← sum_add_distrib]; simp_rw [sum_add_sum_compl]
       _ ≤ _ := by rw [hin, hfull]; linarith only [htail]

open scoped Classical symmDiff in
/-- Scaled finite rounding, with `D=t*q` and `n=card V`. It does not require the
extra identity `n=t*q^2`. The blowup can be chosen using `rectW_blowup`. -/
theorem rect_scaled_rounding (G W : SimpleGraph V) (C : I → Finset V) {t q ε : ℝ}
    (ht : 0 < t) (hq : 1 ≤ q) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hl : ∀ i, (1-ε)*t ≤ #(C i)) (hu : ∀ i, (#(C i) : ℝ) ≤ (1+ε)*t)
    (hcov : (1-ε) * Fintype.card V ≤ #(rectCover C))
    (hd : ∀ x, (G.degree x : ℝ) ≤ (1+ε) * (t*q))
    (hnear : ∀ i, ∀ x ∈ C i, ∀ z ∈ C i,
      (#(G.neighborFinset x ∆ G.neighborFinset z) : ℝ) ≤ ε^2 * (t*q))
    (hW : ∀ x z, W.Adj x z ↔ ∃ i j, x ∈ C i ∧ z ∈ C j ∧ (rectQ G C ε).Adj i j) :
    ((∑ x, rectNGDiff G W x : ℕ) : ℝ) ≤
      6 * ε * Fintype.card V * (t*q) + Fintype.card V * t ∧
    ∀ i, ((rectQ G C ε).degree i : ℝ) ≤ (1+10*ε)*q := by
  classical
  have hp : 0 < 1-ε := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hn (i : I) : (C i).Nonempty := by
    apply card_pos.mp; exact_mod_cast (mul_pos hp ht).trans_le (hl i)
  constructor
  · have hr := rectLoss_sum_le G C he.le he' (show 0 ≤ ε^2*(t*q) by positivity)
        (show 0 ≤ (1+ε)*t by positivity) hn hu hdis
        (fun i x hx z hz => (rectAdj_disagreement G x z).trans_le (hnear i x hx z hz))
    have hr' : (∑ i, ∑ j, rectLoss G C ε i j) ≤
        2*ε*Fintype.card V*(t*q) + (1+ε)*t*Fintype.card V := by
      apply le_of_mul_le_mul_left _ he
      exact hr.trans_eq (by ring)
    have hc : (#(rectCover C)ᶜ : ℝ) ≤ ε*Fintype.card V := by
      rw [card_compl, Nat.cast_sub (card_le_univ _)]; linarith only [hcov]
    have ho : (∑ x ∈ (rectCover C)ᶜ, (G.degree x : ℝ)) ≤ ε*Fintype.card V*((1+ε)*(t*q)) := by
      calc _ ≤ ∑ _x ∈ (rectCover C)ᶜ, ((1+ε)*(t*q)) := sum_le_sum (fun x _ => hd x)
           _ = (#(rectCover C)ᶜ : ℝ) * ((1+ε)*(t*q)) := by simp
           _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    have htq : t ≤ t*q := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hq ht.le
    have h1 := mul_le_mul_of_nonneg_left htq (show 0 ≤ ε*Fintype.card V by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 1+ε ≤ (3:ℝ)/2 by linarith)
      (show 0 ≤ 2*ε*Fintype.card V*(t*q) by positivity)
    linarith only [rect_edit_le G W C ε hdis hW, hr', ho, h1, h2]
  · intro i
    have hd' := rectQ_degree_le G C (δ := ε) (D := (1+ε)*(t*q)) (L := (1-ε)*t)
      (by linarith) (by positivity) hn hl hdis (fun _ x _ => hd x) i
    have hco : 1+ε ≤ (1-ε)^2*(1+10*ε) := by
      nlinarith only [mul_nonneg (mul_nonneg he.le (show 0 ≤ 1-2*ε by linarith))
        (show 0 ≤ 7-5*ε by linarith)]
    apply le_of_mul_le_mul_left (a := (1-ε)^2*t) _ (by positivity)
    calc _ ≤ (1+ε)*(t*q) := (by convert hd' using 1; ring)
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hco (show 0 ≤ t*q by positivity)]

end Lac713
