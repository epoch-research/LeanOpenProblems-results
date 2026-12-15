import FormalConjecturesUtil

/-!
# Finite Probabilistic Method and Ramsey Matrix Existence
-/

namespace Erdos564

open Finset FormalConjecturesForMathlib.Probability

lemma card_filter_eq_on_finset {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finset α) (f : α → Bool) :
    (Finset.univ.filter (fun G : α → Bool => ∀ x ∈ P, G x = f x)).card * 2 ^ P.card =
      Fintype.card (α → Bool) := by
  let S := Finset.univ.filter (fun G : α → Bool => ∀ x ∈ P, G x = f x)
  have h_equiv : S ≃ ({x : α // x ∉ P} → Bool) :=
    { toFun := fun G x => G.1 x.1
      invFun := fun H => ⟨fun x => if hx : x ∈ P then f x else H ⟨x, hx⟩, by
        simp only [S, mem_filter, mem_univ, true_and]
        intro x hx
        exact dif_pos hx⟩
      left_inv := by
        rintro ⟨G, hG⟩
        simp only [S, mem_filter, mem_univ, true_and] at hG
        ext x
        by_cases hx : x ∈ P
        · simp [hx, hG x hx]
        · simp [hx]
      right_inv := by
        intro H
        ext ⟨x, hx⟩
        simp [hx] }
  have hcard : S.card = Fintype.card ({x : α // x ∉ P} → Bool) := by
    rw [← Fintype.card_coe S]
    exact Fintype.card_congr h_equiv
  have hsub : Fintype.card {x : α // x ∉ P} = Fintype.card α - P.card := by
    have hcompl : Fintype.card {x : α // x ∉ P} = Pᶜ.card := by
      rw [← Fintype.card_coe Pᶜ]
      refine Fintype.card_congr ⟨fun x => ⟨x.1, mem_compl.mpr x.2⟩,
        fun x => ⟨x.1, mem_compl.mp x.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [hcompl, card_compl]
  have hle : P.card ≤ Fintype.card α := P.card_le_univ
  rw [hcard, Fintype.card_fun, Fintype.card_bool, hsub, ← pow_add, Nat.sub_add_cancel hle,
    Fintype.card_fun, Fintype.card_bool]

def ordPairs {M : ℕ} (T : Finset (Fin M)) : Finset (Fin M × Fin M) :=
  (T ×ˢ T).filter (fun p => p.1 < p.2)

lemma two_mul_card_ordPairs {M : ℕ} (T : Finset (Fin M)) :
    2 * (ordPairs T).card = T.card * (T.card - 1) := by
  let L := (T ×ˢ T).filter (fun p : Fin M × Fin M => p.1 < p.2)
  let R := (T ×ˢ T).filter (fun p : Fin M × Fin M => p.2 < p.1)
  have hdisj : Disjoint L R := by
    rw [disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hunion : L ∪ R = T.offDiag := by
    ext ⟨a, b⟩
    simp only [L, R, mem_union, mem_filter, mem_product, mem_offDiag, ne_iff_lt_or_gt]
    tauto
  have hswap : L.card = R.card := by
    refine card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [L, R, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
      cases h
      rfl
    · intro ⟨a, b⟩ hp
      simp only [L, R, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨b, a⟩, ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have hoff : T.offDiag.card = T.card * (T.card - 1) := by
    rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  calc 2 * (ordPairs T).card
      = L.card + R.card := by rw [two_mul, ← hswap]; rfl
    _ = (L ∪ R).card := (card_union_of_disjoint hdisj).symm
    _ = T.offDiag.card := by rw [hunion]
    _ = T.card * (T.card - 1) := hoff

lemma choose_le_pow (M t : ℕ) : M.choose t ≤ M ^ t := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow M t)

/-- Erdős 1947: For `M = 2 ^ k` (`k ≥ 1`) and `t = 2 * k + 2`, there exists a matrix
`G : Fin M × Fin M → Bool` with no monochromatic `t`-subset in either color. -/
theorem exists_ramsey_matrix (k : ℕ) (hk : 1 ≤ k) :
    let M := 2 ^ k
    let t := 2 * k + 2
    ∃ G : Fin M × Fin M → Bool,
      ∀ (T : Finset (Fin M)), T.card = t → ∀ col : Bool,
        ∃ x ∈ T, ∃ y ∈ T, x < y ∧ G (x, y) ≠ col := by
  classical
  intro M t
  let P_set := powersetCard t (univ : Finset (Fin M))
  let bad (T : Finset (Fin M)) (col : Bool) (G : Fin M × Fin M → Bool) : ℕ :=
    if ∀ p ∈ ordPairs T, G p = col then 1 else 0
  let f (G : Fin M × Fin M → Bool) : ℕ :=
    ∑ T ∈ P_set, (bad T false G + bad T true G)
  have h_sum_T : ∀ T ∈ P_set, ∀ col : Bool,
      (∑ G ∈ (univ : Finset (Fin M × Fin M → Bool)), bad T col G) * 2 ^ (( k + 1 ) * ( 2 * k + 1 )) =
        Fintype.card (Fin M × Fin M → Bool) := by
    intro T hT col
    have hTcard : T.card = t := (mem_powersetCard.mp hT).2
    have hord : (ordPairs T).card = (k + 1) * (2 * k + 1) := by
      have h2 := two_mul_card_ordPairs T
      rw [hTcard] at h2
      dsimp [t] at h2
      have h3 : 2 * (ordPairs T).card = 2 * ((k + 1) * (2 * k + 1)) := by
        calc 2 * (ordPairs T).card = (2 * k + 2) * (2 * k + 2 - 1) := h2
          _ = (2 * k + 2) * (2 * k + 1) := by rfl
          _ = 2 * ((k + 1) * (2 * k + 1)) := by ring
      omega
    have h_eq : ∑ G ∈ (univ : Finset (Fin M × Fin M → Bool)), bad T col G =
        (univ.filter (fun G : Fin M × Fin M → Bool => ∀ p ∈ ordPairs T, G p = (fun _ => col) p)).card := by
      simp only [bad, sum_boole, Nat.cast_id]
    rw [h_eq, ← hord]
    exact card_filter_eq_on_finset (ordPairs T) (fun _ => col)
  let K := (k + 1) * (2 * k + 1)
  have h_tot_mul : (∑ G ∈ (univ : Finset (Fin M × Fin M → Bool)), f G) * 2 ^ K =
      P_set.card * (2 * Fintype.card (Fin M × Fin M → Bool)) := by
    simp only [f]
    rw [sum_comm, sum_mul]
    have h_each : ∀ T ∈ P_set,
        (∑ x ∈ univ, (bad T false x + bad T true x)) * 2 ^ K =
          2 * Fintype.card (Fin M × Fin M → Bool) := by
      intro T hT
      rw [sum_add_distrib, add_mul, h_sum_T T hT false, h_sum_T T hT true, two_mul]
    rw [sum_congr rfl h_each, sum_const, smul_eq_mul]
  have h_P_lt : P_set.card * 2 < 2 ^ K := by
    have hcard : P_set.card = M.choose t := by
      simp [P_set, card_powersetCard]
    have hle : M.choose t ≤ M ^ t := choose_le_pow M t
    have hMt : M ^ t = 2 ^ (k * t) := by
      dsimp [M]
      rw [← pow_mul]
    have hlt_exp : k * t + 1 < K := by
      dsimp [t, K]
      nlinarith
    calc P_set.card * 2
        ≤ M ^ t * 2 := by rw [hcard]; exact Nat.mul_le_mul_right 2 hle
      _ = 2 ^ (k * t + 1) := by rw [hMt, pow_succ]
      _ < 2 ^ K := Nat.pow_lt_pow_right (by decide) hlt_exp
  have h_sum_lt : ∑ G ∈ (univ : Finset (Fin M × Fin M → Bool)), f G <
      (univ : Finset (Fin M × Fin M → Bool)).card := by
    rw [card_univ]
    have hpos : 0 < Fintype.card (Fin M × Fin M → Bool) := Fintype.card_pos
    have h_lt_mul : (∑ G ∈ univ, f G) * 2 ^ K < Fintype.card (Fin M × Fin M → Bool) * 2 ^ K := by
      rw [h_tot_mul]
      calc P_set.card * (2 * Fintype.card (Fin M × Fin M → Bool))
          = (P_set.card * 2) * Fintype.card (Fin M × Fin M → Bool) := by ring
        _ < 2 ^ K * Fintype.card (Fin M × Fin M → Bool) :=
            Nat.mul_lt_mul_of_pos_right h_P_lt hpos
        _ = Fintype.card (Fin M × Fin M → Bool) * 2 ^ K := by ring
    exact lt_of_mul_lt_mul_right h_lt_mul (Nat.zero_le _)
  obtain ⟨G, _, hG0⟩ := Finset.exists_eq_zero_of_sum_lt_card h_sum_lt
  refine ⟨G, fun T hTcard col => ?_⟩
  have hT_mem : T ∈ P_set := mem_powersetCard.mpr ⟨subset_univ T, hTcard⟩
  have h_bad0 : bad T col G = 0 := by
    have h_le : bad T false G + bad T true G ≤ f G :=
      single_le_sum (f := fun T => bad T false G + bad T true G) (fun _ _ => Nat.zero_le _) hT_mem
    rw [hG0] at h_le
    cases col <;> omega
  dsimp [bad] at h_bad0
  split_ifs at h_bad0 with hall
  push Not at hall
  obtain ⟨⟨x, y⟩, hxy_mem, hne⟩ := hall
  simp only [ordPairs, mem_filter, mem_product] at hxy_mem
  exact ⟨x, hxy_mem.1.1, y, hxy_mem.1.2, hxy_mem.2, hne⟩

/-- Greedy extraction: if in `D : Finset α`, no element `x` has two larger elements `y < z`
with `R x y` and `R x z`, and `2 * t ≤ D.card`, then `D` contains a subset `T` of size `t`
with `¬ R x y` for all `x < y` in `T`. -/
lemma exists_anti_subset_of_at_most_one {α : Type*} [LinearOrder α]
    (R : α → α → Prop) :
    ∀ (t : ℕ) (D : Finset α),
      (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x < y → y < z → R x y → R x z → False) →
      2 * t ≤ D.card →
      ∃ T ⊆ D, T.card = t ∧ ∀ x ∈ T, ∀ y ∈ T, x < y → ¬ R x y := by
  classical
  intro t
  induction t with
  | zero =>
    intro D _ _
    exact ⟨∅, empty_subset D, card_empty, fun x hx => False.elim (notMem_empty x hx)⟩
  | succ t ih =>
    intro D hD hcard
    have hne : D.Nonempty := card_pos.mp (by omega)
    let x := D.min' hne
    have hxD : x ∈ D := min'_mem D hne
    let D1 := D.erase x
    have hD1_sub : D1 ⊆ D := erase_subset x D
    have hD1_card : D1.card = D.card - 1 := card_erase_of_mem hxD
    have hx_lt : ∀ z ∈ D1, x < z := by
      intro z hz
      have hzD : z ∈ D := hD1_sub hz
      have hne_xz : x ≠ z := (ne_of_mem_erase hz).symm
      exact lt_of_le_of_ne (min'_le D z hzD) hne_xz
    have h_step : ∃ D' ⊆ D1, 2 * t ≤ D'.card ∧ ∀ z ∈ D', ¬ R x z := by
      by_cases hy : ∃ y0 ∈ D1, R x y0
      · obtain ⟨y0, hy0D1, hRxy0⟩ := hy
        refine ⟨D1.erase y0, erase_subset y0 D1, ?_, ?_⟩
        · have := card_erase_of_mem hy0D1
          omega
        · intro z hz hRxz
          have hzD1 : z ∈ D1 := erase_subset y0 D1 hz
          have hne_zy0 : z ≠ y0 := ne_of_mem_erase hz
          rcases lt_or_gt_of_ne hne_zy0 with hlt | hgt
          · exact hD x hxD z (hD1_sub hzD1) y0 (hD1_sub hy0D1) (hx_lt z hzD1) hlt hRxz hRxy0
          · exact hD x hxD y0 (hD1_sub hy0D1) z (hD1_sub hzD1) (hx_lt y0 hy0D1) hgt hRxy0 hRxz
      · push Not at hy
        exact ⟨D1, Subset.refl D1, by omega, hy⟩
    obtain ⟨D', hD'D1, hD'card, hD'no⟩ := h_step
    have hD'D : D' ⊆ D := hD'D1.trans hD1_sub
    obtain ⟨T', hT'D', hT'card, hT'anti⟩ :=
      ih D' (fun a ha b hb c hc => hD a (hD'D ha) b (hD'D hb) c (hD'D hc)) hD'card
    have hxT' : x ∉ T' := fun hxT => notMem_erase x D (hD'D1 (hT'D' hxT))
    refine ⟨insert x T', insert_subset_iff.mpr ⟨hxD, hT'D'.trans hD'D⟩, ?_, ?_⟩
    · rw [card_insert_of_notMem hxT', hT'card]
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | haT' <;> rcases mem_insert.mp hb with rfl | hbT'
      · exact False.elim (lt_irrefl _ hab)
      · exact hD'no b (hT'D' hbT')
      · exfalso
        exact lt_asymm hab (hx_lt a (hD'D1 (hT'D' haT')))
      · exact hT'anti a haT' b hbT' hab

end Erdos564
