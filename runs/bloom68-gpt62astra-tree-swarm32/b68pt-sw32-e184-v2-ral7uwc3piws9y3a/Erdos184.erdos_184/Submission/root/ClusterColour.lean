import FormalConjecturesUtil

/-! # A simultaneous vertex-colouring estimate for finite families of edge sets -/

open scoped BigOperators
open Finset

namespace Erdos184.Colour

variable {V J : Type*} [Fintype V] [DecidableEq V]

private lemma expect_prod_univ (f : V → Fin 5 → ℝ) :
    (𝔼 χ : V → Fin 5, ∏ v : V, f v (χ v)) = ∏ v : V, 𝔼 b : Fin 5, f v b := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_pi, Fintype.card_fin,
    ← Fintype.prod_sum, prod_div_distrib, Nat.cast_prod]

private lemma expect_prod_set (s : Finset V) (f : V → Fin 5 → ℝ) :
    (𝔼 χ : V → Fin 5, ∏ v ∈ s, f v (χ v)) = ∏ v ∈ s, 𝔼 b : Fin 5, f v b := by
  classical
  convert! expect_prod_univ (fun v b ↦ if v ∈ s then f v b else 1) using 1
  · simp only [prod_ite_mem, univ_inter]
  · have hr (v : V) : (𝔼 b : Fin 5, if v ∈ s then f v b else 1) =
        (if v ∈ s then (𝔼 b : Fin 5, f v b) else 1) := by
      by_cases hv : v ∈ s <;> simp [hv]
    simp only [hr, prod_ite_mem, univ_inter]

private def ind (a b : Fin 5) : ℝ := if a = b then 1 else 0

private lemma eind (a : Fin 5) : (𝔼 b : Fin 5, ind b a) = 1 / 5 := by
  norm_num [ind, expect_eq_sum_div_card]

private def X (e : V × V) (a b : Fin 5) (χ : V → Fin 5) : ℝ :=
  ind (χ e.1) a * ind (χ e.2) b

private lemma ex (e : V × V) (he : e.1 ≠ e.2) (a b : Fin 5) :
    (𝔼 χ : V → Fin 5, X e a b χ) = 1 / 25 := by
  have h := expect_prod_set ({e.1, e.2} : Finset V)
    (fun v z ↦ if v = e.1 then ind z a else ind z b)
  norm_num [X, he, Ne.symm he, eind] at h ⊢
  exact h

private lemma exx (e f : V × V) (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (h11 : e.1 ≠ f.1) (h12 : e.1 ≠ f.2) (h21 : e.2 ≠ f.1) (h22 : e.2 ≠ f.2)
    (a b : Fin 5) : (𝔼 χ : V → Fin 5, X e a b χ * X f a b χ) = (1 / 25)^2 := by
  have h := expect_prod_set ({e.1, e.2, f.1, f.2} : Finset V)
    (fun v z ↦ if v = e.1 ∨ v = f.1 then ind z a else ind z b)
  norm_num [X, he, hf, h11, h12, h21, h22, Ne.symm he, Ne.symm hf,
      Ne.symm h11, Ne.symm h12, Ne.symm h21, Ne.symm h22, eind, mul_assoc] at h ⊢
  exact h


private noncomputable def Y (e : V × V) (a b : Fin 5) (χ : V → Fin 5) : ℝ := X e a b χ - 1 / 25

private def incident (f : V × V) (v : V) : Prop := f.1 = v ∨ f.2 = v

private def touches (e f : V × V) : Prop := incident f e.1 ∨ incident f e.2

private lemma corr (e f : V × V) (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (h : ¬ touches e f) (a b : Fin 5) :
    (𝔼 χ : V → Fin 5, Y e a b χ * Y f a b χ) = 0 := by
  have hd : e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 := by
    simp only [touches, incident] at h
    grind
  have ht (χ : V → Fin 5) : Y e a b χ * Y f a b χ =
      (X e a b χ * X f a b χ - X e a b χ * (1 / 25) - X f a b χ * (1 / 25)) +
        (1 / 25)^2 := by unfold Y; ring
  simp_rw [ht, expect_add_distrib, expect_sub_distrib, ← expect_mul]
  rw [exx e f he hf hd.1 hd.2.1 hd.2.2.1 hd.2.2.2, ex e he, ex f hf, expect_const univ_nonempty]
  norm_num

private lemma corr_le (e f : V × V) (a b : Fin 5) :
    (𝔼 χ : V → Fin 5, Y e a b χ * Y f a b χ) ≤ 1 := by
  apply expect_le univ_nonempty
  intro χ _
  unfold Y X ind
  split_ifs <;> norm_num

/-- Number of ordered edges with vertex colours `a` and `b`, respectively. -/
def pairCount (E : Finset (V × V)) (χ : V → Fin 5) (a b : Fin 5) : ℕ :=
  (E.filter fun e ↦ χ e.1 = a ∧ χ e.2 = b).card

omit [Fintype V] [DecidableEq V] in
private lemma sumY (E : Finset (V × V)) (a b : Fin 5) (χ : V → Fin 5) :
    (pairCount E χ a b : ℝ) - E.card / 25 = ∑ e ∈ E, Y e a b χ := by
  have h (e : V × V) : X e a b χ = (if χ e.1 = a ∧ χ e.2 = b then 1 else 0) := by
    unfold X ind; split_ifs <;> simp_all
  simp_rw [Y, sum_sub_distrib, h, sum_boole, pairCount]
  simp; ring

private lemma count_second_moment (E : Finset (V × V))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (z : ℝ) (hdeg : ∀ v,
      ((E.filter fun f ↦ f.1 = v ∨ f.2 = v).card : ℝ) ≤ z) (a b : Fin 5) :
    (𝔼 χ : V → Fin 5, ((pairCount E χ a b : ℝ) - E.card / 25)^2) ≤ E.card * (2 * z) := by
  classical
  have ht (e : V × V) : ∑ f ∈ E, (if touches e f then (1:ℝ) else 0) ≤ 2 * z := by
    rw [sum_boole]
    have hh : E.filter (touches e) = (E.filter fun f ↦ f.1 = e.1 ∨ f.2 = e.1) ∪
        (E.filter fun f ↦ f.1 = e.2 ∨ f.2 = e.2) := by ext; simp [touches, incident]; grind
    rw [hh]
    have h' := card_union_le (E.filter fun f ↦ f.1 = e.1 ∨ f.2 = e.1)
      (E.filter fun f ↦ f.1 = e.2 ∨ f.2 = e.2)
    apply le_trans _ (by simpa only [two_mul] using add_le_add (hdeg e.1) (hdeg e.2))
    exact_mod_cast h'
  calc
    _ = 𝔼 χ : V → Fin 5, ∑ e ∈ E, ∑ f ∈ E, Y e a b χ * Y f a b χ := by
      apply expect_congr rfl
      intro χ _
      simp_rw [sumY, sq, sum_mul, mul_sum]
    _ = ∑ e ∈ E, ∑ f ∈ E, 𝔼 χ, Y e a b χ * Y f a b χ := by
      simp_rw [expect_sum_comm]
    _ ≤ ∑ e ∈ E, ∑ f ∈ E, (if touches e f then (1:ℝ) else 0) := by
      apply sum_le_sum; intro e he
      apply sum_le_sum; intro f hf
      split_ifs with h
      · exact corr_le _ _ _ _
      · rw [corr _ _ (hne _ he) (hne _ hf) h]
    _ ≤ ∑ _e ∈ E, 2 * z := sum_le_sum fun e _ ↦ ht e
    _ = _ := by simp


/-- Simultaneously balance the ordered colour pairs in all edge sets of a loopless
family, assuming every vertex sees only a sufficiently small fraction of any one set. -/
theorem exists_balanced_pair_colouring [Fintype J]
    (E : J → Finset (V × V)) (α ε : ℝ) (ha : 0 ≤ α) (hε : 0 < ε)
    (hne : ∀ j, ∀ e ∈ E j, e.1 ≠ e.2)
    (hdeg : ∀ j v, (((E j).filter fun f ↦ f.1 = v ∨ f.2 = v).card : ℝ) ≤ α * (E j).card)
    (hsize : 50 * Fintype.card J * α < ε^2) :
    ∃ χ : V → Fin 5, ∀ j a b,
      |(pairCount (E j) χ a b : ℝ) - (E j).card / 25| ≤ ε * (E j).card := by
  classical
  let d (j : J) := ((E j).card : ℝ)
  let T (χ : V → Fin 5) (j : J) (a b : Fin 5) :=
    ((pairCount (E j) χ a b : ℝ) - d j / 25)^2 / (d j)^2
  have ht (j : J) (a b : Fin 5) : (𝔼 χ, T χ j a b) ≤ 2 * α := by
    by_cases hzero : d j = 0
    · simp only [T, hzero, zero_pow (by decide : 2 ≠ 0), div_zero, expect_const_zero]
      positivity
    · simp only [T, ← expect_div]
      rw [div_le_iff₀ (sq_pos_of_ne_zero hzero)]
      change (𝔼 χ : V → Fin 5, ((pairCount (E j) χ a b : ℝ) - (E j).card / 25)^2) ≤ _
      apply (count_second_moment (E j) (hne j) (α * d j) (hdeg j) a b).trans
      dsimp only [d]; ring_nf; rfl
  have htot : (𝔼 χ, ∑ j, ∑ a, ∑ b, T χ j a b) < ε^2 := by
    calc
      _ = ∑ j, ∑ a, ∑ b, 𝔼 χ, T χ j a b := by simp_rw [expect_sum_comm]
      _ ≤ ∑ _j : J, ∑ _a : Fin 5, ∑ _b : Fin 5, 2 * α := by
        apply sum_le_sum; intro j _; apply sum_le_sum; intro a _; apply sum_le_sum; intro b _
        exact ht j a b
      _ = 50 * Fintype.card J * α := by simp; ring
      _ < _ := hsize
  obtain ⟨χ, -, hχ⟩ := exists_lt_of_expect_lt univ_nonempty htot
  refine ⟨χ, ?_⟩
  intro j a b
  have hT (j : J) (a b : Fin 5) : 0 ≤ T χ j a b := by dsimp only [T]; positivity
  have hb := single_le_sum (f := fun z ↦ T χ j a z) (fun i _ ↦ hT j a i) (mem_univ b)
  have hσ (j : J) (a : Fin 5) : 0 ≤ ∑ b, T χ j a b := sum_nonneg fun b _ ↦ hT _ _ _
  have ha' := single_le_sum (f := fun z ↦ ∑ b, T χ j z b) (fun i _ ↦ hσ j i) (mem_univ a)
  have hj := single_le_sum (f := fun z ↦ ∑ a, ∑ b, T χ z a b)
    (fun z _ ↦ sum_nonneg fun i _ ↦ hσ z i) (mem_univ j)
  have hh : T χ j a b < ε ^ 2 := (hb.trans (ha'.trans hj)).trans_lt hχ
  rcases (E j).eq_empty_or_nonempty with hzero | hpos
  · simp [hzero, pairCount]
  have hm : 0 < d j := by dsimp only [d]; exact_mod_cast hpos.card_pos
  have hh' := (div_lt_iff₀ (sq_pos_of_pos hm)).mp hh
  change ((pairCount (E j) χ a b : ℝ) - d j / 25)^2 < ε^2 * (d j)^2 at hh'
  change |_ - d j / 25| ≤ ε * d j
  rw [← mul_pow] at hh'
  exact (abs_lt.mpr (abs_lt_of_sq_lt_sq' hh' (by positivity))).le


/-- Number of edges with the given unordered pair of colours. -/
def crossCount (E : Finset (V × V)) (χ : V → Fin 5) (a b : Fin 5) : ℕ :=
  (E.filter fun e ↦ (χ e.1 = a ∧ χ e.2 = b) ∨ (χ e.1 = b ∧ χ e.2 = a)).card

omit [Fintype V] [DecidableEq V] in
lemma crossCount_eq (E : Finset (V × V)) (χ : V → Fin 5) {a b : Fin 5} (hab : a ≠ b) :
    crossCount E χ a b = pairCount E χ a b + pairCount E χ b a := by
  classical
  unfold crossCount pairCount
  have hu : E.filter (fun e ↦ χ e.1 = a ∧ χ e.2 = b ∨ χ e.1 = b ∧ χ e.2 = a) =
    (E.filter fun e ↦ χ e.1 = a ∧ χ e.2 = b) ∪ (E.filter fun e ↦ χ e.1 = b ∧ χ e.2 = a) := by
    ext e; simp; grind
  rw [hu, card_union_of_disjoint]
  exact disjoint_filter.mpr (by grind)

/-- The five-colour version used for reservations: each monochromatic bin is at most
five percent and each distinct unordered pair accounts for at least seven percent. -/
theorem five_colour_capacity [Fintype J] (E : J → Finset (V × V)) (α : ℝ) (ha : 0 ≤ α)
    (hne : ∀ j, ∀ e ∈ E j, e.1 ≠ e.2)
    (hdeg : ∀ j v, (((E j).filter fun f ↦ f.1 = v ∨ f.2 = v).card : ℝ) ≤ α * (E j).card)
    (hsize : 2000000 * Fintype.card J * α < 1) :
    ∃ χ : V → Fin 5, ∀ j,
      (∀ a, 100 * pairCount (E j) χ a a ≤ 5 * (E j).card) ∧
      (∀ a b, a ≠ b → 7 * (E j).card ≤ 100 * crossCount (E j) χ a b) := by
  obtain ⟨χ, hχ⟩ := exists_balanced_pair_colouring E α (1 / 200) ha (by norm_num) hne hdeg (by linarith)
  refine ⟨χ, fun j ↦ ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩⟩
  · have h := (abs_le.mp (hχ j a a)).2
    exact_mod_cast (show (100:ℝ) * (pairCount (E j) χ a a : ℝ) ≤ 5 * (E j).card by linarith)
  · rw [crossCount_eq _ _ hab]
    have h₁ := (abs_le.mp (hχ j a b)).1
    have h₂ := (abs_le.mp (hχ j b a)).1
    exact_mod_cast (show (7:ℝ) * (E j).card ≤
      100 * ((pairCount (E j) χ a b : ℝ) + pairCount (E j) χ b a) by linarith)

end Erdos184.Colour
