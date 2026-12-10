import Submission.Proof713.Rich713.Defs

/-!
# Dense seven-tuples of directions

Count all ordered tuples, weighted by the size of their common core. The pair
marginals of this count with the core weight removed are uniform. This lets us
charge a tuple for collisions, large codegrees and large cross sums.
-/

open SimpleGraph Finset Filter Function Erdos713.Seq
open scoped Classical

noncomputable section
namespace Erdos713.Rich

private lemma sum_core {V : Type*} [Fintype V] (G : SimpleGraph V) (K : ℕ) :
    (∑ a : I → V, ((core G K a).card : ℝ)) =
      ∑ p, ((row G K p).card : ℝ) ^ 7 := by
  simp_rw [core, natCast_card_filter]
  rw [sum_comm]
  apply Fintype.sum_congr
  intro p
  rw [sum_boole (fun a : I → V => ∀ i, a i ∈ row G K p) univ]
  have h : (univ.filter fun a : I → V => ∀ i, a i ∈ row G K p) =
      Fintype.piFinset (fun _ : I => row G K p) := by ext; simp
  rw [h, Fintype.card_piFinset_const, Nat.cast_pow]

private lemma total_core_lower {n : ℕ} (G : SimpleGraph (Fin n)) (K : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (hn : 0 < (n : ℝ))
    (hmass : ρ * n ^ 2 ≤ (mass G K : ℝ)) :
    ρ ^ 7 * (n : ℝ) ^ 8 ≤ ∑ a : I → Fin n, ((core G K a).card : ℝ) := by
  rw [sum_core]
  calc
    _ = (ρ * n ^ 2) ^ 7 / (n : ℝ) ^ 6 := by field_simp
    _ ≤ (mass G K : ℝ) ^ 7 / (n : ℝ) ^ 6 := by gcongr
    _ ≤ _ := by
      simpa [mass] using pow_sum_div_card_le_sum_pow
        (s := univ) (f := fun p => ((row G K p).card : ℝ)) (by intros; positivity) 6

/-- The fiber of prescribing two different coordinates has five free coordinates. -/
private lemma pair_fiber {n : ℕ} {i j : I} (hij : i ≠ j) (x y : Fin n) :
    (univ.filter fun a : I → Fin n => (a i, a j) = (x, y)).card = n ^ 5 := by
  let s : I → Finset (Fin n) := update (fun _ => univ) i {x}
  have hpi : Fintype.piFinset s = univ.filter (fun a : I → Fin n => a i = x) := by
    simpa [s] using Fintype.piFinset_update_singleton_eq_filter_piFinset_eq
      (fun _ : I => (univ : Finset (Fin n))) i (mem_univ x)
  have hf : (univ.filter fun a : I → Fin n => (a i, a j) = (x, y)) =
      (Fintype.piFinset s).filter fun a => a j = y := by rw [hpi]; ext; simp
  have hy : y ∈ s j := by simp [s, hij.symm]
  have hi : i ∈ univ.erase j := by simp [hij]
  rw [hf, Fintype.card_filter_piFinset_eq_of_mem s j hy,
    ← mul_prod_erase _ (fun k => (s k).card) hi]
  have hs : (s i).card = 1 := by simp [s]
  rw [hs, one_mul]
  calc
    _ = ∏ _k ∈ (univ.erase j).erase i, n := by
      apply prod_congr rfl
      intro k hk
      simp [s, (mem_erase.mp hk).1]
    _ = n ^ 5 := by simp [I, card_erase_of_mem hi, card_erase_of_mem (mem_univ j)]

private lemma sum_pair {n : ℕ} (w : Fin n → Fin n → ℝ) {i j : I} (hij : i ≠ j) :
    (∑ a : I → Fin n, w (a i) (a j)) = (n : ℝ) ^ 5 * ∑ x, ∑ y, w x y := by
  calc
    _ = ∑ z : Fin n × Fin n, ∑ _a ∈ univ.filter (fun a : I → Fin n => (a i, a j) = z),
        w z.1 z.2 :=
      (sum_fiberwise' univ (fun a : I → Fin n => (a i, a j)) (fun z => w z.1 z.2)).symm
    _ = _ := by simp [Fintype.sum_prod_type, pair_fiber hij, nsmul_eq_mul, mul_sum]

private def charge {n : ℕ} (w : Fin n → Fin n → ℝ) (a : I → Fin n) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, w (a i) (a j)

private lemma total_charge {n : ℕ} (w : Fin n → Fin n → ℝ) :
    (∑ a : I → Fin n, charge w a) = 42 * (n : ℝ) ^ 5 * ∑ x, ∑ y, w x y := by
  unfold charge
  rw [sum_comm]
  calc
    _ = ∑ i : I, ∑ j ∈ univ.erase i, ∑ a : I → Fin n, w (a i) (a j) :=
      Fintype.sum_congr _ _ fun _ => sum_comm
    _ = ∑ i : I, ∑ _j ∈ univ.erase i, (n : ℝ) ^ 5 * ∑ x, ∑ y, w x y := by
      apply Fintype.sum_congr
      intro i
      exact sum_congr rfl fun _ hj => sum_pair w (mem_erase.mp hj).1.symm
    _ = _ := by simp [I, card_erase_of_mem, nsmul_eq_mul]; ring

section GraphEstimates
variable {V : Type*} [Fintype V]

private lemma sum_nbr (G : SimpleGraph V) (f : V → ℝ) :
    (∑ a, ∑ r ∈ nbr G a, f r) = ∑ r, ((nbr G r).card : ℝ) * f r := by
  calc
    _ = ∑ a : V, ∑ r : V, if a ∈ nbr G r then f r else 0 := by
      apply Fintype.sum_congr
      intro a
      rw [← sum_filter]
      congr 1
      ext r
      simp [G.adj_comm r a]
    _ = ∑ r : V, ∑ a : V, if a ∈ nbr G r then f r else 0 := sum_comm
    _ = _ := by simp only [← sum_filter, filter_univ_mem, sum_const, nsmul_eq_mul]

private lemma sum_cd (G : SimpleGraph V) :
    (∑ a, ∑ b, (cd G a b : ℝ)) = ∑ r, ((nbr G r).card : ℝ) * (nbr G r).card := by
  have h (a b : V) : (cd G a b : ℝ) = ∑ r ∈ nbr G a, if b ∈ nbr G r then 1 else 0 := by
    rw [sum_boole]
    unfold cd
    congr 2
    ext r
    simp [G.adj_comm r b]
  simp_rw [h]
  calc
    _ = ∑ a, ∑ r ∈ nbr G a, ∑ b : V, if b ∈ nbr G r then (1 : ℝ) else 0 :=
      Fintype.sum_congr _ _ fun _ => sum_comm
    _ = _ := by simp only [sum_boole, filter_univ_mem]; exact sum_nbr G _

private def tailEntry (G : SimpleGraph V) (T : ℕ) (r s : V) : ℕ :=
  if r ≠ s ∧ T < cd G r s then cd G r s else 0

private lemma sum_cross (G : SimpleGraph V) (T : ℕ) :
    (∑ a, ∑ b, (cross G T a b : ℝ)) =
      ∑ r, ∑ s, (((nbr G r).card : ℝ) * (nbr G s).card) * tailEntry G T r s := by
  have h (a b : V) : (cross G T a b : ℝ) =
      ∑ r ∈ nbr G a, ∑ s ∈ nbr G b, (tailEntry G T r s : ℝ) := by
    simp only [cross, tailEntry, Nat.cast_sum]
  simp_rw [h]
  calc
    _ = ∑ a, ∑ r ∈ nbr G a, ∑ b, ∑ s ∈ nbr G b, (tailEntry G T r s : ℝ) :=
      Fintype.sum_congr _ _ fun _ => sum_comm
    _ = _ := by simp_rw [sum_nbr, mul_sum, mul_assoc]

end GraphEstimates

private lemma graph_bounds {n : ℕ} (G : SimpleGraph (Fin n)) (T : ℕ) {M : ℝ} (hM : 0 < M)
    (hcap : ∀ x, ((nbr G x).card : ℝ) ≤ M * Real.sqrt n) :
    (∑ a, ∑ b, (cd G a b : ℝ)) ≤ M ^ 2 * n ^ 2 ∧
    (∑ a, ∑ b, (cross G T a b : ℝ)) ≤ M ^ 2 * n * (tail G T : ℝ) := by
  have hp (x y : Fin n) : ((nbr G x).card : ℝ) * (nbr G y).card ≤ M ^ 2 * n := calc
    _ ≤ (M * Real.sqrt n) * (M * Real.sqrt n) := by gcongr <;> apply hcap
    _ = M ^ 2 * n := by rw [← sq, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [sum_cd]
    calc
      _ ≤ ∑ _ : Fin n, M ^ 2 * n := sum_le_sum fun r _ => hp r r
      _ = _ := by simp [nsmul_eq_mul]; ring
  · rw [sum_cross]
    calc
      _ ≤ ∑ r, ∑ s, (M ^ 2 * n) * (tailEntry G T r s : ℝ) :=
        sum_le_sum fun r _ => sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_right (hp r s) (by positivity)
      _ = _ := by simp only [tail, tailEntry, Nat.cast_sum, mul_sum]

/-- Averaging core size minus the total pair charge times the maximum core size. -/
private lemma choose_tuple {n : ℕ} (G : SimpleGraph (Fin n)) (K : ℕ)
    (w : Fin n → Fin n → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    {α b d : ℝ} (hn : 0 < (n : ℝ)) (hα : 0 < α) (hroom : α + 42 * d < b)
    (hmass : b * n ^ 8 ≤ ∑ a : I → Fin n, ((core G K a).card : ℝ))
    (hcost : (∑ x, ∑ y, w x y) ≤ d * n ^ 2) :
    ∃ a : I → Fin n, α * n ≤ ((core G K a).card : ℝ) ∧
      ∀ i j, i ≠ j → w (a i) (a j) < 1 := by
  have hlt : (∑ a : I → Fin n, (α * n + n * charge w a)) <
      ∑ a : I → Fin n, ((core G K a).card : ℝ) := calc
    _ = (n : ℝ) ^ 7 * (α * n) + n * (42 * (n : ℝ) ^ 5 * ∑ x, ∑ y, w x y) := by
      simp [sum_add_distrib, ← mul_sum, total_charge, I, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 7 * (α * n) + n * (42 * (n : ℝ) ^ 5 * (d * n ^ 2)) := by gcongr
    _ = (α + 42 * d) * n ^ 8 := by ring
    _ < b * n ^ 8 := mul_lt_mul_of_pos_right hroom (by positivity)
    _ ≤ _ := hmass
  obtain ⟨a, -, ha⟩ := exists_lt_of_sum_lt hlt
  have hnonneg : 0 ≤ charge w a := sum_nonneg fun i _ => sum_nonneg fun j _ => hw (a i) (a j)
  have hsize : ((core G K a).card : ℝ) ≤ n := by
    exact_mod_cast (card_le_univ (core G K a)).trans_eq (Fintype.card_fin n)
  have hone : charge w a < 1 := by
    by_contra! H
    linarith only [mul_le_mul_of_nonneg_left H hn.le, mul_pos hα hn, ha, hsize]
  refine ⟨a, by linarith only [ha, mul_nonneg hn.le hnonneg], ?_⟩
  intro i j hij
  calc
    w (a i) (a j) ≤ ∑ k ∈ univ.erase i, w (a i) (a k) :=
      single_le_sum (fun k _ => hw (a i) (a k)) (by simp [hij.symm])
    _ ≤ charge w a := single_le_sum (fun k _ => sum_nonneg fun l _ => hw (a k) (a l)) (mem_univ i)
    _ < 1 := hone

private def pairCost {n : ℕ} (G : SimpleGraph (Fin n)) (K0 T : ℕ) (η : ℝ) (x y : Fin n) : ℝ :=
  (if x = y then 1 else 0) + (cd G x y : ℝ) / K0 + (cross G T x y : ℝ) / (η * n)

private lemma sum_pairCost_le {n : ℕ} (G : SimpleGraph (Fin n)) (K0 T : ℕ) {M η δ : ℝ}
    (hM : 0 < M) (hK : 0 < (K0 : ℝ)) (hηn : 0 < η * n)
    (hdiag : (n : ℝ) ≤ δ * n ^ 2) (hcut : M ^ 2 ≤ δ * K0)
    (hcap : ∀ x, ((nbr G x).card : ℝ) ≤ M * Real.sqrt n)
    (htail : (tail G T : ℝ) ≤ δ * η / M ^ 2 * n ^ 2) :
    (∑ x, ∑ y, pairCost G K0 T η x y) ≤ (3 * δ) * n ^ 2 := by
  obtain ⟨hc, hx⟩ := graph_bounds G T hM hcap
  have hcd : (∑ x, ∑ y, (cd G x y : ℝ)) / K0 ≤ δ * n ^ 2 := (div_le_iff₀ hK).2 <| calc
    _ ≤ M ^ 2 * n ^ 2 := hc
    _ ≤ (δ * K0) * n ^ 2 := by gcongr
    _ = _ := by ring
  have hcross : (∑ x, ∑ y, (cross G T x y : ℝ)) / (η * n) ≤ δ * n ^ 2 :=
    (div_le_iff₀ hηn).2 <| calc
      _ ≤ M ^ 2 * n * (tail G T : ℝ) := hx
      _ ≤ M ^ 2 * n * (δ * η / M ^ 2 * n ^ 2) := by gcongr
      _ = _ := by field_simp
  have hcoll : (∑ x : Fin n, ∑ y : Fin n, if x = y then (1 : ℝ) else 0) = n := by simp
  calc
    _ = n + (∑ x, ∑ y, (cd G x y : ℝ)) / K0 + (∑ x, ∑ y, (cross G T x y : ℝ)) / (η * n) := by
      simp only [pairCost, sum_add_distrib, ← sum_div, hcoll]
    _ ≤ _ := by linarith only [hdiag, hcd, hcross]

private lemma clean_of_cost_lt_one {n : ℕ} {G : SimpleGraph (Fin n)} {K0 T : ℕ} {η : ℝ}
    (hK : 0 < (K0 : ℝ)) (hηn : 0 < η * n) {x y : Fin n} (h : pairCost G K0 T η x y < 1) :
    x ≠ y ∧ cd G x y ≤ K0 ∧ (cross G T x y : ℝ) ≤ η * n := by
  have hcd : 0 ≤ (cd G x y : ℝ) / K0 := by positivity
  have hx : 0 ≤ (cross G T x y : ℝ) / (η * n) := div_nonneg (by positivity) hηn.le
  unfold pairCost at h
  have hne : x ≠ y := by
    intro he
    rw [if_pos he] at h
    linarith only [h, hcd, hx]
  rw [if_neg hne, zero_add] at h
  refine ⟨hne, ?_, ?_⟩
  · have hc := (div_lt_one hK).1 (show (cd G x y : ℝ) / K0 < 1 by linarith only [h, hx])
    exact_mod_cast hc.le
  · exact ((div_lt_one hηn).1 (by linarith only [h, hcd])).le

/-- A dense row relation admits seven distinct directions with a linear common
core, bounded pairwise codegrees and arbitrarily small normalized cross sums.
The core density is chosen before the cross tolerance. -/
theorem directions {M ρ : ℝ} (hM : 0 < M) (hr : 0 < ρ) :
    ∃ α : ℝ, 0 < α ∧ ∀ η : ℝ, 0 < η → ∃ K0 : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (K T : ℕ),
        (∀ x, ((nbr G x).card : ℝ) ≤ M * Real.sqrt n) →
        ρ * n ^ 2 ≤ (mass G K : ℝ) → (tail G T : ℝ) ≤ ε * n ^ 2 →
        ∃ a : I ↪ Fin n, α * n ≤ ((core G K a).card : ℝ) ∧
          ∀ i j, i ≠ j → cd G (a i) (a j) ≤ K0 ∧ (cross G T (a i) (a j) : ℝ) ≤ η * n := by
  let α : ℝ := ρ ^ 7 / 2
  let δ : ℝ := ρ ^ 7 / 400
  have hα : 0 < α := by dsimp [α]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨α, hα, ?_⟩
  intro η hη
  obtain ⟨K0, hK0⟩ := exists_nat_gt (M ^ 2 / δ)
  have hK : 0 < (K0 : ℝ) := lt_trans (by positivity) hK0
  have hcut : M ^ 2 ≤ δ * K0 := by simpa [mul_comm] using ((div_lt_iff₀ hδ).1 hK0).le
  refine ⟨K0, δ * η / M ^ 2, by positivity, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro G K T hcap hmass htail
  have hdn : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hnpos : 0 < (n : ℝ) := lt_trans (by positivity) hdn
  have hdiag : (n : ℝ) ≤ δ * n ^ 2 := calc
    _ = 1 * (n : ℝ) := by ring
    _ ≤ ((n : ℝ) * δ) * n := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hδ).1 hdn).le hnpos.le
    _ = _ := by ring
  have hcost := sum_pairCost_le G K0 T hM hK (mul_pos hη hnpos) hdiag hcut hcap htail
  have hw (x y : Fin n) : 0 ≤ pairCost G K0 T η x y := by
    unfold pairCost
    split_ifs <;> positivity
  have hroom : α + 42 * (3 * δ) < ρ ^ 7 := by
    dsimp [α, δ]; linarith only [pow_pos hr 7]
  obtain ⟨a, ha, hpair⟩ := choose_tuple G K _ hw hnpos hα hroom (total_core_lower G K hr hnpos hmass) hcost
  have good (i j : I) (hij : i ≠ j) := clean_of_cost_lt_one hK (mul_pos hη hnpos) (hpair i j hij)
  have hinj : Injective a := by
    intro i j he
    by_contra hij
    exact (good i j hij).1 he
  exact ⟨⟨a, hinj⟩, ha, fun i j hij => (good i j hij).2⟩

end Erdos713.Rich
