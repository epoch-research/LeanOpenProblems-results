import Submission.HeavyLocal713

/-! Charge inactive flags to low-degree anchors or to ordered wedges whose
endpoints have at most 147 common neighbors. Count active sandwiches in two
orders, by the anchors and by their middle edge. No regularization or
bipartition of the host graph is required. -/
namespace HeavyTag713
open SimpleGraph Finset
open scoped Classical
namespace Core
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem cycle_sum (f : V → V → V → ℕ) :
    ∑ x, ∑ y, ∑ z, f x y z = ∑ y, ∑ z, ∑ x, f x y z := by
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm

private theorem swap_pairs (f : V → V → V → V → ℕ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := calc
  _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := sum_congr rfl fun a _ => cycle_sum (f a)
  _ = _ := cycle_sum _

private theorem sum_common (x c : V) :
    ∑ r, bit (G.Adj r x) * bit (G.Adj r c) = (common G x c).card := by
  calc
    _ = ∑ r, bit (G.Adj x r ∧ G.Adj c r) := sum_congr rfl fun r _ => by
      rw [bit_and,G.adj_comm (u := x) (v := r),G.adj_comm (u := c) (v := r)]
    _ = _ := by rw [sum_bit]; congr 1; ext r; simp [common]

private theorem sum_holes (r x : V) :
    (holes G r x).card = ∑ c, bit (G.Adj r c) * bit ((common G x c).card ≤ 147) := by
  simp only [← bit_and, sum_bit, holes, neighborFinset_eq_filter, filter_filter]
  congr 1; ext a; simp

/-- Summing the damage of weak pairs over all adjacent flags costs at most `147 n²`. -/
theorem weak_wedges :
    ∑ r, ∑ x, bit (G.Adj r x) * (holes G r x).card ≤ 147 * Fintype.card V * Fintype.card V := calc
  _ = ∑ x, ∑ c, ∑ r, bit (G.Adj r x) * (bit (G.Adj r c) * bit ((common G x c).card ≤ 147)) := by
    simp only [sum_holes, mul_sum]; exact cycle_sum _
  _ = ∑ x, ∑ c, (common G x c).card * bit ((common G x c).card ≤ 147) := by
    simp only [← mul_assoc, ← sum_mul, sum_common]
  _ ≤ ∑ _x : V, ∑ _c : V, 147 := by
    apply sum_le_sum; intro x _; apply sum_le_sum; intro c _
    by_cases h : (common G x c).card ≤ 147 <;> simp [bit,h]
  _ = _ := by simp; ring

private def Inactive (D : ℕ) (r x : V) := G.Adj r x ∧ ¬Active G D r x

/-- Only `O(nD)` incident flags are inactive, for `n ≤ D²`. -/
private theorem inactive_mass (D : ℕ) (hD : 0 < D) (hn : Fintype.card V ≤ D * D) :
    mass (Inactive G D) ≤ Fintype.card V * (80 + 22*D) + 147 * Fintype.card V * D := by
  classical
  let A := 80 + 22*D
  let small r x := G.degree r ≤ A ∧ G.Adj r x
  let costly r x := G.Adj r x ∧ D < (holes G r x).card
  have low : mass small ≤ Fintype.card V * A := calc
    _ ≤ ∑ _r : V, A := by
      apply sum_le_sum; intro r _
      by_cases h : G.degree r ≤ A
      · simp [small,h,bit_degree]
      · simp [small,h]
    _ = _ := by simp
  have high : mass costly ≤ 147 * Fintype.card V * D := by
    apply Nat.le_of_mul_le_mul_right (hc := hD)
    calc
      mass costly * D ≤ ∑ r, ∑ x, bit (G.Adj r x) * (holes G r x).card := by
        simp only [mass,sum_mul]
        apply sum_le_sum; intro r _; apply sum_le_sum; intro x _
        by_cases h : costly r x
        · simpa only [bit,if_pos h,if_pos h.1,one_mul] using h.2.le
        · simp [bit,h]
      _ ≤ _ := weak_wedges G
      _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_left (147 * Fintype.card V) hn
  calc
    _ ≤ mass (fun r x => small r x ∨ costly r x) := mass_mono (by
      rintro r x ⟨h,ha⟩
      by_cases h' : G.degree r ≤ A
      · exact Or.inl ⟨h',h⟩
      · exact Or.inr ⟨h,lt_of_not_ge (fun hn => ha ⟨h,lt_of_not_ge h',hn⟩)⟩)
    _ ≤ _ := mass_or_le small costly
    _ ≤ _ := Nat.add_le_add low high

private noncomputable def incoming (D : ℕ) (x : V) := ∑ r, bit (Active G D r x)
private def Poor (D : ℕ) (x : V) := incoming G D x < D
private def Central (D : ℕ) (x y : V) := ¬Poor G D x ∧ G.Adj x y ∧ ¬Poor G D y

private theorem poor_mass (D : ℕ) :
    mass (fun x y => Poor G D x ∧ G.Adj x y) ≤ Fintype.card V * D + mass (Inactive G D) := by
  classical
  calc
    _ ≤ ∑ x, (D + ∑ r, bit (Inactive G D r x)) := by
      apply sum_le_sum; intro x _
      by_cases h : Poor G D x
      · simp only [h,true_and]
        have hdeg : ∑ y, bit (G.Adj x y) ≤ incoming G D x + ∑ r, bit (Inactive G D r x) := by
          simp only [incoming,← sum_add_distrib]
          apply sum_le_sum; intro r _
          by_cases h' : Active G D r x
          · simp [bit,Inactive,h',h'.1.symm]
          · simp [Inactive,h',G.adj_comm (u := x) (v := r), bit]
        exact hdeg.trans (Nat.add_le_add_right (le_of_lt h) _)
      · simp [h]
    _ = _ := by rw [sum_add_distrib]; simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mass]; rw [sum_comm]

private theorem central_le (hJ : J.Free G) (D : ℕ) (hD : 0 < D)
    (hn : 176 * Fintype.card V ≤ D * D) : mass (Central G D) ≤ G.edgeFinset.card := by
  classical
  apply Nat.le_of_mul_le_mul_left (hc := Nat.mul_pos hD hD)
  calc
    D * D * mass (Central G D) ≤ ∑ x, ∑ y, incoming G D x * (bit (G.Adj x y) * incoming G D y) := by
      simp only [mass, mul_sum]
      apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
      by_cases h : Central G D x y
      · have hx : D ≤ incoming G D x := Nat.le_of_not_lt h.1
        have hy : D ≤ incoming G D y := Nat.le_of_not_lt h.2.2
        simpa only [bit,if_pos h,if_pos h.2.1,one_mul,mul_one] using Nat.mul_le_mul hx hy
      · simp [bit,h]
    _ = ∑ r, ∑ t, mass (Sandwich G D r t) := by
      symm
      unfold mass
      rw [swap_pairs]
      simp only [Sandwich,bit_and,← mul_sum,← sum_mul,incoming]
    _ ≤ ∑ r, ∑ t, 44 * (G.degree r + G.degree t) :=
      sum_le_sum fun r _ => sum_le_sum fun t _ => sandwich_upper G hJ D r t
    _ = (176 * Fintype.card V) * G.edgeFinset.card := by
      simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,
        sum_degrees_eq_twice_card_edges]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hn

/-- A completely integral bound, also valid on an empty vertex type. -/
theorem skeleton_nat (hJ : J.Free G) :
    G.edgeFinset.card ≤ 2 * Fintype.card V * (80 + 170 * (16 * ((Fintype.card V).sqrt + 1))) := by
  classical
  let n := Fintype.card V
  let D := 16 * (n.sqrt + 1)
  have h₀ : n ≤ (n.sqrt + 1) * (n.sqrt + 1) := (Nat.lt_succ_sqrt n).le
  have hD : 0 < D := by dsimp [D]; positivity
  have hn : 176 * n ≤ D * D := calc
    _ ≤ 256 * ((n.sqrt+1)*(n.sqrt+1)) := Nat.mul_le_mul (by decide) h₀
    _ = _ := by dsimp only [D]; ring
  have iw := inactive_mass G D hD (show n ≤ D * D by omega)
  let p x y := Poor G D x ∧ G.Adj x y
  have pm : mass p ≤ n * D + mass (Inactive G D) := poor_mass G D
  have c := central_le G hJ D hD hn
  have split : mass G.Adj ≤ mass p + mass p + mass (Central G D) := calc
    _ ≤ mass (fun x y => (p x y ∨ p y x) ∨ Central G D x y) := mass_mono (by
      intro x y hxy
      by_cases hx : Poor G D x
      · exact Or.inl (Or.inl ⟨hx,hxy⟩)
      by_cases hy : Poor G D y
      · exact Or.inl (Or.inr ⟨hy,hxy.symm⟩)
      exact Or.inr ⟨hx,hxy,hy⟩)
    _ ≤ _ := mass_or_le _ _
    _ ≤ _ := by
      apply Nat.add_le_add_right
      exact (mass_or_le p _).trans_eq (by rw [mass_swap p])
  rw [mass_adj] at split
  change mass (Inactive G D) ≤ n * (80+22*D) + 147*n*D at iw
  change G.edgeFinset.card ≤ 2*n*(80+170*D)
  nlinarith only [iw,pm,c,split]

end Core

/-- Fixed absolute cost of forbidding the physical matching-split skeleton. -/
theorem J_free_edges {V : Type*} [Fintype V] (G : SimpleGraph V) (hJ : J.Free G) :
    (G.edgeFinset.card : ℝ) ≤ 12000 * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) := by
  classical
  let n := Fintype.card V
  have h : (G.edgeFinset.card : ℝ) ≤ 2 * (n : ℝ) * (80 + 170 * (16 * ((n.sqrt : ℝ) + 1))) := by
    exact_mod_cast Core.skeleton_nat G hJ
  change (G.edgeFinset.card : ℝ) ≤ 12000 * (n : ℝ) * Real.sqrt n
  by_cases hz : n = 0
  · simpa [hz] using h
  have h1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
  have h2 := Real.nat_sqrt_le_real_sqrt (a := n)
  have hn : 0 ≤ (n : ℝ) := by positivity
  nlinarith only [h, mul_nonneg hn (sub_nonneg.mpr h1), mul_nonneg hn (sub_nonneg.mpr h2),hn]

theorem extremalNumber_J_le (n : ℕ) :
    (extremalNumber n J : ℝ) ≤ 12000 * (n : ℝ) * Real.sqrt n := by
  classical
  rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg J (by positivity)).2
  intro G _ hJ
  simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using J_free_edges G hJ

theorem J_absolute_bound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (extremalNumber n J : ℝ) ≤ C * (n : ℝ) * Real.sqrt n :=
  ⟨12000, by norm_num, extremalNumber_J_le⟩

end HeavyTag713
