import FormalConjecturesUtil

/-!
# Base Case $\alpha = 1$ for Erdős Problem 571

For $\alpha = 1$, we use the star graph $K_{1,2}$ on `Fin 3`, which is bipartite and satisfies
$\mathrm{ex}(n; K_{1,2}) = \lfloor n / 2 \rfloor = \Theta(n^1)$.
-/

open Filter SimpleGraph Finset

namespace Erdos571

/-- The star graph $K_{1,2}$ on `Fin 3` with center `0` and leaves `1, 2`. -/
def star2 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2))
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun v h => by fin_cases v <;> revert h <;> decide⟩

instance : DecidableRel star2.Adj := fun u v => by
  change Decidable ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)))
  infer_instance

lemma star2_isBipartite : star2.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v : Fin 3 => if v = 0 then (0 : Fin 2) else 1) ?_⟩
  intro u v hadj
  rcases hadj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

lemma degree_le_one_of_star2_free {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hfree : star2.Free H) (v : Fin n) : H.degree v ≤ 1 := by
  by_contra! hdeg
  rw [← card_neighborFinset_eq_degree, one_lt_card_iff] at hdeg
  rcases hdeg with ⟨w₁, w₂, hw₁, hw₂, hne⟩
  rw [mem_neighborFinset] at hw₁ hw₂
  apply hfree
  have hvw₁ : v ≠ w₁ := H.ne_of_adj hw₁
  have hvw₂ : v ≠ w₂ := H.ne_of_adj hw₂
  let f : Fin 3 → Fin n := ![v, w₁, w₂]
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals exact False.elim (by tauto)
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  intro a b hab
  rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact hw₁
  · exact hw₂
  · exact hw₁.symm
  · exact hw₂.symm

lemma extremalNumber_star2_le (n : ℕ) : extremalNumber n star2 ≤ n / 2 := by
  classical
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [← hcard, extremalNumber_le_iff]
  intro H _ hfree
  have hsum : ∑ v : Fin n, H.degree v ≤ n := by
    calc ∑ v : Fin n, H.degree v
      _ ≤ ∑ _v : Fin n, 1 := Finset.sum_le_sum fun v _ => degree_le_one_of_star2_free hfree v
      _ = n := by simp
  have h2 := H.sum_degrees_eq_twice_card_edges
  omega

/-- A matching graph on `Fin n` pairing `2*k` and `2*k + 1` whenever both are `< n`. -/
def matchingGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val / 2 = v.val / 2 ∧ u ≠ v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (n : ℕ) : DecidableRel (matchingGraph n).Adj := fun u v => by
  change Decidable (u.val / 2 = v.val / 2 ∧ u ≠ v)
  infer_instance

lemma matchingGraph_star2_free (n : ℕ) : star2.Free (matchingGraph n) := by
  rintro ⟨f⟩
  have h01 : (matchingGraph n).Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
  have h02 : (matchingGraph n).Adj (f 0) (f 2) := f.toHom.map_adj (by decide)
  have h12 : (f 1 : Fin n) ≠ f 2 := f.injective.ne (by decide)
  have hval01 : (f 0).val / 2 = (f 1).val / 2 := h01.1
  have hval02 : (f 0).val / 2 = (f 2).val / 2 := h02.1
  have hne01 : (f 0).val ≠ (f 1).val := Fin.val_ne_of_ne h01.2
  have hne02 : (f 0).val ≠ (f 2).val := Fin.val_ne_of_ne h02.2
  have hne12 : (f 1).val ≠ (f 2).val := Fin.val_ne_of_ne h12
  omega

lemma one_le_degree_matchingGraph {n : ℕ} (v : Fin n) (hv : v.val < 2 * (n / 2)) :
    1 ≤ (matchingGraph n).degree v := by
  rw [← card_neighborFinset_eq_degree, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  let u_val := if v.val % 2 = 0 then v.val + 1 else v.val - 1
  have hu_lt : u_val < n := by dsimp [u_val]; split_ifs <;> omega
  refine ⟨⟨u_val, hu_lt⟩, ?_⟩
  rw [mem_neighborFinset]
  refine ⟨?_, ?_⟩
  · dsimp [u_val]; split_ifs <;> omega
  · intro heq
    have hveq : v.val = u_val := congrArg Fin.val heq
    dsimp [u_val] at hveq
    split_ifs at hveq <;> omega

lemma div_two_le_extremalNumber_star2 (n : ℕ) : n / 2 ≤ extremalNumber n star2 := by
  classical
  have hfree := matchingGraph_star2_free n
  have hle := card_edgeFinset_le_extremalNumber hfree
  rw [Fintype.card_fin] at hle
  have h2 := (matchingGraph n).sum_degrees_eq_twice_card_edges
  let S : Finset (Fin n) := univ.filter (fun v : Fin n => v.val < 2 * (n / 2))
  have hsum_le : ∑ v ∈ S, 1 ≤ ∑ v : Fin n, (matchingGraph n).degree v := by
    calc ∑ v ∈ S, 1
      _ ≤ ∑ v ∈ S, (matchingGraph n).degree v := by
        refine Finset.sum_le_sum fun v hv => ?_
        rw [mem_filter] at hv
        exact one_le_degree_matchingGraph v hv.2
      _ ≤ ∑ v : Fin n, (matchingGraph n).degree v :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hS_card : #S = 2 * (n / 2) := by
    let emb : Fin (2 * (n / 2)) ↪ Fin n :=
      ⟨fun i => ⟨i.val, by omega⟩, fun a b (h : (⟨a.val, _⟩ : Fin n) = ⟨b.val, _⟩) =>
        Fin.ext (Fin.mk.inj h)⟩
    have : S = Finset.map emb univ := by
      ext v
      simp only [S, emb, mem_filter, mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hv
        exact ⟨⟨v.val, hv⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact i.isLt
    rw [this, card_map, card_fin]
  rw [sum_const, smul_eq_mul, mul_one, hS_card] at hsum_le
  omega

theorem erdos_571_alpha_eq_one :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ ((1 : ℚ) : ℝ)) := by
  refine ⟨3, star2, star2_isBipartite, ?_⟩
  simp only [Rat.cast_one, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun n => ?_⟩
    simp only [Real.norm_natCast, one_mul]
    exact_mod_cast (extremalNumber_star2_le n).trans (Nat.div_le_self n 2)
  · rw [Asymptotics.isBigO_iff]
    refine ⟨3, ?_⟩
    rw [Filter.eventually_atTop]
    refine ⟨2, fun n hn => ?_⟩
    simp only [Real.norm_natCast]
    have h1 := div_two_le_extremalNumber_star2 n
    have h2 : n ≤ 3 * (n / 2) := by omega
    have h3 : n ≤ 3 * extremalNumber n star2 := h2.trans (Nat.mul_le_mul_left 3 h1)
    exact_mod_cast h3

end Erdos571
