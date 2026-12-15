import Submission.Critical
import Submission.Three

/-! ## A necessary subgraph in any counterexample -/

open SimpleGraph Filter Asymptotics Topology

namespace Erdos713

variable {q k : ℕ} {G : SimpleGraph (Fin q)} {H : SimpleGraph (Fin k)} {α c : ℝ}

/-- An upper estimate works without assuming asymptotic equivalence for `H`. -/
lemma exponent_of_thick {U : Type*} {H : SimpleGraph U} (ht : ¬Thin H α) {a b C : ℕ} (hb : 0 < b)
    (hu : ∀ n : ℕ, 0 < n → extremalNumber n H ^ b ≤ C * n ^ a) : α*b ≤ a := by
  by_contra! h
  have hl : Tendsto (fun n : ℕ => ((C*n^a : ℕ) : ℝ) / (n:ℝ) ^ (α*b)) atTop (𝓝 0) := by
    apply tendsto_normalize_at_larger_power (c := C) h
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Nat.cast_mul,Nat.cast_pow,Real.rpow_natCast,mul_div_cancel_right₀ _ (by positivity)]
  have ht' : Tendsto (fun n : ℕ => ((extremalNumber n H : ℝ) / (n:ℝ)^α) ^ b)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
    · filter_upwards with n
      positivity
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [div_pow,Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hu n hn) (by positivity)
  apply ht
  have he := ht'.rpow_const (p := (b:ℝ)⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity)] at he
  exact he.congr fun n => Real.pow_rpow_inv_natCast (by positivity) hb.ne'

lemma rational_of_thick (ht : ¬Thin H α) {a b C : ℕ} (hb : 0 < b)
    (hu : ∀ n : ℕ, 0 < n → extremalNumber n H ^ b ≤ C * n ^ a)
    (hl : (a:ℝ) ≤ α*b) : α ∈ Set.range ((↑) : ℚ → ℝ) := by
  refine ⟨(a:ℚ)/b,?_⟩
  push_cast
  exact (div_eq_iff (by positivity)).mpr <| le_antisymm hl (exponent_of_thick ht hb hu)

/-- Each alternative has a matching integral-power upper bound and a
forbidden subgraph giving the matching lower bound. -/
def Sandwich (H : SimpleGraph (Fin k)) : Prop :=
  (hexGraph ⊑ H ∧ H ⊑ hexGraph) ∨ (squareGraph ⊑ H ∧ FewHigh H 2) ∨
    (cubeBiclique ⊑ H ∧ FewHigh H 3)

lemma Sandwich.rational (hs : Sandwich H) (ht : ¬Thin H α) (hj : H ⊑ G)
    (hc : 0 < c) (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α ∈ Set.range ((↑) : ℚ → ℝ) := by
  rcases hs with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩
  · apply rational_of_thick ht (a := 4) (b := 3) (C := 1000) (by decide)
    · exact fun n hn => (Nat.pow_le_pow_left g.extremalNumber_le 3).trans (hex_bound n hn)
    · simpa using lower_exponent_hex (h.trans hj) hc hf
  · apply rational_of_thick ht (by decide : 0 < 2) (fun n _ => few_high_bound (by decide) g n)
    norm_num
    exact lower_exponent_square (h.trans hj) hc hf
  · apply rational_of_thick ht (by decide : 0 < 3) (fun n _ => few_high_bound (by decide) g n)
    norm_num
    exact lower_exponent_cube (h.trans hj) hc hf

open scoped Classical in
lemma sandwich_of_small_side (h : Critical H α) (ha : 1 < α) (hs : SideLe 3 H) : Sandwich H := by
  obtain ⟨x⟩ := h.nonempty
  have he := (h.min_degree ha x).trans (H.degree_le_card_edgeFinset x)
  rcases three_core_cases he (h.min_degree ha) hs with h|h
  · obtain ⟨e⟩ := h
    exact Or.inl ⟨e.isContained,e.isContained'⟩
  exact Or.inr h

open scoped Classical in
/-- A purely finite list of tests on a subgraph. -/
structure Remaining (H : SimpleGraph (Fin k)) : Prop where
  bipartite : H.IsBipartite
  connected : H.Connected
  min_degree : ∀ x, 2 ≤ H.degree x
  order : 8 ≤ k
  sides : ¬SideLe 3 H
  outside : ¬Sandwich H
  no_split : ∀ x y, H.Adj x y ∨ x = y → ∀ A B C, Arm H x y A → Arm H x y B → Arm H x y C →
    Disjoint A B → Disjoint A C → Disjoint B C → False

/-- Any counterexample contains a connected, vertex- and edge-minimal obstruction
at the same scale that passes all the finite tests above. -/
theorem remaining_reduction (hb : G.IsBipartite) (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) (hi : α ∉ Set.range ((↑) : ℚ → ℝ)) :
    ∃ k ≤ q, ∃ J : SimpleGraph (Fin k), J ⊑ G ∧ Critical J α ∧ Remaining J := by
  classical
  obtain ⟨k,hk,J,hj,hb',ht,hcon,hd,hs⟩ := critical_reduction hb hα hc hf hi
  have ha : 1 < α := hα.1.lt_of_ne fun he => hi ⟨1, by push_cast; exact he⟩
  have ho : ¬Sandwich J := fun h => hi (h.rational ht.thick hj hc hf)
  have hn : ¬SideLe 3 J := fun h => ho (sandwich_of_small_side ht ha h)
  refine ⟨k,hk,J,hj,ht,hb',hcon,hd,?_,hn,ho,hs⟩
  by_contra! hk'
  exact hn (SideLe.of_order hb' (by omega))

/-- Rationality for all forbidden graphs with no remaining subgraph. -/
theorem rational_of_no_remaining (hb : G.IsBipartite)
    (h : ∀ k ≤ q, ∀ J : SimpleGraph (Fin k), J ⊑ G → ¬ Remaining J)
    (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α ∈ Set.range ((↑) : ℚ → ℝ) := by
  by_contra hi
  obtain ⟨k,hk,J,hj,_,hJ⟩ := remaining_reduction hb hα hc hf hi
  exact h k hk J hj hJ

end Erdos713
