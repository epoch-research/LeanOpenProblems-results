import Submission.EG.ColorTails

/-!
# Own-color neighborhood counts and collisions in the same coloring

`exists_branch_coloring` allows different sets of vertices for the minimum-degree
and maximum-degree requirements. The collision indices can record the exterior
vertex as well as the two interior ends, and need not have disjoint supports.
-/

namespace EG.Color
noncomputable section
open Finset
open scoped BigOperators

variable {V K ι : Type*}

theorem dependsOn_colorCount (S : Finset V) (a : K) : DependsOn (colorCount S a) S := by
  classical
  intro c d h
  exact congrArg Finset.card (filter_congr fun v hv => by simp only [h v hv])

variable [Fintype V] [DecidableEq V] [Fintype K] [Nonempty K]

/-- Transfer *any* fixed-color bound to the vertex's own color, without multiplying
its failure probability by the palette size. The vertex must not be its own neighbor. -/
theorem prob_ownColor_le (v : V) (S : Finset V) (hv : v ∉ S) (Q : ℕ → Prop) {u : ℝ}
    (h : ∀ a : K, prob (fun c => Q (colorCount S a c)) ≤ u) :
    prob (fun c : V → K => Q (colorCount S (c v) c)) ≤ u := by
  let P (a : K) (c : V → K) := Q (colorCount S a c)
  rw [prob_at_color v hv P (fun a _ _ h => congrArg Q (dependsOn_colorCount S a h))]
  calc
    _ ≤ ∑ _a : K, (1 / (Fintype.card K : ℝ)) * u := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (h a) (by positivity)
    _ = u := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp

/-- A minimum bound at good vertices. `l` is a lower bound on their expected degree. -/
theorem prob_ownColor_lower (v : V) (S : Finset V) (hv : v ∉ S) {l : ℝ}
    (hl : l ≤ S.card / (Fintype.card K : ℝ)) :
    prob (fun c : V → K => (colorCount S (c v) c : ℝ) < l / 2) ≤ Real.exp (-l / 8) := by
  apply prob_ownColor_le v S hv (fun k => (k : ℝ) < l / 2)
  intro a
  apply (prob_mono (Q := fun c => (colorCount S a c : ℝ) ≤ S.card / (Fintype.card K : ℝ) / 2)
    (fun _ hx => hx.le.trans (by linarith))).trans
  exact (chernoff_color S a).lower_half.trans (Real.exp_le_exp.mpr (by linarith))

/-- A maximum bound valid even for vertices of low degree: the exponent uses the
common upper bound `u` on expected degree. -/
theorem prob_ownColor_upper (v : V) (S : Finset V) (hv : v ∉ S) {u : ℝ}
    (hu : S.card / (Fintype.card K : ℝ) ≤ u) :
    prob (fun c : V → K => 2 * u < (colorCount S (c v) c : ℝ)) ≤ Real.exp (-u / 8) := by
  apply prob_ownColor_le v S hv (fun k => 2 * u < (k : ℝ))
  intro a
  exact (prob_mono (Q := fun c => 2 * u ≤ (colorCount S a c : ℝ)) (fun _ hx => hx.le)).trans
    ((chernoff_color S a).upper_double_of_le hu)

/-- Simultaneous good-vertex minimum own-color degree, maximum own-color degree,
and few collisions. `l,u` bound the expected degrees after division by `#K`;
`B` is the collision budget. The only global condition is the displayed scalar sum. -/
theorem exists_branch_coloring (G H : Finset V) (N : V → Finset V)
    (hn : ∀ v ∈ G ∪ H, v ∉ N v) {l u B : ℝ}
    (hl : ∀ v ∈ G, l ≤ (N v).card / (Fintype.card K : ℝ))
    (hu : ∀ v ∈ H, (N v).card / (Fintype.card K : ℝ) ≤ u)
    (I : Finset ι) (x y : ι → V) (hne : ∀ i ∈ I, x i ≠ y i) (hB : 0 < B)
    (hbudget : G.card * Real.exp (-l / 8) + H.card * Real.exp (-u / 8) +
      I.card / (Fintype.card K : ℝ) / B < 1) :
    ∃ c : V → K, (∀ v ∈ G, l / 2 ≤ (colorCount (N v) (c v) c : ℝ)) ∧
      (∀ v ∈ H, (colorCount (N v) (c v) c : ℝ) ≤ 2 * u) ∧
      (hits I (fun i c => c (x i) = c (y i)) c : ℝ) < B := by
  let low (c : V → K) := ∃ v ∈ G, (colorCount (N v) (c v) c : ℝ) < l / 2
  let high (c : V → K) := ∃ v ∈ H, 2 * u < (colorCount (N v) (c v) c : ℝ)
  let many (c : V → K) := B ≤ (hits I (fun i c => c (x i) = c (y i)) c : ℝ)
  have hlow : prob low ≤ G.card * Real.exp (-l / 8) :=
    prob_exists_le_card_mul G _ fun v hv => prob_ownColor_lower v (N v)
      (hn v (mem_union_left H hv)) (hl v hv)
  have hhigh : prob high ≤ H.card * Real.exp (-u / 8) :=
    prob_exists_le_card_mul H _ fun v hv => prob_ownColor_upper v (N v)
      (hn v (mem_union_right G hv)) (hu v hv)
  have hmany : prob many ≤ I.card / (Fintype.card K : ℝ) / B := prob_many_collisions I x y hne hB
  have hbad : prob (fun c => (low c ∨ high c) ∨ many c) < 1 :=
    (prob_or_le _ _).trans_lt ((add_le_add ((prob_or_le low high).trans (add_le_add hlow hhigh))
      hmany).trans_lt hbudget)
  obtain ⟨c, hc⟩ := exists_not_of_prob_lt_one hbad
  exact ⟨c, fun v hv => le_of_not_gt fun h => hc (.inl (.inl ⟨v,hv,h⟩)),
    fun v hv => le_of_not_gt fun h => hc (.inl (.inr ⟨v,hv,h⟩)),
    lt_of_not_ge fun h => hc (.inr h)⟩

end
end EG.Color
