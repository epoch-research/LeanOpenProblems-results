import Submission.PacketDefs

/-! # Selecting a two-packet density-increment child

The total score gain and the score bound in each child are explicit inputs.
Child capacities need not be positive: strict averaging selects a child with
positive score, hence an actual edge witnessing the four cell-size bounds.
-/

namespace Erdos101.Packet
open CompGeo Prune1
open scoped BigOperators

variable {A E C : Type*}

/-- Partition each slot into its color fibers before applying the two-packet
capacity inequality. -/
private theorem sum_subpart_capacity [DecidableEq C] [Fintype C]
    (S : Fin 4 → Finset A) (c : Fin 4 → A → C) :
    ∑ d : C × C, capacity (subpart S c d) ≤ capacity S := by
  let m (i : Fin 4) (b : C) : ℝ := (cell S c i b).card
  have mass (i : Fin 4) : ∑ b, m i b = (S i).card := by
    have cnt : ∑ b : C, (cell S c i b).card = (S i).card :=
      (Finset.card_eq_sum_card_fiberwise (f := c i) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)).symm
    change ∑ b : C, ((cell S c i b).card : ℝ) = (S i).card
    exact_mod_cast cnt
  have bound := component_capacity Finset.univ Finset.univ (m 0) (m 1) (m 2) (m 3)
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
  rw [mass 0, mass 1, mass 2, mass 3] at bound
  rw [Fintype.sum_prod_type]
  simp only [capacity, Fin.prod_univ_four]
  exact bound

private theorem capacity_le_sq {S : Fin 4 → Finset A} {M : ℝ}
    (h : ∀ i, ((S i).card : ℝ) ≤ M) : capacity S ≤ M ^ 2 := by
  apply (Real.sqrt_le_left (sq_nonneg M)).2
  calc
    _ ≤ ∏ _ : Fin 4, M := Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i)
    _ = (M ^ 2) ^ 2 := by simp [← pow_mul]

private theorem sq_le_capacity {S : Fin 4 → Finset A} {m : ℝ}
    (hm : 0 ≤ m) (h : ∀ i, m ≤ ((S i).card : ℝ)) : m ^ 2 ≤ capacity S := by
  apply Real.le_sqrt_of_sq_le
  calc
    (m ^ 2) ^ 2 = ∏ _ : Fin 4, m := by simp [← pow_mul]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => hm) (fun i _ => h i)

/-- An edge witnesses a nonempty color fiber in each slot. Thus `Split.large`
lower-bounds every factor in this child's capacity, without rounding `N/K`. -/
private theorem active_capacity [DecidableEq C]
    {v : E → Fin 4 → A} {S : Fin 4 → Finset A} {T : Finset E} {c : Fin 4 → A → C}
    {N K : ℕ} (hs : Supported v T S) (sp : Split S T v N K c) (hK : 0 < K)
    {d : C × C} (hne : (subedges v T c d).Nonempty) :
    ((N : ℝ) / K) ^ 2 ≤ capacity (subpart S c d) := by
  obtain ⟨e, he⟩ := hne
  have hs' := sub_support hs sp d
  have large (k j : Bool) : N ≤ K * (subpart S c d (slot k j)).card := by
    have hit : (subpart S c d (slot k j)).Nonempty := ⟨_, hs' e he _⟩
    simp only [subpart, packetOf_slot] at hit ⊢
    exact sp.large k j (which d k) hit j
  apply sq_le_capacity (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg K))
  intro i
  have h : N ≤ K * (subpart S c d i).card := by
    fin_cases i
    · exact large false false
    · exact large false true
    · exact large true false
    · exact large true true
  apply (div_le_iff₀ (Nat.cast_pos.mpr hK)).2
  rw [mul_comm]
  exact_mod_cast h

/-- A total score increment and a uniform score-to-mass bound yield one
nonempty child with increased normalized score and a definite fraction of
the parent edges. -/
theorem pick_child [DecidableEq A] [DecidableEq C] [Fintype C]
    (v : E → Fin 4 → A) (S : Fin 4 → Finset A) (T : Finset E) (c : Fin 4 → A → C)
    (N K : ℕ) (hs : Supported v T S) (hp : Simple v T) (sp : Split S T v N K c)
    (hN : 0 < N) (hK : 0 < K) (hmax : ∀ i, (S i).card ≤ N)
    (u : ℝ) (hu : 0 ≤ u) (hsc : u * capacity S ≤ score v S T)
    (hgain : score v S T + (gainFloor K / 8) * (N : ℝ) ^ 2 ≤
      ∑ d : C × C, score v (subpart S c d) (subedges v T c d))
    (hsafe : ∀ d, score v (subpart S c d) (subedges v T c d) ≤ 2 * ((subedges v T c d).card : ℝ)) :
    ∃ d : C × C, (subedges v T c d).Nonempty ∧
      (u + gainFloor K / 16) * capacity (subpart S c d) ≤ score v (subpart S c d) (subedges v T c d) ∧
      (u / (2 * (K : ℝ) ^ 2)) * T.card ≤ (subedges v T c d).card := by
  let γ := gainFloor K / 16
  let V (d : C × C) := capacity (subpart S c d)
  let Q (d : C × C) := score v (subpart S c d) (subedges v T c d)
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hγ : 0 < γ := by dsimp [γ, gainFloor]; positivity
  have hcap : capacity S ≤ (N : ℝ) ^ 2 :=
    capacity_le_sq (fun i => by exact_mod_cast hmax i)
  have hsum : ∑ d, (u + γ) * V d < ∑ d, Q d := by
    rw [← Finset.mul_sum]
    calc
      (u + γ) * ∑ d, V d ≤ (u + γ) * capacity S :=
        mul_le_mul_of_nonneg_left (sum_subpart_capacity S c) (add_nonneg hu hγ.le)
      _ = u * capacity S + γ * capacity S := add_mul ..
      _ ≤ score v S T + γ * (N : ℝ) ^ 2 :=
        add_le_add hsc (mul_le_mul_of_nonneg_left hcap hγ.le)
      _ < score v S T + (gainFloor K / 8) * (N : ℝ) ^ 2 := by
        apply add_lt_add_right
        apply mul_lt_mul_of_pos_right _ (pow_pos hNr _)
        dsimp only [γ] at hγ ⊢
        linarith only [hγ]
      _ ≤ _ := hgain
  obtain ⟨d, -, hd⟩ := Finset.exists_lt_of_sum_lt hsum
  have htwo : Q d ≤ 2 * ((subedges v T c d).card : ℝ) := hsafe d
  have hV : 0 ≤ V d := Real.sqrt_nonneg _
  have hpos : 0 < Q d := (mul_nonneg (add_nonneg hu hγ.le) hV).trans_lt hd
  have hcard : (0 : ℝ) < (subedges v T c d).card := by linarith only [hpos, htwo]
  have hne := Finset.card_pos.mp (Nat.cast_pos.mp hcard)
  refine ⟨d, hne, hd.le, ?_⟩
  have hchild : ((N : ℝ) / K) ^ 2 ≤ V d := active_capacity hs sp hK hne
  have hedge : (T.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    rw [pow_two]
    exact_mod_cast (edge_le_pair v hs (hp 0 1 (by decide))).trans (Nat.mul_le_mul (hmax 0) (hmax 1))
  calc
    u / (2 * (K : ℝ) ^ 2) * T.card ≤ u / (2 * (K : ℝ) ^ 2) * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hedge (div_nonneg hu (by positivity))
    _ = u * ((N : ℝ) / K) ^ 2 / 2 := by field_simp [hKr.ne']
    _ ≤ u * V d / 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hchild hu) (by norm_num)
    _ ≤ (subedges v T c d).card := by
      have h := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hγ.le : u ≤ u + γ) hV
      linarith only [h, hd, htwo]

end Erdos101.Packet


