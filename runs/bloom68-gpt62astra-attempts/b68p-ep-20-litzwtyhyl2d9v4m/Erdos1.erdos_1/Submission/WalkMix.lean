import Submission.WalkBase

/-!
# Mixing along a walk of adjacent gates

Keep the possible endpoints separate when taking closures of the reachable rows.
An energy-minimizing row in the union of these closures stays unchanged after
any allowed step. Thus it can be moved to every endpoint without changing its
entries, and must be balanced on every adjacent pair.
-/

namespace SumDistinctWalk

open Set

variable {k : ℕ}

/-- The normalized observation row of a schedule. -/
private noncomputable def profile (l : List (Gate k)) (i : Slot k) : ℝ :=
  (coeff l i : ℝ) / 2 ^ l.length

private noncomputable def average (g : Gate k) (x : Slot k → ℝ) : Slot k → ℝ :=
  put g x ((x g.castSucc + x g.succ) / 2)

private theorem profile_cons (g : Gate k) (l : List (Gate k)) :
    profile (g :: l) = average g (profile l) := by
  funext i
  simp only [profile, coeff, average, put, List.length_cons, pow_succ]
  split_ifs <;> push_cast <;> field_simp

/-- Sum a test function of the entries; only the two entries at the gate change. -/
private theorem sum_average (g : Gate k) (x : Slot k → ℝ) (F : ℝ → ℝ) :
    (∑ i, F (average g x i)) = (∑ i, F (x i)) +
      (2 * F ((x g.castSucc + x g.succ) / 2) - F (x g.castSucc) - F (x g.succ)) := by
  let m := (x g.castSucc + x g.succ) / 2
  have hne := g.castSucc_lt_succ.ne
  have corr (i : Slot k) : F (average g x i) = F (x i) +
      (if i = g.castSucc then F m - F (x i) else 0) +
      (if i = g.succ then F m - F (x i) else 0) := by
    by_cases hl : i = g.castSucc
    · subst i; simp [m, average, put, hne]
    by_cases hr : i = g.succ
    · subst i; simp [m, average, put, hne.symm]
    simp [average, put, hl, hr]
  calc
    _ = _ := Finset.sum_congr rfl (fun i _ => corr i)
    _ = _ := by simp [Finset.sum_add_distrib, m]; ring

private theorem profile_sum (l : List (Gate k)) : ∑ i, profile l i = 1 := by
  induction l with
  | nil => simp [profile, coeff, apply_ite]
  | cons g l ih =>
    rw [profile_cons]
    calc
      _ = _ := sum_average g (profile l) id
      _ = _ := by simp only [id_eq, ih]; ring

private theorem profile_box (l : List (Gate k)) :
    profile l ∈ Icc (0 : Slot k → ℝ) 1 := by
  have hn (i : Slot k) : 0 ≤ profile l i := by unfold profile; positivity
  refine ⟨hn, fun i => ?_⟩
  exact (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans_eq (profile_sum l)

private noncomputable def energy (x : Slot k → ℝ) : ℝ := ∑ i, x i ^ 2

/-- A gate reduces squared energy strictly unless it fixes the row. -/
private theorem average_fixed {g : Gate k} {x : Slot k → ℝ}
    (he : energy x ≤ energy (average g x)) : average g x = x := by
  unfold energy at he
  rw [sum_average g x (fun a => a ^ 2)] at he
  have eq : x g.castSucc = x g.succ := by
    by_contra hn
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  funext i
  by_cases hl : i = g.castSucc
  · subst i; simp [average, put, eq]
  by_cases hr : i = g.succ
  · subst i; simp [average, put, eq]
  simp [average, put, hl, hr]

/-- Rows reached with `g` as the most recent gate in the averaging order. -/
private def reached (g : Gate k) : Set (Slot k → ℝ) :=
  {x | ∃ t, Good (g :: t) ∧ profile (g :: t) = x}

private theorem compact_closure_reached (g : Gate k) : IsCompact (closure (reached g)) := by
  apply (isCompact_Icc (a := (0 : Slot k → ℝ)) (b := 1)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  rintro _ ⟨t, _, rfl⟩
  exact profile_box _

private theorem continuous_average (g : Gate k) : Continuous (average g) := by
  apply continuous_pi
  intro i
  by_cases hi : i = g.castSucc ∨ i = g.succ
  · simp only [average, put, if_pos hi]; fun_prop
  · simp only [average, put, if_neg hi]; fun_prop

/-- Prepending an adjacent gate is a legal continuation, even on limit rows. -/
private theorem maps_adj {g h : Gate k} (ha : Adj h g) :
    MapsTo (average h) (closure (reached g)) (closure (reached h)) := by
  refine MapsTo.closure ?_ (continuous_average h)
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨g :: l, ⟨ha, hl⟩, profile_cons h (g :: l)⟩

private theorem balanced_at_endpoint (g : Gate k) :
    closure (reached g) ⊆ {x | x g.castSucc = x g.succ} := by
  refine closure_minimal ?_ (isClosed_eq (continuous_apply _) (continuous_apply _))
  rintro _ ⟨t, _, rfl⟩
  simp [profile_cons, average, put]

private theorem unit_sum_at_endpoint (g : Gate k) :
    closure (reached g) ⊆ {x | ∑ i, x i = 1} := by
  refine closure_minimal ?_ (isClosed_eq ?_ continuous_const)
  · rintro _ ⟨t, _, rfl⟩
    exact profile_sum _
  · fun_prop

private theorem uniform_in_closure (k : ℕ) :
    ∃ x ∈ closure (reached (0 : Gate k)), ∀ i, x i = x 0 := by
  let S := ⋃ g : Gate k, closure (reached g)
  have compact : IsCompact S := isCompact_iUnion compact_closure_reached
  have ne : S.Nonempty :=
    ⟨profile [(0 : Gate k)], mem_iUnion.mpr ⟨0, subset_closure ⟨[], rfl, rfl⟩⟩⟩
  have cont : Continuous (energy (k := k)) := by unfold energy; fun_prop
  obtain ⟨x, hx, hmin⟩ := compact.exists_isMinOn ne cont.continuousOn
  have extend {g h : Gate k} (ha : Adj h g) (hg : x ∈ closure (reached g)) :
      x ∈ closure (reached h) := by
    have nxt := maps_adj ha hg
    have hS : average h x ∈ S := mem_iUnion.mpr ⟨h, nxt⟩
    simpa only [average_fixed (isMinOn_iff.mp hmin _ hS)] using nxt
  -- Reachability of the *same row* propagates both ways along the gate path.
  have conn (g : Gate k) : x ∈ closure (reached g) ↔ x ∈ closure (reached (0 : Gate k)) := by
    induction g using Fin.induction with
    | zero => rfl
    | succ i ih =>
      exact Iff.trans ⟨extend (Or.inl rfl), extend (Or.inr rfl)⟩ ih
  obtain ⟨g, hg⟩ := mem_iUnion.mp hx
  have hall (h : Gate k) : x ∈ closure (reached h) := (conn h).mpr ((conn g).mp hg)
  refine ⟨x, hall 0, fun i => ?_⟩
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (balanced_at_endpoint i (hall i)).symm.trans ih

/-- Given any factor `K`, some good schedule has first observation coefficient
at most `2 ^ l.length / K` (in cross-multiplied form, also valid for `K = 0`). -/
theorem exists_mixed (K : ℕ) :
    ∃ (k : ℕ) (l : List (Gate k)), Good l ∧ K * coeff l 0 ≤ 2 ^ l.length := by
  refine ⟨K, ?_⟩
  obtain ⟨x, hx, hconst⟩ := uniform_in_closure K
  have hmass : ((K : ℝ) + 2) * x 0 = 1 := by
    have hs : ∑ i, x i = 1 := unit_sum_at_endpoint _ hx
    simpa [hconst, nsmul_eq_mul] using hs
  by_contra! hnone
  -- If no actual schedule works, the closed lower bound survives taking limits.
  have hlower : reached (0 : Gate K) ⊆ {y | 1 ≤ (K : ℝ) * y 0} := by
    rintro _ ⟨t, ht, rfl⟩
    change 1 ≤ (K : ℝ) * ((coeff (0 :: t) 0 : ℝ) / 2 ^ (0 :: t).length)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast (hnone _ ht).le
  have hxlow : 1 ≤ (K : ℝ) * x 0 :=
    closure_minimal hlower (isClosed_le continuous_const (continuous_const.mul (continuous_apply 0))) hx
  have hxpos : 0 < x 0 := pos_of_mul_pos_right
    (show 0 < ((K : ℝ) + 2) * x 0 by rw [hmass]; norm_num) (by positivity)
  nlinarith only [hmass, hxlow, hxpos]

end SumDistinctWalk
