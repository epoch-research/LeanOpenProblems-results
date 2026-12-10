import Submission.ThinFramesBlocks

/-!
# The small vertex cover in a dense region

`Region.thin_card_le` counts all thin edges by the union bound on ordered class pairs,
not just the clean thin edges in the ledger. Each vertex strictly above the thin-degree
threshold contributes at least `D+1` incidences to that count. This handles the floor
in `D` without losing an additive term per vertex.
-/

namespace EG184

/-- Sum of degrees from `U` into `V`. No endpoint-containment or looplessness
assumption is needed for this upper bound: each edge is charged at most twice. -/
theorem sum_N_card_le_twice (F : Finset Edge) (U V : Finset ℕ) :
    (∑ u ∈ U, (N F V u).card) ≤ 2 * F.card := by
  classical
  let r := fun (u : ℕ) (e : Edge) => u ∈ e
  calc
    _ ≤ ∑ u ∈ U, (Finset.bipartiteAbove r F u).card := by
      apply Finset.sum_le_sum
      intro u _
      exact Finset.card_le_card_of_injOn (ed u)
        (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, Sym2.mem_mk_left ..⟩)
        (fun _ _ _ _ h => Sym2.congr_right.mp h)
    _ = ∑ e ∈ F, (Finset.bipartiteBelow r U e).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ F.card * 2 := by
      apply F.sum_le_card_nsmul
      intro e _
      refine (Finset.card_le_card (t := e.toFinset)
        (fun _ hx => Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hx).2)).trans ?_
      rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := Nat.mul_comm ..

namespace Region
noncomputable section
variable (g : Region)

/-- The strict high-degree part of `bad`, tested in the full thin graph. -/
abbrev highThin := g.W.filter fun v => g.D < (N g.thin g.W v).card

theorem bad_subset : g.bad ⊆ g.W :=
  Finset.union_subset (Finset.union_subset g.cls.T_sub g.res.sub) (Finset.filter_subset ..)

theorem reserve_subset_bad : g.R ⊆ g.bad :=
  Finset.subset_union_right.trans Finset.subset_union_left

/-- Cross-multiplied cardinality bound `|highThin| ≤ 2m/p^18`. The exponent
is the difference between the thin-edge exponent `34` and the degree exponent `16`. -/
theorem highThin_card_mul : g.highThin.card * g.p^18 ≤ 2*g.m := by
  have hp := g.hp
  have hp0 : 0 < g.p := by omega
  have hm0 : 0 < g.m := Finset.card_pos.mpr (g.core.W_nonempty.mono g.core.W_sub)
  have count : g.highThin.card * (g.D+1) ≤ 2*g.thin.card := calc
    _ ≤ ∑ v ∈ g.highThin, (N g.thin g.W v).card :=
      g.highThin.card_nsmul_le_sum _ _ fun _ hv => (Finset.mem_filter.mp hv).2
    _ ≤ _ := sum_N_card_le_twice ..
  have floor : g.m ≤ (g.D+1)*g.p^16 := by
    simpa only [Nat.mul_comm (g.p^16)] using (Nat.lt_mul_div_succ g.m (pow_pos hp0 16)).le
  have edges := (Nat.le_div_iff_mul_le (pow_pos hp0 34)).mp g.thin_card_le
  apply Nat.le_of_mul_le_mul_right (c := g.m) _ hm0
  calc
    _ = (g.highThin.card*g.m)*g.p^18 := by ac_rfl
    _ ≤ (g.highThin.card*((g.D+1)*g.p^16))*g.p^18 := by gcongr
    _ = (g.highThin.card*(g.D+1))*g.p^34 := by ring
    _ ≤ (2*g.thin.card)*g.p^34 := Nat.mul_le_mul_right _ count
    _ = 2*(g.thin.card*g.p^34) := Nat.mul_assoc ..
    _ ≤ 2*g.m^2 := Nat.mul_le_mul_left _ edges
    _ = _ := by ring

/-- Both the class exception and the high thin-degree exception fit this budget. -/
private theorem exception_budget {n : ℕ} (hn : n*g.p^5 ≤ 2*g.m) : g.p*n ≤ g.s := by
  have hp := g.hp
  have hp0 : 0 < g.p := by omega
  have scale : 4*g.p^2 ≤ g.p^5 := calc
    _ ≤ g.p*g.p^2 := Nat.mul_le_mul_right _ (by omega)
    _ = g.p^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hp0 (by decide)
  apply le_trans _ g.core.W_card
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*g.p)).mpr
  have h : 2*((g.p*n)*(2*g.p)) ≤ 2*g.m := calc
    _ = n*(4*g.p^2) := by ring
    _ ≤ n*g.p^5 := Nat.mul_le_mul_left _ scale
    _ ≤ _ := hn
  exact Nat.le_of_mul_le_mul_left h (by decide)

theorem bad_card_mul : g.p * g.bad.card ≤ 4*g.s := by
  have hp := g.hp
  have hp0 : 0 < g.p := by omega
  have hT := g.exception_budget ((Nat.le_div_iff_mul_le (pow_pos hp0 5)).mp g.cls.T_card)
  have hH := g.exception_budget ((Nat.mul_le_mul_left g.highThin.card
    (Nat.pow_le_pow_right hp0 (by decide : 5 ≤ 18))).trans g.highThin_card_mul)
  have hR : g.p*g.R.card ≤ 2*g.s := g.res.card_mul
  calc
    _ ≤ g.p * (g.T.card + g.R.card + g.highThin.card) := Nat.mul_le_mul_left _
      ((Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _))
    _ = g.p*g.T.card + g.p*g.R.card + g.p*g.highThin.card := by ring
    _ ≤ _ := by omega

/-- The logarithmic charge on the cover is at most the size of the interior. -/
theorem bad_card_log : (1 + g.s.log2) * g.bad.card ≤ g.s := by
  have hlog : g.s.log2 ≤ g.m.log2 := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) (Finset.card_le_card g.core.W_sub)
  let l := g.m.log2 + 1
  have hscale : 4*l ≤ g.p := by
    by_cases hl : 2 ≤ l
    · calc
        4*l ≤ l^2*l := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl 2)
        _ = l^3 := by ring
        _ ≤ l^8 := Nat.pow_le_pow_right (by omega) (by decide)
        _ ≤ g.p := g.core.p_lower
    · have hp := g.hp; omega
  have hsl : 1 + g.s.log2 ≤ l := by dsimp [l]; omega
  have h : 4*((1+g.s.log2)*g.bad.card) ≤ 4*g.s := calc
    _ = (4*(1+g.s.log2))*g.bad.card := (Nat.mul_assoc ..).symm
    _ ≤ g.p*g.bad.card := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 4 hsl).trans hscale)
    _ ≤ _ := g.bad_card_mul
  omega

end
end Region
end EG184
