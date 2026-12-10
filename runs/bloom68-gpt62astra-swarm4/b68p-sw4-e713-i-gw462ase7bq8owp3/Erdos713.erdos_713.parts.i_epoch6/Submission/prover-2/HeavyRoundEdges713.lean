import Submission.HeavyRoundSwap713

/-! Ordered edge accounting. Discarded vertices, within-class flags and sparse
blocks have separate, explicit budgets. -/
namespace HeavyTag713.Rounding
open SimpleGraph Finset
open scoped Classical symmDiff
variable {V C : Type*} [Fintype V] [Fintype C]

theorem block_degree_cap (G : SimpleGraph V) (A B : Finset V) {k : ℝ}
    (hcap : ∀ x, (G.degree x : ℝ) ≤ k) : block G A B ≤ A.card*k := calc
  _ ≤ ∑ _ ∈ A, k := sum_le_sum fun x _ =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun y _ _ => flag_nonneg G x y).trans
      ((sum_flag_degree G x).le.trans (hcap x))
  _ = _ := by simp

theorem outside_loss (G : SimpleGraph V) (U : Finset V) {k : ℝ} (hcap : ∀ x, (G.degree x : ℝ) ≤ k) :
    2*(G.edgeFinset.card : ℝ) ≤ block G U U + 2*((Fintype.card V : ℝ)-U.card)*k := by
  have split (B : Finset V) : block G U B + block G Uᶜ B = block G univ B := sum_add_sum_compl ..
  have r := split univ
  rw [block_univ,block_comm G U univ,← split U] at r
  have h := add_le_add (block_degree_cap G Uᶜ U hcap) (block_degree_cap G Uᶜ univ hcap)
  rw [card_compl,Nat.cast_sub (card_le_univ U)] at h
  linarith only [r,h]

/-- Total present-flag mass in the **off-diagonal non-dense** blocks.
After clearing denominators this is the two-endpoint uniform swapping bound. -/
theorem sparse_mass (G : SimpleGraph V) (P : C → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) {s τ w : ℝ} (hs : 0 < s) (ht : 0 < τ)
    (hw : 0 ≤ w) (hsize : ∀ i, s/2 ≤ (P i).card ∧ ((P i).card:ℝ) ≤ 2*s)
    (hclose : ∀ i, ∀ x ∈ P i, ∀ z ∈ P i, ((G.neighborFinset x ∆ G.neighborFinset z).card:ℝ) ≤ w) :
    (∑ i, ∑ j, if i ≠ j ∧ ¬(denseQuotient G P τ).Adj i j then block G (P i) (P j) else 0) ≤
      32/τ*w*Fintype.card V := by
  let v (i j : C) := variation G (P i) (P j)
  let b := 8/(τ*s)
  have b0 : 0 ≤ b := by dsimp only [b]; positivity
  have cell (i j : C) : (if i ≠ j ∧ ¬(denseQuotient G P τ).Adj i j then block G (P i) (P j) else 0) ≤
      b*(v i j+v j i) := by
    split
    · rename_i e
      exact sparse_block G _ _ hs ht (hsize i).1 (hsize j).1 (hsize i).2 (hsize j).2
        (le_of_lt (lt_of_not_ge (fun l => e.2 ⟨e.1,l⟩)))
    · exact mul_nonneg b0 (add_nonneg (variation_nonneg ..) (variation_nonneg ..))
  have vs : (∑ i, ∑ j, v j i) = ∑ i, ∑ j, v i j := sum_comm
  have vv := variation_budget G P hd (show 0 ≤ 2*s by positivity) hw (fun i => (hsize i).2) hclose
  change (∑ i, ∑ j, v i j) ≤ _ at vv
  calc
    _ ≤ ∑ i, ∑ j, b*(v i j+v j i) := sum_le_sum fun i _ => sum_le_sum fun j _ => cell i j
    _ = b*((∑ i, ∑ j, v i j)+(∑ i, ∑ j, v i j)) := by simp only [← mul_sum,sum_add_distrib,vs]
    _ ≤ b*(2*s*w*Fintype.card V+(2*s*w*Fintype.card V)) := mul_le_mul_of_nonneg_left (add_le_add vv vv) b0
    _ = _ := by dsimp only [b]; field_simp; ring

/-- Direct estimate for the graph of blocks of density at least `1-τ`.
The physical neighborhood tolerance `w` is absolute (in vertices). -/
theorem dense_edge_account (G : SimpleGraph V) (P : C → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) {s τ a w k : ℝ} (hs : 0 < s) (ht : 0 < τ)
    (ha : 0 ≤ a) (ha' : a ≤ 2*s) (hw : 0 ≤ w) (hcap : ∀ x, (G.degree x : ℝ) ≤ k)
    (hsize : ∀ i, s/2 ≤ (P i).card ∧ ((P i).card : ℝ) ≤ a)
    (hclose : ∀ i, ∀ x ∈ P i, ∀ z ∈ P i, ((G.neighborFinset x ∆ G.neighborFinset z).card:ℝ) ≤ w) :
    2*(G.edgeFinset.card : ℝ) ≤ a^2*(2*((denseQuotient G P τ).edgeFinset.card:ℝ)) +
      2*s*Fintype.card V + 32/τ*w*Fintype.card V + 2*((Fintype.card V:ℝ)-(univ.biUnion P).card)*k := by
  let Q := denseQuotient G P τ
  let drop (i j : C) := if i ≠ j ∧ ¬Q.Adj i j then block G (P i) (P j) else 0
  have hi (i : C) := (hsize i).2.trans ha'
  have cell (i j : C) : block G (P i) (P j) ≤ a^2*flag Q i j +
      (if i = j then 2*s*(P i).card else 0) + drop i j := by
    by_cases he : Q.Adj i j
    · have u := (block_le G (P i) (P j)).trans
          (mul_le_mul (hsize i).2 (hsize j).2 (Nat.cast_nonneg _) ha)
      simpa [flag,Core.bit,drop,he,he.ne,sq] using u
    · by_cases e : i = j
      · subst j
        simpa [flag,Core.bit,drop] using (block_le G (P i) (P i)).trans
          (mul_le_mul_of_nonneg_right (hi i) (Nat.cast_nonneg (P i).card))
      · simp [flag,Core.bit,drop,he,e]
  have dd : (∑ i, ∑ j, drop i j) ≤ 32/τ*w*Fintype.card V :=
    sparse_mass G P hd hs ht hw (fun i => ⟨(hsize i).1,hi i⟩) hclose
  have dn : (∑ i, 2*s*((P i).card:ℝ)) ≤ 2*s*Fintype.card V := by
    rw [← mul_sum,sum_sizes P hd]; gcongr; exact_mod_cast card_le_univ _
  have mass := sum_le_sum (s := (univ : Finset C)) (fun i _ =>
    sum_le_sum (s := (univ : Finset C)) (fun j _ => cell i j))
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true] at mass
  have qb : (∑ i, ∑ j, flag Q i j) = 2*(Q.edgeFinset.card:ℝ) := block_univ Q
  rw [qb] at mass
  have tot : (∑ i, ∑ j, block G (P i) (P j)) = block G (univ.biUnion P) (univ.biUnion P) := box_parts P hd _
  rw [tot] at mass
  have := outside_loss G (univ.biUnion P) hcap
  dsimp only [Q] at mass
  rw [← mul_sum] at dn
  linarith only [mass,this,dd,dn]

end HeavyTag713.Rounding
