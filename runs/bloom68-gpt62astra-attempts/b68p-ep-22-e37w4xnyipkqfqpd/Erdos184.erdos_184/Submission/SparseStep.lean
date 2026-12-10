import Submission.SparseSeparator
import Submission.SparsePeel

/-! # Quantitative sparse step for cycle and edge partitions -/

namespace EG

open Finset Filter
universe u
variable {V : Type*} [DecidableEq V]

namespace Sparse

/-- Assign edges, not just vertices: the first child receives all edges inside
`A ∪ X`, including possible edges with both ends in the separator. -/
private theorem split_edges {F : Edges V} {S A X : Finset V} (hon : On F S)
    (hb : ∀ a ∈ A, ∀ b ∈ S, Adj F a b → b ∈ A ∨ b ∈ X) :
    ∃ E₁ E₂ : Edges V, On E₁ (A ∪ X) ∧ On E₂ (S \ A) ∧ Disjoint E₁ E₂ ∧ E₁ ∪ E₂ = F := by
  classical
  let W := A ∪ X
  let E₁ := F ∩ W.sym2
  let E₂ := F \ E₁
  have h₁ : On E₁ W := by
    intro x y he
    have ends := mk_mem_sym2_iff.mp (mem_inter.mp he).2
    exact ⟨ends.1, ends.2, (hon x y (mem_inter.mp he).1).2.2⟩
  have h₂ : On E₂ (S \ A) := by
    intro x y he
    obtain ⟨hf,hout⟩ := mem_sdiff.mp he
    obtain ⟨hx,hy,hxy⟩ := hon x y hf
    have out (a b : V) (hs : b ∈ S) (hab : Adj F a b) (hne : s(a,b) ∉ E₁) : a ∉ A := by
      intro ha
      exact hne <| mem_inter.mpr ⟨hab, mk_mem_sym2_iff.mpr
        ⟨mem_union_left _ ha, mem_union.mpr (hb a ha b hs hab)⟩⟩
    exact ⟨mem_sdiff.mpr ⟨hx, out x y hy hf hout⟩, mem_sdiff.mpr ⟨hy,
      out y x hx (adj_symm hf) (by simpa only [Sym2.eq_swap (a := y) (b := x)] using hout)⟩, hxy⟩
  exact ⟨E₁, E₂, h₁, h₂, disjoint_sdiff, by
    rw [union_comm]; exact sdiff_union_of_subset inter_subset_left⟩

end Sparse

/-- The two smaller problems, with the exact overlap and lifting budgets. -/
def SparseSplit (E : Edges V) (n L : ℝ) : Prop :=
  ∃ (E₁ E₂ : Edges V) (S₁ S₂ : Finset V), On E₁ S₁ ∧ On E₂ S₂ ∧
    (S₁.card : ℝ) ≤ 3*n/4 ∧ (S₂.card : ℝ) ≤ 3*n/4 ∧
    (S₁.card : ℝ) + S₂.card ≤ n + 2*n/L^2 ∧
    ∀ k₁ k₂, Parts E₁ k₁ → Parts E₂ k₂ → Parts E (k₁+k₂+n/L^4)

/-- The sparse step under explicit numerical hypotheses; all three hold
simultaneously beyond a uniform absolute threshold (see `sparseStep`). -/
theorem sparseStepOfBounds (E : Edges V) (S : Finset V) (hon : On E S) (hn : 3 ≤ S.card) :
    let n : ℝ := S.card
    let L := Real.log (2*n)
    5 ≤ L → 2 ≤ n/L^2 → (E.card : ℝ) ≤ n^2/L^6 → SparseSplit E n L := by
  classical
  intro n L hL hlarge hsparse
  have npos : 0 < n := by change 0 < (S.card : ℝ); exact_mod_cast (by omega : 0 < S.card)
  have Lpos : 0 < L := by linarith
  let t := n/L^2
  let k := ⌈t⌉₊
  have htk : t ≤ k := Nat.le_ceil t
  have htpos : 0 < t := by dsimp [t]; positivity
  have hklo : 2 ≤ k := by exact_mod_cast hlarge.trans htk
  have hkhi : (k : ℝ) < t+1 := Nat.ceil_lt_add_one htpos.le
  obtain ⟨F, hFE, hshort, lift⟩ := Sparse.peel E k (by omega)
  obtain ⟨A, hAS, X, _, ha₁, ha₂, hx, hb⟩ := Sparse.balanced_separator hshort hklo hn
  have hF : On F S := fun a b he => hon a b (hFE he)
  obtain ⟨E₁, E₂, hon₁, hon₂, hd, hu⟩ := Sparse.split_edges hF hb
  have hv : (X.card : ℝ) ≤ 2*n / L^2 := by
    have hnat : (X.card : ℝ) ≤ k+1 := by exact_mod_cast hx
    calc (X.card : ℝ) ≤ t+t := by change 2 ≤ t at hlarge; linarith
         _ = 2*n / L^2 := by dsimp [t]; ring
  have htiny : 2*n / L^2 ≤ n/12 := by
    apply (div_le_iff₀ (sq_pos_of_pos Lpos)).2
    have h24 : 24 ≤ L^2 := by nlinarith [sq_nonneg (L-5)]
    nlinarith [mul_nonneg npos.le (sub_nonneg.mpr h24)]
  have low : n ≤ 3*(A.card : ℝ) := by dsimp [n]; exact_mod_cast ha₁
  have high : 3*(A.card : ℝ) ≤ 2*n := by dsimp [n]; exact_mod_cast ha₂
  have h₁ : ((A ∪ X).card : ℝ) ≤ A.card + X.card := by exact_mod_cast card_union_le A X
  have h₂ : ((S \ A).card : ℝ) + A.card = n := by dsimp [n]; exact_mod_cast card_sdiff_add_card_eq_card hAS
  refine ⟨E₁, E₂, A ∪ X, S \ A, hon₁, hon₂, by linarith, by linarith, by linarith, ?_⟩
  intro k₁ k₂ p₁ p₂
  have pf : Parts F (k₁+k₂) := hu ▸ Sparse.combine hd p₁ p₂
  apply Sparse.relax (lift _ pf)
  apply add_le_add_right
  calc ((E.card : ℝ) - F.card) / k ≤ E.card / (k : ℝ) := by gcongr; simp
       _ ≤ E.card / t := div_le_div_of_nonneg_left (by positivity) htpos htk
       _ ≤ (n^2/L^6)/t := by gcongr
       _ = n/L^4 := by dsimp [t]; field_simp

private theorem sparse_parameters : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 3 ≤ n ∧
    5 ≤ Real.log (2*(n:ℝ)) ∧ 2 ≤ (n : ℝ) / Real.log (2*(n:ℝ))^2 := by
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hl := (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 5
  have hsmall := ht.eventually <| (Real.isLittleO_pow_log_id_atTop (n := 2)).def
    (show (0:ℝ) < 1/4 by norm_num)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (3:ℕ), hl, hsmall] with n hn hL hsq
  change 5 ≤ Real.log (2*(n:ℝ)) at hL
  have hpos : 0 < Real.log (2*(n:ℝ)) := by linarith
  change ‖Real.log (2*(n:ℝ)) ^ 2‖ ≤ (1/4:ℝ) * ‖2*(n:ℝ)‖ at hsq
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)] at hsq
  exact ⟨hn, hL, (le_div_iff₀ (sq_pos_of_pos hpos)).mpr (by linarith)⟩

/-- Uniform large-order sparse step, with density exponent 6 and constant
**one** multiplying the extra partition cost `n / L^4`. -/
theorem sparseStep : ∃ N : ℕ, ∀ {V : Type u} [DecidableEq V] (E : Edges V) (S : Finset V),
    N ≤ S.card → On E S →
    let n : ℝ := S.card
    let L := Real.log (2*n)
    (E.card : ℝ) ≤ n^2/L^6 → SparseSplit E n L := by
  obtain ⟨N, hN⟩ := sparse_parameters
  refine ⟨N, ?_⟩
  intro V _ E S h hon
  have ⟨hn, hL, hs⟩ := hN S.card h
  exact sparseStepOfBounds E S hon hn hL hs

end EG
