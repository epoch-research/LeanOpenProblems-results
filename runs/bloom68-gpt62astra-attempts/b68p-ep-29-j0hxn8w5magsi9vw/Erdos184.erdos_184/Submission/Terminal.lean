import Submission.TerminalLedger

/-! # Deterministic terminal payoff for a `19/20` cut expander

`exists_reduction_large` pays at most `12*n` pieces outside a real residual
on at most `n^(4/5)` vertices. `exists_reduction` includes all bounded orders
by changing only the absolute constant. Neither theorem packs the residual. -/

namespace EG184.Terminal
open Finset SimpleGraph

/-- At the hundredth-root scale of the pool construction, take anchor load
`d^50` and interior cap `d^60`. The proof uses the actual integer quota,
length inequality and floor divisions. -/
theorem budget_at_scale {n d L : ℕ} (hd : 10000 ≤ d) (lo : d^100 ≤ n) (hi : n ≤ 2*d^100)
    (hl : L^10 ≤ 19^10*n) : Budget n (Pools.quota n) L (d^50) (d^60) := by
  have dp : 0 < d := by omega
  have qlo : d^66 ≤ Pools.quota n := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (calc
    (d^66)^3 = d^198 := by ring
    _ ≤ d^200 := Nat.pow_le_pow_right dp (by decide)
    _ = (d^100)^2 := by ring
    _ ≤ n^2 := Nat.pow_le_pow_left lo 2
    _ ≤ _ := Pools.quota_spec n)
  have len : L ≤ 38*d^10 := (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp (hl.trans (calc
    19^10*n ≤ 19^10*(2*d^100) := Nat.mul_le_mul_left _ hi
    _ = (19^10*2)*d^100 := by ring
    _ ≤ 38^10*d^100 := Nat.mul_le_mul_right _ (by decide)
    _ = (38*d^10)^10 := by ring))
  have big : 1600*d^60 ≤ Pools.quota n := calc
    _ ≤ d*d^60 := Nat.mul_le_mul_right _ (by omega)
    _ = d^61 := by ring
    _ ≤ d^66 := Nat.pow_le_pow_right dp (by decide)
    _ ≤ _ := qlo
  have lb : d^50 ≤ d^60 := Nat.pow_le_pow_right dp (by decide)
  have lp := Nat.pow_pos (n := 50) dp
  refine ⟨?_, Nat.pow_pos dp, by omega, ?_⟩
  · calc 8*n ≤ 16*d^100 := by omega
         _ = (16*d^50)*d^50 := by ring
         _ < (17*d^50)*d^50 := Nat.mul_lt_mul_of_pos_right (by omega) lp
         _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · apply le_trans (Nat.div_le_of_le_mul (n := 152*d^50) ?_) (by omega)
    calc 2*n*L ≤ 2*(2*d^100)*(38*d^10) := by gcongr
         _ = _ := by ring

/-- In particular the global cap for anchor occurrences has square at most `n`. -/
theorem exists_budget {n L : ℕ} (hn : 10000^100 ≤ n) (hl : L^10 ≤ 19^10*n) :
    ∃ l b, l^2 ≤ n ∧ Budget n (Pools.quota n) L l b := by
  obtain ⟨d, hd, lo, hi⟩ := Pools.exists_scale hn
  exact ⟨d^50, d^60, by simpa only [← pow_mul] using lo, budget_at_scale hd lo hi hl⟩

variable {V : Type*} [Fintype V]

/-- Large-order terminal reduction (§4). `S` is an edge subset of `H`, not
necessarily the entire graph induced on `W`. The packing consumes its exact
complement. The caller may supply its own finite edge enumeration. -/
theorem exists_reduction_large (H : SimpleGraph V) [Fintype H.edgeSet] [DecidableEq (Sym2 V)]
    (hn : 10000^100 ≤ Fintype.card V) (hc : Pools.Expands19_20 H) :
    ∃ (W : Finset V) (S : Finset (Sym2 V)), S ⊆ H.edgeFinset ∧ S ⊆ W.sym2 ∧
      W.card^5 ≤ (Fintype.card V)^4 ∧ Packs (H.edgeFinset \ S) (12 * Fintype.card V) := by
  classical
  obtain ⟨U₀,U₁,L,hd,hsize,hl,p₀,p₁⟩ := Pools.exists_terminal_pools H hn hc
  obtain ⟨l,b,_,budget⟩ := exists_budget hn hl
  let U (j : Bool) := if j then U₁ else U₀
  have pool (j) : Pools.IsPool H (U j) (Pools.quota (Fintype.card V)) L := by
    cases j <;> first | exact p₀ | exact p₁
  obtain ⟨S,hr,hs,pack⟩ := reduce_of_pools (U := U) hd pool budget
  refine ⟨U₀ ∪ U₁,S,?_,hs,?_,?_⟩
  · intro e he; simpa only [mem_edgeFinset] using hr he
  · rwa [card_union_of_disjoint hd]
  · convert! pack using 1
    ext e
    simp only [mem_sdiff, mem_edgeFinset]

/-- All orders with a single absolute constant, including the empty graph.
Below the explicit cutoff we may take `W = ∅` and pay only singletons. -/
theorem exists_reduction (H : SimpleGraph V) [Fintype H.edgeSet] [DecidableEq (Sym2 V)]
    (hc : Pools.Expands19_20 H) :
    ∃ (W : Finset V) (S : Finset (Sym2 V)), S ⊆ H.edgeFinset ∧ S ⊆ W.sym2 ∧
      W.card^5 ≤ (Fintype.card V)^4 ∧ Packs (H.edgeFinset \ S) (10000^100 * Fintype.card V) := by
  classical
  by_cases hn : 10000^100 ≤ Fintype.card V
  · obtain ⟨W,S,hr,hs,hn',hp⟩ := exists_reduction_large H hn hc
    exact ⟨W,S,hr,hs,hn', hp.mono (Nat.mul_le_mul_right _ (by decide))⟩
  · refine ⟨∅,∅,empty_subset _,empty_subset _,by simp,?_⟩
    rw [sdiff_empty]
    apply (Packs.of_subset_edgeSet H (E := H.edgeFinset) (fun _ he => mem_edgeFinset.mp he)).mono
    calc H.edgeFinset.card ≤ (Fintype.card V).choose 2 := card_edgeFinset_le_card_choose_two
         _ ≤ (Fintype.card V)^2 := Nat.choose_le_pow ..
         _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)

end EG184.Terminal
