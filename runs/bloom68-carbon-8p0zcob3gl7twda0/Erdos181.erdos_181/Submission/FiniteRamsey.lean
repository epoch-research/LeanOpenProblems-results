import FormalConjecturesUtil

/-!
# Finite Ramsey Bounds and Asymptotic Threshold Reduction for Erdős 181

Using Erdős–Szekeres (`Combinatorics.Diagonal.hasRamseyProperty_choose`), any finite graph `G`
on `k = Fintype.card α` vertices has `diagonalGraphRamsey G ≤ 4 ^ k`, because a monochromatic
clique of size `k` contains any `k`-vertex simple graph. Consequently, to prove
`∃ C > 0, ∀ n, (diagonalGraphRamsey (hypercube n) : ℝ) ≤ C * 2 ^ n`, it suffices to prove the
bound for all `n ≥ n₀` for any convenient threshold `n₀ : ℕ`.
-/

namespace Erdos181

open SimpleGraph

/-- Every `G : SimpleGraph α` embeds into `SimpleGraph.completeGraph β` via any injection `α ↪ β`. -/
def copyIntoComplete {α β : Type*} (G : SimpleGraph α) (f : α ↪ β) :
    Copy G (completeGraph β) where
  toHom :=
    { toFun := f
      map_rel' := by
        intro u v huv
        exact f.injective.ne (G.ne_of_adj huv) }
  injective' := f.injective

/-- Given a subset `S : Finset (Fin m)` of cardinality `Fintype.card α` whose 2-element subsets
are all adjacent in `H`, `G` embeds as a `Copy` into `H`. -/
noncomputable def copyOfMonoClique {α : Type*} [Fintype α] {m : ℕ}
    (G : SimpleGraph α) (H : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (hScard : S.card = Fintype.card α)
    (hSadj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v) :
    Copy G H := by
  classical
  have hequiv : α ≃ S := Fintype.equivOfCardEq (by simp [hScard])
  refine
    { toHom :=
        { toFun := fun a => (hequiv a : Fin m)
          map_rel' := ?_ }
      injective' := ?_ }
  · intro u v huv
    have hne : (hequiv u : Fin m) ≠ (hequiv v : Fin m) := by
      intro hEq
      exact G.ne_of_adj huv (hequiv.injective (Subtype.ext hEq))
    exact hSadj (hequiv u) (hequiv u).2 (hequiv v) (hequiv v).2 hne
  · intro u v hEq
    exact hequiv.injective (Subtype.ext hEq)

/-- Universal Erdős–Szekeres bound: for any finite simple graph `G` on `α`,
`diagonalGraphRamsey G ≤ 4 ^ (Fintype.card α)`. -/
theorem diagonalGraphRamsey_le_four_pow {α : Type*} [Fintype α] (G : SimpleGraph α) :
    diagonalGraphRamsey G ≤ 4 ^ Fintype.card α := by
  classical
  set k := Fintype.card α
  set N := Nat.choose (k + k) k
  have hprop : Combinatorics.Diagonal.HasRamseyProperty N k k :=
    Combinatorics.Diagonal.hasRamseyProperty_choose k k
  have hmem : N ∈ { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ G.IsContained Cᶜ } := by
    intro C
    let col : Finset (Fin N) → Bool := fun e =>
      decide (∀ u ∈ e, ∀ v ∈ e, u ≠ v → C.Adj u v)
    have hV : N ≤ (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
    rcases hprop col Finset.univ hV with ⟨S, _hSsub, hScard, hSfalse⟩ | ⟨S, _hSsub, hScard, hStrue⟩
    · right
      refine ⟨copyOfMonoClique G Cᶜ S hScard ?_⟩
      intro u hu v hv huv
      rw [compl_adj]
      refine ⟨huv, ?_⟩
      intro hadj
      have hpair_sub : ({u, v} : Finset (Fin N)) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hu
        · rw [Finset.mem_singleton.mp hx']
          exact hv
      have hpair_card : ({u, v} : Finset (Fin N)).card = 2 := Finset.card_pair huv
      have hcf : col {u, v} = false := hSfalse {u, v} hpair_sub hpair_card
      have hct : col {u, v} = true := by
        simp only [col, decide_eq_true_iff]
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · rw [Finset.mem_singleton.mp hy']; exact hadj
        · rw [Finset.mem_singleton.mp hx']; exact hadj.symm
        · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'] at hxy
          exact (hxy rfl).elim
      rw [hct] at hcf
      exact Bool.noConfusion hcf
    · left
      refine ⟨copyOfMonoClique G C S hScard ?_⟩
      intro u hu v hv huv
      have hpair_sub : ({u, v} : Finset (Fin N)) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hu
        · rw [Finset.mem_singleton.mp hx']
          exact hv
      have hpair_card : ({u, v} : Finset (Fin N)).card = 2 := Finset.card_pair huv
      have hct : col {u, v} = true := hStrue {u, v} hpair_sub hpair_card
      simp only [col, decide_eq_true_iff] at hct
      exact hct u (Finset.mem_insert_self u {v}) v
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
  have hle : diagonalGraphRamsey G ≤ N := Nat.sInf_le hmem
  have h2kk : N = Nat.choose (2 * k) k := by
    dsimp [N]
    rw [two_mul]
  rw [h2kk] at hle
  exact hle.trans (Nat.centralBinom_le_four_pow k)

/-- Monotonicity in vertex count: if every 2-coloring on `Fin M` contains `G` or `Gᶜ`,
then `diagonalGraphRamsey G ≤ M`. -/
theorem diagonalGraphRamsey_le_of_forall {α : Type*} [Fintype α] (G : SimpleGraph α) (M : ℕ)
    (h : ∀ C : SimpleGraph (Fin M), G.IsContained C ∨ G.IsContained Cᶜ) :
    diagonalGraphRamsey G ≤ M :=
  Nat.sInf_le h

/-- Asymptotic threshold reduction: if there exist `C₀ : ℕ` (`C₀ ≥ 1`) and `n₀ : ℕ` such that
`diagonalGraphRamsey (hypercube n) ≤ C₀ * 2 ^ n` for all `n ≥ n₀`, then `erdos_181` holds. -/
theorem erdos_181_of_large_n (C₀ n₀ : ℕ) (hC₀ : 1 ≤ C₀)
    (hlarge : ∀ n : ℕ, n₀ ≤ n → diagonalGraphRamsey (hypercube n) ≤ C₀ * 2 ^ n) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, (diagonalGraphRamsey (hypercube n) : ℝ) ≤ C * 2 ^ n := by
  let C_nat : ℕ := max C₀ (4 ^ (2 ^ n₀))
  refine ⟨(C_nat : ℝ), ?_, ?_⟩
  · have hpos : 0 < C_nat := lt_of_lt_of_le (Nat.succ_pos 0) (le_trans hC₀ (le_max_left _ _))
    exact Nat.cast_pos.mpr hpos
  · intro n
    by_cases hn : n₀ ≤ n
    · have h1 : diagonalGraphRamsey (hypercube n) ≤ C₀ * 2 ^ n := hlarge n hn
      have h2 : C₀ * 2 ^ n ≤ C_nat * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) (le_max_left _ _)
      have h3 : diagonalGraphRamsey (hypercube n) ≤ C_nat * 2 ^ n := h1.trans h2
      exact_mod_cast h3
    · have hn' : n < n₀ := Nat.lt_of_not_ge hn
      have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
      have hram : diagonalGraphRamsey (hypercube n) ≤ 4 ^ (2 ^ n) := by
        simpa [hcard] using diagonalGraphRamsey_le_four_pow (hypercube n)
      have hpow2 : 2 ^ n ≤ 2 ^ n₀ := Nat.pow_le_pow_right (by omega) (le_of_lt hn')
      have hpow4 : 4 ^ (2 ^ n) ≤ 4 ^ (2 ^ n₀) := Nat.pow_le_pow_right (by omega) hpow2
      have hleC : diagonalGraphRamsey (hypercube n) ≤ C_nat :=
        hram.trans (hpow4.trans (le_max_right _ _))
      have h2pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      have hmul : diagonalGraphRamsey (hypercube n) ≤ C_nat * 2 ^ n := by
        calc
          diagonalGraphRamsey (hypercube n) ≤ C_nat * 1 := by simp [hleC]
          _ ≤ C_nat * 2 ^ n := Nat.mul_le_mul_left C_nat h2pos
      exact_mod_cast hmul

end Erdos181
