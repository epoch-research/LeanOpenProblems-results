import Mathlib

/-! # Products of blocks with a lower bound on relation height

A ternary relation on a product splits into relations on the two factors. In a
balanced relation the two coefficient sums are negatives of one another. Thus a
new block with clearance greater than the number of old coordinates cannot
contribute a nonzero relation. -/

namespace DSSCounter.Flow

private def joinBlocks {ι κ G H : Type} [Zero G] [Zero H] (b : ι → G) (c : κ → H) :
    ι ⊕ κ → G × H :=
  Sum.elim (fun i => (b i, 0)) (fun j => (0, c j))

private theorem joinBlocks_weak {ι κ G H : Type} [Fintype ι] [Fintype κ]
    [AddCommGroup G] [AddCommGroup H] (b : ι → G) (c : κ → H)
    (hb : ∀ x : ι → ℤ, (∀ i, |x i| ≤ 1) → (∑ i, x i) = 0 → (∑ i, x i • b i) = 0 → x = 0)
    (hc : ∀ y : κ → ℤ, (∀ j, |y j| ≤ 1) → (∑ j, y j • c j) = 0 →
      y = 0 ∨ (Fintype.card ι : ℤ) + 1 ≤ |∑ j, y j|)
    (z : ι ⊕ κ → ℤ) (hz : ∀ i, |z i| ≤ 1) (hs : (∑ i, z i) = 0)
    (hr : (∑ i, z i • joinBlocks b c i) = 0) : z = 0 := by
  classical
  let x (i : ι) := z (.inl i)
  let y (j : κ) := z (.inr j)
  have hbal : (∑ i, x i) + (∑ j, y j) = 0 := by
    simpa only [Fintype.sum_sum_type, x, y] using hs
  have hG : (∑ i, x i • b i) = 0 := by
    simpa [joinBlocks, x, Prod.fst_sum, Fintype.sum_sum_type] using congrArg Prod.fst hr
  have hH : (∑ j, y j • c j) = 0 := by
    simpa [joinBlocks, y, Prod.snd_sum, Fintype.sum_sum_type] using congrArg Prod.snd hr
  have hy : y = 0 := by
    rcases hc y (fun j => hz (.inr j)) hH with hzero | hlarge
    · exact hzero
    · have hbound : |∑ i, x i| ≤ (Fintype.card ι : ℤ) := calc
        _ ≤ ∑ i, |x i| := Finset.abs_sum_le_sum_abs x Finset.univ
        _ ≤ ∑ _ : ι, (1 : ℤ) := Finset.sum_le_sum (fun i _ => hz (.inl i))
        _ = _ := by simp
      have hneg : (∑ j, y j) = -(∑ i, x i) := by omega
      rw [hneg, abs_neg] at hlarge
      omega
  have hx := hb x (fun i => hz (.inl i)) (by simpa [hy] using hbal) hG
  funext i
  cases i with
  | inl i => exact congrFun hx i
  | inr j => exact congrFun hy j

/-- Blocks with arbitrarily large clearance and normalized order at most `15/16`
produce groups with no nonzero balanced ternary relation and arbitrarily small
normalized order. -/
theorem small_weak_groups_of_blocks
    (hblock : ∀ D : ℤ, ∃ (ι : Type) (_ : Fintype ι) (G : Type) (_ : Fintype G)
      (_ : AddCommGroup G) (b : ι → G), 0 < Fintype.card ι ∧
      (Fintype.card G : ℝ) ≤ (15/16 : ℝ) * 2 ^ Fintype.card ι ∧
      ∀ z : ι → ℤ, (∀ i, |z i| ≤ 1) → (∑ i, z i • b i) = 0 → z = 0 ∨ D ≤ |∑ i, z i|) :
    ∀ ε > (0 : ℝ), ∃ (d : ℕ) (G : Type) (_ : Fintype G) (_ : AddCommGroup G)
      (b : Fin (d + 1) → G), (Fintype.card G : ℝ) < ε * 2 ^ (d + 1) ∧
      ∀ z : Fin (d + 1) → ℤ, (∀ i, |z i| ≤ 1) → (∑ i, z i) = 0 → (∑ i, z i • b i) = 0 → z = 0 := by
  classical
  -- A product of `k+1` blocks: starting with one block keeps the index type nonempty.
  have atScale (k : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (G : Type) (_ : Fintype G)
      (_ : AddCommGroup G) (b : ι → G), 0 < Fintype.card ι ∧
      (Fintype.card G : ℝ) ≤ (15/16 : ℝ) ^ (k + 1) * 2 ^ Fintype.card ι ∧
      ∀ z : ι → ℤ, (∀ i, |z i| ≤ 1) → (∑ i, z i) = 0 → (∑ i, z i • b i) = 0 → z = 0 := by
    induction k with
    | zero =>
      obtain ⟨ι, fι, G, fG, aG, b, hpos, hsize, hb⟩ := hblock 1
      refine ⟨ι, fι, G, fG, aG, b, hpos, by simpa using hsize, ?_⟩
      intro z hz hbal hr
      rcases hb z hz hr with hzero | hlarge
      · exact hzero
      · simp [hbal] at hlarge
    | succ k ih =>
      obtain ⟨ι, fι, G, fG, aG, b, hpos, hs, hb⟩ := ih
      obtain ⟨κ, fκ, H, fH, aH, c, _, ht, hc⟩ := hblock ((Fintype.card ι : ℤ) + 1)
      refine ⟨ι ⊕ κ, inferInstance, G × H, inferInstance, inferInstance, joinBlocks b c,
        ?_, ?_, joinBlocks_weak b c hb hc⟩
      · rw [Fintype.card_sum]; omega
      · rw [Fintype.card_prod, Fintype.card_sum, Nat.cast_mul, pow_add (2 : ℝ),
            pow_succ (15/16 : ℝ) (k + 1)]
        calc _ ≤ ((15/16 : ℝ) ^ (k + 1) * 2 ^ Fintype.card ι) * ((15/16 : ℝ) * 2 ^ Fintype.card κ) :=
                mul_le_mul hs ht (by positivity) (by positivity)
             _ = _ := by ring
  intro ε hε
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 15/16) (by norm_num : (15/16 : ℝ) < 1)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 (hlim.eventually_lt_const hε)
  obtain ⟨ι, fι, G, fG, aG, b, hpos, hs, hb⟩ := atScale k
  let d := Fintype.card ι - 1
  have hdim : Fintype.card ι = d + 1 := by dsimp [d]; omega
  let e : ι ≃ Fin (d + 1) := Fintype.equivFinOfCardEq hdim
  refine ⟨d, G, fG, aG, fun i => b (e.symm i), ?_, ?_⟩
  · rw [hdim] at hs
    exact hs.trans_lt (mul_lt_mul_of_pos_right (hk (k + 1) (Nat.le_succ k)) (by positivity))
  · intro z hz hbal hr
    let x (i : ι) := z (e i)
    have hx := hb x (fun i => hz (e i)) ((e.sum_comp z).trans hbal) (by
      simpa only [x, Equiv.symm_apply_apply] using
        (e.sum_comp (fun j => z j • b (e.symm j))).trans hr)
    funext j
    simpa only [x, Equiv.apply_symm_apply, Pi.zero_apply] using congrFun hx (e.symm j)

end DSSCounter.Flow
