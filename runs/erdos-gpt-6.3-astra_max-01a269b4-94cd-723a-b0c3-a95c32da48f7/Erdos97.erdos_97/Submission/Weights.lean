import FormalConjecturesUtil

/-!
# Binary weights for the Erdős 97 construction

Assign a distinct binary digit to each pair. Scaling by four times the first unused
power of two puts every subset sum in `[0, 1/4)` without losing injectivity.
-/

namespace Erdos97.Construction

open Finset

theorem weights_exist :
    ∃ a : (Fin 4 × Fin 19) → ℝ,
      (∀ i, 0 < a i ∧ a i < 1) ∧ Function.Injective a ∧
      (∀ U : Fin 4 → Finset (Fin 19),
        (∑ d : Fin 4, ∑ j ∈ U d, a (d,j)) ∈ Set.Ico (0:ℝ) (1/4)) ∧
      Function.Injective (fun U : Fin 4 → Finset (Fin 19) =>
        ∑ d : Fin 4, ∑ j ∈ U d, a (d,j)) := by
  let e : Fin 4 × Fin 19 ↪ ℕ := finProdFinEquiv.toEmbedding.trans Fin.valEmbedding
  let N (s : Finset (Fin 4 × Fin 19)) := ∑ k ∈ s.map e, (2 : ℕ) ^ k
  let M : ℕ := 2 ^ (4 * 19)
  let C := (M : ℝ) * 4
  have hC : 0 < C := by unfold C M; positivity
  let a (i : Fin 4 × Fin 19) : ℝ := 2 ^ e i / C
  have hsum (s : Finset (Fin 4 × Fin 19)) : (∑ i ∈ s, a i) = (N s : ℝ) / C := by
    simp only [N, sum_map, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, sum_div, a]
  have hinj : Function.Injective (fun s : Finset (Fin 4 × Fin 19) => ∑ i ∈ s, a i) := by
    intro s t h
    simp only [hsum, div_left_inj' hC.ne', Nat.cast_inj] at h
    exact map_injective e (geomSum_injective le_rfl h)
  have hbound (s : Finset (Fin 4 × Fin 19)) : (∑ i ∈ s, a i) ∈ Set.Ico (0 : ℝ) (1/4) := by
    have hlt : N s < M := by
      apply Nat.geomSum_lt le_rfl
      intro k hk
      obtain ⟨i, -, rfl⟩ := mem_map.mp hk
      exact (finProdFinEquiv i).isLt
    rw [hsum, Set.mem_Ico, div_lt_div_iff₀ hC (by norm_num : (0 : ℝ) < 4), one_mul]
    exact ⟨by positivity, mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) (by norm_num)⟩
  -- View a profile as a single subset of pairs, with fibers given by U.
  let S (U : Fin 4 → Finset (Fin 19)) : Finset (Fin 4 × Fin 19) :=
    univ.filter fun i => i.2 ∈ U i.1
  have hS (U : Fin 4 → Finset (Fin 19)) :
      (∑ i ∈ S U, a i) = ∑ d : Fin 4, ∑ j ∈ U d, a (d,j) :=
    sum_finset_product (S U) univ U (by intro i; simp [S])
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi : a i < 1 / 4 := by simpa only [sum_singleton] using (hbound {i}).2
    exact ⟨by unfold a; positivity, hi.trans (by norm_num)⟩
  · intro i j h
    apply Finset.singleton_inj.mp
    apply hinj
    simpa only [sum_singleton] using h
  · intro U
    rw [← hS]
    exact hbound _
  · intro U V h
    have hUV : S U = S V := hinj (by simpa only [hS] using h)
    funext d
    ext j
    simpa [S] using Finset.ext_iff.mp hUV (d, j)

end Erdos97.Construction
