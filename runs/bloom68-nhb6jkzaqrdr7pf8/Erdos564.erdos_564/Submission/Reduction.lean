import FormalConjecturesUtil
import Submission.Ramsey3Nonempty

/-!
# Reductions for Erdős Problem 564
-/

namespace Erdos564

open Combinatorics Real Filter

theorem hypergraphRamsey3_mono {n n' : ℕ} (h : n ≤ n') :
    hypergraphRamsey 3 n ≤ hypergraphRamsey 3 n' := by
  apply le_csInf (hypergraphRamsey3_set_nonempty n')
  intro m hm
  apply Nat.sInf_le
  intro c
  obtain ⟨S', hS'card, color, hS'mono⟩ := hm c
  obtain ⟨S, hSS', hScard⟩ := Finset.exists_subset_card_eq (h.trans hS'card.symm.le)
  exact ⟨S, hScard, color, fun e he he3 => hS'mono e (he.trans hSS') he3⟩

private lemma orderEmbOfFin_three {m : ℕ} {a b d : Fin m} (hab : a < b) (hbd : b < d) :
    let e : Finset (Fin m) := {a, b, d}
    ∃ he : e.card = 3,
      e.orderEmbOfFin he 0 = a ∧ e.orderEmbOfFin he 1 = b ∧ e.orderEmbOfFin he 2 = d := by
  have had : a < d := hab.trans hbd
  have hab_ne : a ≠ b := ne_of_lt hab
  have hbd_ne : b ≠ d := ne_of_lt hbd
  have had_ne : a ≠ d := ne_of_lt had
  let e : Finset (Fin m) := {a, b, d}
  have he : e.card = 3 := by
    change (insert a (insert b ({d} : Finset (Fin m)))).card = 3
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbd_ne]
    · simp [hab_ne, had_ne]
  refine ⟨he, ?_⟩
  let f := e.orderEmbOfFin he
  have hmem : ∀ i : Fin 3, f i ∈ e := fun i => Finset.orderEmbOfFin_mem e he i
  have h01 : f 0 < f 1 := f.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : f 1 < f 2 := f.strictMono (by decide : (1 : Fin 3) < 2)
  have h0 : f 0 = a ∨ f 0 = b ∨ f 0 = d := by simpa [e] using hmem 0
  have h1 : f 1 = a ∨ f 1 = b ∨ f 1 = d := by simpa [e] using hmem 1
  have h2 : f 2 = a ∨ f 2 = b ∨ f 2 = d := by simpa [e] using hmem 2
  rcases h0 with h0a | h0b | h0d <;> rcases h1 with h1a | h1b | h1d <;> rcases h2 with h2a | h2b | h2d
  all_goals
    first
    | (rw [h0a, h1b, h2d]; exact ⟨rfl, rfl, rfl⟩)
    | omega

theorem le_hypergraphRamsey3_of_no_mono_seq {N n : ℕ}
    (chi : ℕ → ℕ → ℕ → Bool)
    (hno : ∀ (v : Fin n → ℕ), StrictMono v → (∀ i, v i < N) →
      ∀ col : Bool, ∃ i j k : Fin n, i < j ∧ j < k ∧ chi (v i) (v j) (v k) ≠ col) :
    N ≤ hypergraphRamsey 3 n := by
  classical
  apply le_csInf (hypergraphRamsey3_set_nonempty n)
  intro m hm
  by_contra! hlt
  let c : Finset (Fin m) → Bool := fun e =>
    if h : e.card = 3 then
      let t := e.orderEmbOfFin h
      chi (t 0).val (t 1).val (t 2).val
    else false
  obtain ⟨S, hScard, col, hSmono⟩ := hm c
  let emb := S.orderEmbOfFin hScard
  let v : Fin n → ℕ := fun i => (emb i).val
  have hv_mono : StrictMono v := fun i j hij => emb.strictMono hij
  have hv_lt : ∀ i, v i < N := fun i => (emb i).isLt.trans hlt
  obtain ⟨i, j, k, hij, hjk, hne⟩ := hno v hv_mono hv_lt col
  have hab : emb i < emb j := emb.strictMono hij
  have hbd : emb j < emb k := emb.strictMono hjk
  obtain ⟨he, h0, h1, h2⟩ := orderEmbOfFin_three hab hbd
  let e : Finset (Fin m) := {emb i, emb j, emb k}
  have heS : e ⊆ S := by
    intro x hx
    simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem S hScard _
  have hce : c e = col := hSmono e heS he
  have hce_eq : c e = chi (v i) (v j) (v k) := by
    dsimp [c]
    rw [dif_pos he, h0, h1, h2]
  exact hne (hce_eq.symm.trans hce)

theorem erdos_564_of_step_bound {C : ℕ} (hC : 0 < C)
    (hstep : ∀ k : ℕ, 4 ≤ k → 2 ^ (2 ^ k) ≤ hypergraphRamsey 3 (C * k)) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (2 : ℝ) ^ (c * n) ≤ hypergraphRamsey 3 n := by
  refine ⟨1 / (2 * (C : ℝ)), by positivity, ?_⟩
  rw [ eventually_atTop ]
  refine ⟨8 * C, fun n hn => ?_⟩
  set k := n / C
  have hk4 : 4 ≤ k := by
    rw [Nat.le_div_iff_mul_le hC]
    omega
  have hCk : C * k ≤ n := Nat.mul_div_le n C
  have h_ramsey : (2 ^ (2 ^ k) : ℕ) ≤ hypergraphRamsey 3 n :=
    (hstep k hk4).trans (hypergraphRamsey3_mono hCk)
  have hcn_le : (1 / (2 * (C : ℝ))) * (n : ℝ) ≤ (k : ℝ) := by
    have hn_lt : n < C * (k + 1) := Nat.lt_mul_div_succ n hC
    have hn_le_nat : n ≤ C * (2 * k) :=
      (le_of_lt hn_lt).trans (Nat.mul_le_mul_left C (by omega))
    have hn_le : (n : ℝ) ≤ (C : ℝ) * (2 * (k : ℝ)) := by exact_mod_cast hn_le_nat
    have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have h_exp1 : (2 : ℝ) ^ ((1 / (2 * (C : ℝ))) * (n : ℝ)) ≤ (2 ^ k : ℕ) := by
    calc (2 : ℝ) ^ ((1 / (2 * (C : ℝ))) * (n : ℝ))
        ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hcn_le
      _ = ((2 ^ k : ℕ) : ℝ) := by norm_cast
  have h_exp2 : (2 : ℝ) ^ (2 : ℝ) ^ ((1 / (2 * (C : ℝ))) * (n : ℝ)) ≤ ((2 ^ (2 ^ k) : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ (2 : ℝ) ^ ((1 / (2 * (C : ℝ))) * (n : ℝ))
        ≤ (2 : ℝ) ^ ((2 ^ k : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h_exp1
      _ = ((2 ^ (2 ^ k) : ℕ) : ℝ) := by norm_cast
  exact h_exp2.trans (by exact_mod_cast h_ramsey)

end Erdos564
