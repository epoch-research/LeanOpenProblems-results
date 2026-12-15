import FormalConjecturesUtil
import Submission.Ultrametric
import Submission.Counting

/-!
# The Universal Monotone Chain Theorem for `χ₅₁`
-/

namespace Erdos564

/-- Remainder of `z` after clearing its most significant bit `b`. -/
def clearTop (z b : ℕ) : ℕ := z ^^^ (2 ^ b)

lemma testBit_clearTop_of_ne {z b m : ℕ} (hm : m ≠ b) :
    (clearTop z b).testBit m = z.testBit m := by
  simp only [clearTop, Nat.testBit_xor, Nat.testBit_two_pow_of_ne hm.symm, Bool.xor_false]

lemma testBit_clearTop_self {z b : ℕ} (hz : z.testBit b = true) :
    (clearTop z b).testBit b = false := by
  simp only [clearTop, Nat.testBit_xor, Nat.testBit_two_pow_self, hz, Bool.xor_self]

/-- Extracted first coordinate `s₅₁(u, v, w)` for `u < v < w`. -/
noncomputable def coord51 (u v w : ℕ) : ℕ :=
  let d1 := delta u v
  let d2 := delta v w
  let a := min d1 d2
  let b := max d1 d2
  let z_rem := clearTop (u ^^^ w) b
  if z_rem ≠ 0 ∧ msb z_rem < a then msb z_rem else a

/-- The 1-line coloring `χ₅₁(u, v, w)`. -/
noncomputable def chi51 (G : ℕ → ℕ → Bool) (u v w : ℕ) : Bool :=
  let d1 := delta u v
  let d2 := delta v w
  let b := max d1 d2
  decide (d2 < d1) ^^ !(G (coord51 u v w) b)

/-- **Universal Monotone Increasing Chain Lemma**:
If `v₀ < u < v < w` has `δ(v₀, u) = d_i < d_j = δ(u, v) < d_l = δ(v, w)`, and both
`(v₀, u, w)` and `(u, v, w)` have color `col` under `chi51 G`, then `G d_i d_l = !col`. -/
theorem inc_chain_edge_forced (G : ℕ → ℕ → Bool) {v0 u v w : ℕ} {col : Bool}
    (hv0u : v0 < u) (huv : u < v) (hvw : v < w)
    (hd_ij : delta v0 u < delta u v) (hd_jl : delta u v < delta v w)
    (h1 : chi51 G v0 u w = col) (h2 : chi51 G u v w = col) :
    G (delta v0 u) (delta v w) = !col := by
  set di := delta v0 u
  set dj := delta u v
  set dl := delta v w
  have hd_il : di < dl := hd_ij.trans hd_jl
  have huw : u < w := huv.trans hvw
  have hv0w : v0 < w := hv0u.trans huw
  have h_duw : delta u w = dl := by
    rw [delta_outer_of_lt huv hvw, max_eq_right (le_of_lt hd_jl)]
  have h_dv0w : delta v0 w = dl := by
    rw [delta_outer_of_lt hv0u huw, h_duw, max_eq_right (le_of_lt hd_il)]
  by_contra hG_ne
  have hG : G di dl = col := by cases h : G di dl <;> cases col <;> simp_all
  -- Step 1: Analyze triple (v0, u, w) where d1 = di < dl = d2
  have h1_coord : coord51 v0 u w ≠ di := by
    intro heq
    dsimp [chi51] at h1
    rw [h_duw, decide_eq_false (not_lt_of_gt hd_il), Bool.false_xor,
      max_eq_right (le_of_lt hd_il), heq, hG] at h1
    cases col <;> contradiction
  dsimp [coord51] at h1_coord
  rw [h_duw, min_eq_left (le_of_lt hd_il), max_eq_right (le_of_lt hd_il)] at h1_coord
  set z0 := clearTop (v0 ^^^ w) dl
  have hz0 : z0 ≠ 0 ∧ msb z0 < di := by
    by_contra hnot
    exact h1_coord (if_neg hnot)
  -- Step 2: Analyze triple (u, v, w) where d1 = dj < dl = d2
  set zi := clearTop (u ^^^ w) dl
  have hzi_di : zi.testBit di = true := by
    have h_ne_dl : di ≠ dl := ne_of_lt hd_il
    rw [testBit_clearTop_of_ne h_ne_dl]
    have h_v0u_di : (v0 ^^^ u).testBit di = true := testBit_msb (xor_ne_zero_of_lt hv0u)
    have h_v0w_di : (v0 ^^^ w).testBit di = false := by
      rw [← testBit_clearTop_of_ne h_ne_dl]
      exact testBit_eq_false_of_msb_lt hz0.1 hz0.2
    rw [Nat.testBit_xor] at h_v0u_di h_v0w_di ⊢
    cases hv0 : v0.testBit di <;> cases hu_b : u.testBit di <;> cases hw_b : w.testBit di <;>
      simp_all
  have hzi_ne : zi ≠ 0 := by
    intro h0
    rw [h0] at hzi_di
    simp at hzi_di
  have hzi_msb : msb zi = di := by
    rw [msb_eq_iff hzi_ne]
    refine ⟨hzi_di, fun m hm => ?_⟩
    by_cases h_eq_dl : m = dl
    · subst h_eq_dl
      have h_uw_dl : (u ^^^ w).testBit dl = true := by
        rw [← h_duw]
        exact testBit_msb (xor_ne_zero_of_lt huw)
      exact testBit_clearTop_self h_uw_dl
    · by_cases h_gt_dl : dl < m
      · rw [testBit_clearTop_of_ne h_eq_dl]
        rw [← h_duw] at h_gt_dl
        exact testBit_eq_false_of_msb_lt (xor_ne_zero_of_lt huw) h_gt_dl
      · rw [testBit_clearTop_of_ne h_eq_dl]
        have h_v0u_m : (v0 ^^^ u).testBit m = false :=
          testBit_eq_false_of_msb_lt (xor_ne_zero_of_lt hv0u) hm
        have h_v0w_m : (v0 ^^^ w).testBit m = false := by
          rw [← testBit_clearTop_of_ne h_eq_dl]
          exact testBit_eq_false_of_msb_lt hz0.1 (hz0.2.trans hm)
        rw [Nat.testBit_xor] at h_v0u_m h_v0w_m ⊢
        cases hv0 : v0.testBit m <;> cases hu_b : u.testBit m <;> cases hw_b : w.testBit m <;>
          simp_all
  have h2_coord : coord51 u v w = di := by
    dsimp [coord51]
    rw [min_eq_left (le_of_lt hd_jl), max_eq_right (le_of_lt hd_jl)]
    change (if zi ≠ 0 ∧ msb zi < dj then msb zi else dj) = di
    rw [if_pos ⟨hzi_ne, hzi_msb.symm ▸ hd_ij⟩, hzi_msb]
  dsimp [chi51] at h2
  rw [decide_eq_false (not_lt_of_gt hd_jl), Bool.false_xor,
    max_eq_right (le_of_lt hd_jl), h2_coord, hG] at h2
  cases col <;> contradiction

/-- **Universal Monotone Decreasing Chain Lemma**:
If `u < v < w < w_r` has `δ(u, v) = d_l > d_j = δ(v, w) > d_i = δ(w, w_r)`, and both
`(u, w, w_r)` and `(u, v, w)` have color `col` under `chi51 G`, then `G d_i d_l = col`. -/
theorem dec_chain_edge_forced (G : ℕ → ℕ → Bool) {u v w wr : ℕ} {col : Bool}
    (huv : u < v) (hvw : v < w) (hwwr : w < wr)
    (hd_lj : delta v w < delta u v) (hd_ji : delta w wr < delta v w)
    (h1 : chi51 G u w wr = col) (h2 : chi51 G u v w = col) :
    G (delta w wr) (delta u v) = col := by
  set dl := delta u v
  set dj := delta v w
  set di := delta w wr
  have hd_li : di < dl := hd_ji.trans hd_lj
  have huw : u < w := huv.trans hvw
  have huwr : u < wr := huw.trans hwwr
  have h_duw : delta u w = dl := by
    rw [delta_outer_of_lt huv hvw, max_eq_left (le_of_lt hd_lj)]
  by_contra hG_ne
  have hG : G di dl = !col := by cases h : G di dl <;> cases col <;> simp_all
  -- Step 1: Analyze triple (u, w, wr) where d1 = dl > di = d2
  have h1_coord : coord51 u w wr ≠ di := by
    intro heq
    dsimp [chi51] at h1
    rw [h_duw, decide_eq_true hd_li, Bool.true_xor,
      max_eq_left (le_of_lt hd_li), heq, hG] at h1
    cases col <;> contradiction
  dsimp [coord51] at h1_coord
  rw [h_duw, min_eq_right (le_of_lt hd_li), max_eq_left (le_of_lt hd_li)] at h1_coord
  set z0 := clearTop (u ^^^ wr) dl
  have hz0 : z0 ≠ 0 ∧ msb z0 < di := by
    by_contra hnot
    exact h1_coord (if_neg hnot)
  -- Step 2: Analyze triple (u, v, w) where d1 = dl > dj = d2
  set zi := clearTop (u ^^^ w) dl
  have hzi_di : zi.testBit di = true := by
    have h_ne_dl : di ≠ dl := ne_of_lt hd_li
    rw [testBit_clearTop_of_ne h_ne_dl]
    have h_wwr_di : (w ^^^ wr).testBit di = true := testBit_msb (xor_ne_zero_of_lt hwwr)
    have h_uwr_di : (u ^^^ wr).testBit di = false := by
      rw [← testBit_clearTop_of_ne h_ne_dl]
      exact testBit_eq_false_of_msb_lt hz0.1 hz0.2
    rw [Nat.testBit_xor] at h_wwr_di h_uwr_di ⊢
    cases hu_b : u.testBit di <;> cases hw_b : w.testBit di <;> cases hwr_b : wr.testBit di <;>
      simp_all
  have hzi_ne : zi ≠ 0 := by
    intro h0
    rw [h0] at hzi_di
    simp at hzi_di
  have hzi_msb : msb zi = di := by
    rw [msb_eq_iff hzi_ne]
    refine ⟨hzi_di, fun m hm => ?_⟩
    by_cases h_eq_dl : m = dl
    · subst h_eq_dl
      have h_uw_dl : (u ^^^ w).testBit dl = true := by
        rw [← h_duw]
        exact testBit_msb (xor_ne_zero_of_lt huw)
      exact testBit_clearTop_self h_uw_dl
    · by_cases h_gt_dl : dl < m
      · rw [testBit_clearTop_of_ne h_eq_dl]
        rw [← h_duw] at h_gt_dl
        exact testBit_eq_false_of_msb_lt (xor_ne_zero_of_lt huw) h_gt_dl
      · rw [testBit_clearTop_of_ne h_eq_dl]
        have h_wwr_m : (w ^^^ wr).testBit m = false :=
          testBit_eq_false_of_msb_lt (xor_ne_zero_of_lt hwwr) hm
        have h_uwr_m : (u ^^^ wr).testBit m = false := by
          rw [← testBit_clearTop_of_ne h_eq_dl]
          exact testBit_eq_false_of_msb_lt hz0.1 (hz0.2.trans hm)
        rw [Nat.testBit_xor] at h_wwr_m h_uwr_m ⊢
        cases hu_b : u.testBit m <;> cases hw_b : w.testBit m <;> cases hwr_b : wr.testBit m <;>
          simp_all
  have h2_coord : coord51 u v w = di := by
    dsimp [coord51]
    rw [min_eq_right (le_of_lt hd_lj), max_eq_left (le_of_lt hd_lj)]
    change (if zi ≠ 0 ∧ msb zi < dj then msb zi else dj) = di
    rw [if_pos ⟨hzi_ne, hzi_msb.symm ▸ hd_ji⟩, hzi_msb]
  dsimp [chi51] at h2
  rw [decide_eq_true hd_lj, Bool.true_xor,
    max_eq_left (le_of_lt hd_lj), h2_coord, hG] at h2
  cases col <;> contradiction

/-- **Universal Equal-Step Conflict Lemma for `χ₅₁`**:
In any 4-tuple `u₁ < u₂ < w₁ < w₂` with `δ(u₁, u₂) = δ(w₁, w₂)`, the triples
`(u₁, u₂, w₂)` and `(u₁, w₁, w₂)` have opposite colors under `chi51 G`. -/
theorem equal_step_chi51_conflict (G : ℕ → ℕ → Bool) {u1 u2 w1 w2 : ℕ} {col : Bool}
    (hu : u1 < u2) (huw : u2 < w1) (hw : w1 < w2)
    (heq : delta u1 u2 = delta w1 w2)
    (h1 : chi51 G u1 u2 w2 = col) (h2 : chi51 G u1 w1 w2 = col) :
    False := by
  obtain ⟨hd1, hd2⟩ := delta_lt_mid_of_eq hu huw hw heq
  have hd1_lt : delta u1 u2 < delta u2 w1 := lt_of_le_of_ne hd1 (delta_ne_of_lt hu huw)
  have hd2_lt : delta w1 w2 < delta u2 w1 := lt_of_le_of_ne hd2 (delta_ne_of_lt huw hw).symm
  have h_u2w2 : delta u2 w2 = delta u2 w1 := by
    rw [delta_outer_of_lt huw hw, max_eq_left (le_of_lt hd2_lt)]
  have h_u1w1 : delta u1 w1 = delta u2 w1 := by
    rw [delta_outer_of_lt hu huw, max_eq_right (le_of_lt hd1_lt)]
  have h_coord : coord51 u1 u2 w2 = coord51 u1 w1 w2 := by
    dsimp [coord51]
    rw [h_u2w2, h_u1w1, heq, min_comm, max_comm]
  dsimp [chi51] at h1 h2
  rw [h_u2w2, h_coord, decide_eq_false (not_lt_of_gt hd1_lt),
    max_eq_right (le_of_lt hd1_lt)] at h1
  rw [h_u1w1, ← heq, decide_eq_true hd1_lt, max_eq_left (le_of_lt hd1_lt)] at h2
  rw [← h1] at h2
  cases hb : G (coord51 u1 w1 w2) (delta u2 w1) <;> simp_all

lemma delta_eq_last_of_inc {v : ℕ → ℕ} (hv : StrictMono v)
    (hd : StrictMono (fun i => delta (v i) (v (i + 1)))) :
    ∀ {i j : ℕ}, i < j → delta (v i) (v j) = delta (v (j - 1)) (v j) := by
  intro i j hij
  obtain ⟨m, rfl⟩ : ∃ m, j = i + m + 1 := ⟨j - i - 1, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hij' : i < i + m + 1 := by omega
    have h_eq : i + (m + 1) + 1 = (i + m + 1) + 1 := by omega
    rw [h_eq]
    have hstep : v (i + m + 1) < v (i + m + 1 + 1) := hv (by omega)
    rw [delta_outer_of_lt (hv hij') hstep, ih hij']
    have hlt : delta (v (i + m)) (v (i + m + 1)) < delta (v (i + m + 1)) (v (i + m + 1 + 1)) :=
      hd (by omega)
    simpa using max_eq_right (le_of_lt hlt)

lemma no_mono_inc_seq (k : ℕ) (hk : 1 ≤ k) :
    let M := 2 ^ k
    let t := 2 * k + 2
    ∃ G : ℕ → ℕ → Bool,
      ∀ (v : ℕ → ℕ), StrictMono v → (∀ i, v i < 2 ^ M) →
        StrictMono (fun i => delta (v i) (v (i + 1))) →
        ∀ col : Bool, ¬ (∀ i j l, i < j → j < l → l ≤ 2 * t → chi51 G (v i) (v j) (v l) = col) := by
  classical
  intro M t
  obtain ⟨G_fin, hG_fin⟩ := exists_ramsey_matrix k hk
  let G (x y : ℕ) : Bool :=
    if hx : x < M then if hy : y < M then G_fin (⟨x, hx⟩, ⟨y, hy⟩) else false else false
  refine ⟨G, fun v hv hvM hd col hmono => ?_⟩
  let d (i : ℕ) : ℕ := delta (v i) (v (i + 1))
  have hd_lt_M : ∀ i, d i < M := fun i =>
    msb_lt_of_lt_two_pow (xor_ne_zero_of_lt (hv (Nat.lt_succ_self i)))
      ((Nat.xor_lt_two_pow (hvM i) (hvM (i + 1))))
  let f (p : Fin t) : Fin M := ⟨d (2 * p.val + 1), hd_lt_M (2 * p.val + 1)⟩
  have hf_mono : StrictMono f := fun p q hpq => hd (by omega)
  let T : Finset (Fin M) := Finset.univ.map ⟨f, hf_mono.injective⟩
  have hT_card : T.card = t := by simp [T]
  obtain ⟨x, hxT, y, hyT, hxy, hGne⟩ := hG_fin T hT_card (!col)
  rcases Finset.mem_map.mp hxT with ⟨p, _, rfl⟩
  rcases Finset.mem_map.mp hyT with ⟨q, _, rfl⟩
  have hpq : p < q := hf_mono.lt_iff_lt.mp hxy
  have h_v0_u : delta (v 0) (v (2 * p.val + 2)) = d (2 * p.val + 1) :=
    delta_eq_last_of_inc hv hd (by omega)
  have h_u_v : delta (v (2 * p.val + 2)) (v (2 * q.val + 1)) = d (2 * q.val) :=
    delta_eq_last_of_inc hv hd (by omega)
  have h_v_w : delta (v (2 * q.val + 1)) (v (2 * q.val + 2)) = d (2 * q.val + 1) := rfl
  have h_forced := inc_chain_edge_forced G
    (hv (by omega : 0 < 2 * p.val + 2))
    (hv (by omega : 2 * p.val + 2 < 2 * q.val + 1))
    (hv (by omega : 2 * q.val + 1 < 2 * q.val + 2))
    (by rw [h_v0_u, h_u_v]; exact hd (by omega))
    (by rw [h_u_v, h_v_w]; exact hd (by omega))
    (hmono 0 (2 * p.val + 2) (2 * q.val + 2) (by omega) (by omega) (by omega))
    (hmono (2 * p.val + 2) (2 * q.val + 1) (2 * q.val + 2) (by omega) (by omega) (by omega))
  rw [h_v0_u, h_v_w] at h_forced
  dsimp [G, f] at h_forced hGne
  rw [dif_pos (hd_lt_M (2 * p.val + 1)), dif_pos (hd_lt_M (2 * q.val + 1))] at h_forced
  exact hGne h_forced

end Erdos564
