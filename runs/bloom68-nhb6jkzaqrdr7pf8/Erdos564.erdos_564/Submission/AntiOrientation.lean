import FormalConjecturesUtil
import Submission.Ultrametric
import Submission.MonotoneChain

/-!
# The Universal Anti-Orientation Theorem for Local-Maximum 4-Tuples
-/

namespace Erdos564

/-- Majority gate `Ψ₁₄₂(x₁, x₂, b) = maj(G(x₁, b), ¬G(x₂, b), G(x₁, x₂))`. -/
def psi142 (G : ℕ → ℕ → Bool) (x1 x2 b : ℕ) : Bool :=
  (G x1 b && !G x2 b) || (G x1 b && G x1 x2) || (!G x2 b && G x1 x2)

/-- Hybrid coloring `χ_hyb(u, v, w)` using `y = msb(clearTop(ζ⁺(u,v,w), b))`. -/
noncomputable def chiHybrid (G : ℕ → ℕ → Bool) (u v w : ℕ) : Bool :=
  let d1 := delta u v
  let d2 := delta v w
  let a := min d1 d2
  let b := max d1 d2
  let z := zetaPlus u v w
  let y := msb (clearTop z b)
  let base :=
    if a < y then
      psi142 G a y b
    else
      let z_low := clearTop (clearTop z b) a
      if z_low ≠ 0 then !(G (msb z_low) b) else !(G a b)
  decide (d2 < d1) ^^ base

lemma testBit_zetaPlus_min {u v w : ℕ} (huv : u < v) (hvw : v < w) :
    (zetaPlus u v w).testBit (min (delta u v) (delta v w)) = true := by
  have hne : delta u v ≠ delta v w := delta_ne_of_lt huv hvw
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [zetaPlus, if_pos hlt, min_eq_left (le_of_lt hlt)]
    set a := delta u v
    have h_uv_a : (u ^^^ v).testBit a = true := testBit_msb (xor_ne_zero_of_lt huv)
    by_cases h_uw_a : (u ^^^ w).testBit a = true
    · have hle : v ^^^ w ≤ u ^^^ w := by
        apply le_of_lt
        have h_vw_a : (v ^^^ w).testBit a = false := by
          rw [Nat.testBit_xor] at h_uv_a h_uw_a ⊢
          cases hb1 : u.testBit a <;> cases hb2 : v.testBit a <;> cases hb3 : w.testBit a <;> simp_all
        refine Nat.lt_of_testBit a h_vw_a h_uw_a fun j hj => ?_
        have h_eq : u.testBit j = v.testBit j := testBit_eq_of_delta_lt (ne_of_lt huv) hj
        simp only [Nat.testBit_xor, h_eq]
      rw [max_eq_left hle, h_uw_a]
    · have h_uw_f : (u ^^^ w).testBit a = false := Bool.eq_false_iff.mpr h_uw_a
      have h_vw_a : (v ^^^ w).testBit a = true := by
        rw [Nat.testBit_xor] at h_uv_a h_uw_f ⊢
        cases hb1 : u.testBit a <;> cases hb2 : v.testBit a <;> cases hb3 : w.testBit a <;> simp_all
      have hle : u ^^^ w ≤ v ^^^ w := by
        apply le_of_lt
        refine Nat.lt_of_testBit a h_uw_f h_vw_a fun j hj => ?_
        have h_eq : u.testBit j = v.testBit j := testBit_eq_of_delta_lt (ne_of_lt huv) hj
        simp only [Nat.testBit_xor, h_eq]
      rw [max_eq_right hle, h_vw_a]
  · rw [zetaPlus, if_neg (not_lt_of_gt hgt), min_eq_right (le_of_lt hgt)]
    set c := delta v w
    have h_vw_c : (v ^^^ w).testBit c = true := testBit_msb (xor_ne_zero_of_lt hvw)
    by_cases h_uw_c : (u ^^^ w).testBit c = true
    · have hle : u ^^^ v ≤ u ^^^ w := by
        apply le_of_lt
        have h_uv_c : (u ^^^ v).testBit c = false := by
          rw [Nat.testBit_xor] at h_vw_c h_uw_c ⊢
          cases hb1 : u.testBit c <;> cases hb2 : v.testBit c <;> cases hb3 : w.testBit c <;> simp_all
        refine Nat.lt_of_testBit c h_uv_c h_uw_c fun j hj => ?_
        have h_eq : v.testBit j = w.testBit j := testBit_eq_of_delta_lt (ne_of_lt hvw) hj
        simp only [Nat.testBit_xor, h_eq]
      rw [max_eq_right hle, h_uw_c]
    · have h_uw_f : (u ^^^ w).testBit c = false := Bool.eq_false_iff.mpr h_uw_c
      have h_uv_c : (u ^^^ v).testBit c = true := by
        rw [Nat.testBit_xor] at h_vw_c h_uw_f ⊢
        cases hb1 : u.testBit c <;> cases hb2 : v.testBit c <;> cases hb3 : w.testBit c <;> simp_all
      have hle : u ^^^ w ≤ u ^^^ v := by
        apply le_of_lt
        refine Nat.lt_of_testBit c h_uw_f h_uv_c fun j hj => ?_
        have h_eq : v.testBit j = w.testBit j := testBit_eq_of_delta_lt (ne_of_lt hvw) hj
        simp only [Nat.testBit_xor, h_eq]
      rw [max_eq_left hle, h_uv_c]

/-- **Universal Anti-Orientation Theorem**:
In any local-maximum 4-tuple `u₁ < u₂ < w₁ < w₂` (`δ(u₁, u₂) = a < b = δ(u₂, w₁) > c = δ(w₁, w₂)`),
it is impossible for all 4 triples to have color `col` under `chiHybrid G` when
`G a b = !col` and `G c b = col`. -/
theorem local_max_anti_orientation (G : ℕ → ℕ → Bool) {u1 u2 w1 w2 : ℕ} {col : Bool}
    (hu : u1 < u2) (huw : u2 < w1) (hw : w1 < w2)
    (hda : delta u1 u2 ≤ delta u2 w1) (hdc : delta w1 w2 ≤ delta u2 w1)
    (hGab : G (delta u1 u2) (delta u2 w1) = !col)
    (hGcb : G (delta w1 w2) (delta u2 w1) = col)
    (hT1 : chiHybrid G u1 u2 w1 = col) (hT2 : chiHybrid G u1 u2 w2 = col)
    (hT3 : chiHybrid G u1 w1 w2 = col) (hT4 : chiHybrid G u2 w1 w2 = col) :
    False := by
  obtain ⟨u_star, w_star, hu_star, hw_star, hd_inc, hd_dec, hz_inc, hz_dec⟩ :=
    zetaPlus_eq_of_EqualStep hu huw hw hda hdc
  set a := delta u1 u2
  set b := delta u2 w1
  set c := delta w1 w2
  have hac_ne : a ≠ c := by
    intro heq
    rw [heq, hGcb] at hGab
    cases col <;> contradiction
  have hd_u2_ws : delta u2 w_star = b := by
    rcases hw_star with rfl | rfl
    · rfl
    · rw [delta_outer_of_lt huw hw, max_eq_left (le_of_lt (lt_of_le_of_ne hdc (delta_ne_of_lt huw hw).symm))]
  have hd_us_w1 : delta u_star w1 = b := by
    rcases hu_star with rfl | rfl
    · rw [delta_outer_of_lt hu huw, max_eq_right (le_of_lt (lt_of_le_of_ne hda (delta_ne_of_lt hu huw)))]
    · rfl
  have hu2_ws : u2 < w_star := by rcases hw_star with rfl | rfl <;> [exact huw; exact huw.trans hw]
  have hus_w1 : u_star < w1 := by rcases hu_star with rfl | rfl <;> [exact hu.trans huw; exact huw]
  have hab : a < b := by rw [← hd_u2_ws]; exact hd_inc
  have hcb : c < b := by rw [← hd_us_w1]; exact hd_dec
  set z := u_star ^^^ w_star
  have hz_a : z.testBit a = true := by
    have h := testBit_zetaPlus_min hu hu2_ws
    rw [hz_inc, hd_u2_ws, min_eq_left (le_of_lt hab)] at h
    exact h
  have hz_c : z.testBit c = true := by
    have h := testBit_zetaPlus_min hus_w1 hw
    rw [hz_dec, hd_us_w1, min_eq_right (le_of_lt hcb)] at h
    exact h
  set y := msb (clearTop z b)
  have ha_le_y : a ≤ y := by
    apply le_msb_of_testBit
    rw [testBit_clearTop_of_ne (ne_of_lt hab)]
    exact hz_a
  have hc_le_y : c ≤ y := by
    apply le_msb_of_testBit
    rw [testBit_clearTop_of_ne (ne_of_lt hcb)]
    exact hz_c
  have h_inc_col : chiHybrid G u1 u2 w_star = col := by
    rcases hw_star with rfl | rfl <;> assumption
  have h_dec_col : chiHybrid G u_star w1 w2 = col := by
    rcases hu_star with rfl | rfl <;> assumption
  by_cases hay : a < y
  · have h_inc_eval : psi142 G a y b = col := by
      dsimp [chiHybrid] at h_inc_col
      rw [hd_u2_ws, hz_inc, min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab),
        decide_eq_false (not_lt_of_gt hab), Bool.false_xor, if_pos hay] at h_inc_col
      exact h_inc_col
    by_cases hcy : c < y
    · have h_dec_eval : (!psi142 G c y b) = col := by
        dsimp [chiHybrid] at h_dec_col
        rw [hd_us_w1, hz_dec, min_eq_right (le_of_lt hcb), max_eq_left (le_of_lt hcb),
          decide_eq_true hcb, Bool.true_xor, if_pos hcy] at h_dec_col
        exact h_dec_col
      dsimp [psi142] at h_inc_eval h_dec_eval
      rw [hGab] at h_inc_eval
      rw [hGcb] at h_dec_eval
      cases col <;> cases hGy : G y b <;> cases hGa : G a y <;> cases hGc : G c y <;> simp_all
    · have hcy_eq : y = c := le_antisymm (not_lt.mp hcy) hc_le_y
      rw [hcy_eq] at h_inc_eval
      dsimp [psi142] at h_inc_eval
      rw [hGab, hGcb] at h_inc_eval
      cases col <;> cases hGa : G a c <;> simp_all
  · have hay_eq : y = a := le_antisymm (not_lt.mp hay) ha_le_y
    have hcy : c < y := lt_of_le_of_ne hc_le_y (hay_eq ▸ hac_ne.symm)
    have h_dec_eval : (!psi142 G c y b) = col := by
      dsimp [chiHybrid] at h_dec_col
      rw [hd_us_w1, hz_dec, min_eq_right (le_of_lt hcb), max_eq_left (le_of_lt hcb),
        decide_eq_true hcb, Bool.true_xor, if_pos hcy] at h_dec_col
      exact h_dec_col
    rw [hay_eq] at h_dec_eval
    dsimp [psi142] at h_dec_eval
    rw [hGab, hGcb] at h_dec_eval
    cases col <;> cases hGc : G c a <;> simp_all

lemma delta_eq_first_of_dec {v : ℕ → ℕ} (hv : StrictMono v)
    (hd : StrictAnti (fun i => delta (v i) (v (i + 1)))) :
    ∀ {i j : ℕ}, i < j → delta (v i) (v j) = delta (v i) (v (i + 1)) := by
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
    have hgt : delta (v (i + m + 1)) (v (i + m + 1 + 1)) < delta (v i) (v (i + 1)) :=
      hd (by omega)
    exact max_eq_left (le_of_lt hgt)

lemma no_mono_dec_seq (k : ℕ) (hk : 1 ≤ k) :
    let M := 2 ^ k
    let t := 2 * k + 2
    ∃ G : ℕ → ℕ → Bool,
      ∀ (v : ℕ → ℕ), StrictMono v → (∀ i, v i < 2 ^ M) →
        StrictAnti (fun i => delta (v i) (v (i + 1))) →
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
  let f (p : Fin t) : Fin M :=
    ⟨d (2 * (t - 1 - p.val)), hd_lt_M (2 * (t - 1 - p.val))⟩
  have hf_mono : StrictMono f := fun p q hpq => hd (by omega)
  let T : Finset (Fin M) := Finset.univ.map ⟨f, hf_mono.injective⟩
  have hT_card : T.card = t := by simp [T]
  obtain ⟨x, hxT, y, hyT, hxy, hGne⟩ := hG_fin T hT_card col
  rcases Finset.mem_map.mp hxT with ⟨p, _, rfl⟩
  rcases Finset.mem_map.mp hyT with ⟨q, _, rfl⟩
  have hpq : p < q := hf_mono.lt_iff_lt.mp hxy
  set idx_l := 2 * (t - 1 - q.val)
  set idx_i := 2 * (t - 1 - p.val)
  have h_lt_idx : idx_l + 2 ≤ idx_i := by omega
  have h_u_v : delta (v idx_l) (v (idx_l + 1)) = d idx_l := rfl
  have h_v_w : delta (v (idx_l + 1)) (v idx_i) = d (idx_l + 1) :=
    delta_eq_first_of_dec hv hd (by omega)
  have h_w_wr : delta (v idx_i) (v (idx_i + 1)) = d idx_i :=
    delta_eq_first_of_dec hv hd (by omega)
  have h_forced := dec_chain_edge_forced G
    (hv (by omega : idx_l < idx_l + 1))
    (hv (by omega : idx_l + 1 < idx_i))
    (hv (by omega : idx_i < idx_i + 1))
    (by rw [h_u_v, h_v_w]; exact hd (by omega))
    (by rw [h_v_w, h_w_wr]; exact hd (by omega))
    (hmono idx_l idx_i (idx_i + 1) (by omega) (by omega) (by omega))
    (hmono idx_l (idx_l + 1) idx_i (by omega) (by omega) (by omega))
  rw [h_w_wr, h_u_v] at h_forced
  dsimp [G, f] at h_forced hGne
  rw [dif_pos (hd_lt_M idx_i), dif_pos (hd_lt_M idx_l)] at h_forced
  exact hGne h_forced

end Erdos564
