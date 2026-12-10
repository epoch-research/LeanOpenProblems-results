import Submission.CoreGapPeeling

/-!
# The dense core gap

Write `m = S.card` and `ell = m.log2 + 1`. At the scales
`pᵢ = ell^(8 * 64^i)`, successively weaker cores are nested. There are
enough admissible scales for growth by `64^4` at every step to contradict
the lower bound on the initial core. Two consecutive cores at a slow step
give the interior `W` and its shell `Z`.

`dense_core_gap` allows any prescribed absolute lower bound on `p`.
`dense_core_gap_of_log` gives an explicit sufficient size hypothesis.
All powers, thresholds, and quotients in both the hypotheses and guarantees
are in `ℕ`.
-/

namespace EG184.CoreGap

/-- The successive denominators for the degree thresholds. -/
def scale (ell i : ℕ) : ℕ := ell ^ (8 * 64 ^ i)

@[simp] theorem scale_zero (ell : ℕ) : scale ell 0 = ell^8 := by simp [scale]

theorem scale_succ (ell i : ℕ) : scale ell (i+1) = (scale ell i)^64 := by
  unfold scale
  rw [pow_succ (64 : ℕ) i, ← Nat.mul_assoc, Nat.pow_mul]

theorem scale_mono {ell : ℕ} (he : 0 < ell) : Monotone (scale ell) := by
  intro i j hij
  exact Nat.pow_le_pow_right he (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hij))

private theorem room_in_block (n : ℕ) (hn : 4 ≤ n) : 960000*(n+1) < 64^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    calc
      960000*(n+1+1) ≤ 960000*(n+1)*64 := by omega
      _ < 64^(n+1) := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)

/-- Group the binary digits of `ell` in blocks of twelve. With
`n = ell.log2 / 12`, we have `2^(12*n) ≤ ell < 2^(12*(n+1))`.
Thus `j = n+1` suffices for the cardinality comparison while `pₙ^10000 ≤ m`.
The upper bound is needed only for `i < j`, not at `j` itself. -/
theorem scale_window {m : ℕ} (hbig : 2^48 ≤ m.log2 + 1) :
    ∃ j : ℕ, (m.log2 + 1)^2 ≤ (64^4)^j ∧
      ∀ i < j, (scale (m.log2 + 1) i)^10000 ≤ m := by
  let ell := m.log2 + 1
  let n := ell.log2 / 12
  have he : 0 < ell := Nat.succ_pos _
  have hm : m ≠ 0 := by rintro rfl; norm_num at hbig
  have hlog : 48 ≤ ell.log2 := (Nat.le_log2 he.ne').mpr hbig
  have hn : 4 ≤ n := by dsimp [n]; omega
  have hlo : (64^n)^2 ≤ ell := calc
    (64^n)^2 = 2^(12*n) := by rw [Nat.pow_right_comm 64 n 2, Nat.pow_mul 2 12 n]
    _ ≤ 2^ell.log2 := Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega)
    _ ≤ ell := Nat.log2_self_le he.ne'
  have hhi : ell < 2^(12*(n+1)) := Nat.lt_log2_self.trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega))
  have count : ell^2 ≤ (64^4)^(n+1) := calc
    ell^2 ≤ (2^(12*(n+1)))^2 := Nat.pow_le_pow_left hhi.le 2
    _ = (64^4)^(n+1) := by rw [Nat.pow_mul 2 12, Nat.pow_right_comm _ (n+1) 2]; rfl
  refine ⟨n+1, count, ?_⟩
  intro i hi
  have hi64 : 64^i ≤ 64^n := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hi)
  have expo : (12*(n+1))*(8*64^i)*10000 < ell := calc
    (12*(n+1))*(8*64^i)*10000 = (960000*(n+1))*64^i := by ring
    _ ≤ (960000*(n+1))*64^n := Nat.mul_le_mul_left _ hi64
    _ < 64^n * 64^n := Nat.mul_lt_mul_of_pos_right (room_in_block n hn) (by positivity)
    _ ≤ ell := by simpa only [pow_two] using hlo
  rw [scale, ← Nat.pow_mul]
  calc
    ell^((8*64^i)*10000) ≤ (2^(12*(n+1)))^((8*64^i)*10000) := Nat.pow_le_pow_left hhi.le _
    _ = 2^((12*(n+1))*(8*64^i)*10000) := by simp only [← Nat.pow_mul, Nat.mul_assoc]
    _ ≤ 2^m.log2 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ expo)
    _ ≤ m := Nat.log2_self_le hm

end EG184.CoreGap

namespace EG184

/-- A dense interior with a small shell and uniformly few neighbors into the
interior from anywhere outside the shell. All sizes refer to the original `S`. -/
structure DenseCoreGap (S : Finset ℕ) (F : Finset Edge) (p : ℕ) (W Z : Finset ℕ) : Prop where
  W_sub : W ⊆ S
  Z_sub : Z ⊆ S \ W
  Z_card : Z.card ≤ 64^4 * W.card
  p_lower : (S.card.log2 + 1)^8 ≤ p
  p_upper : p^10000 ≤ S.card
  W_nonempty : W.Nonempty
  W_card : S.card / (2*p) ≤ W.card
  degree : ∀ w ∈ W, S.card / (2*p) ≤ (N F W w).card
  outside : ∀ b ∈ S \ (W ∪ Z), (N F W b).card ≤ S.card / p^64

/-- Core gap with an explicit absolute lower bound on the logarithmic order. -/
theorem dense_core_gap_of_log {S : Finset ℕ} {F : Finset Edge}
    (hm : 2^48 ≤ S.card.log2 + 1) (hF : Valid S F)
    (he : S.card^2 / (S.card.log2 + 1)^4 < F.card) :
    ∃ (p : ℕ) (W Z : Finset ℕ), DenseCoreGap S F p W Z := by
  let m := S.card
  let ell := m.log2 + 1
  let P := CoreGap.scale ell
  let C := fun i => CoreGap.core S F (m / P i)
  have hell : 2 ≤ ell := (by decide : 2 ≤ 2^48).trans hm
  have hell0 : 0 < ell := by omega
  obtain ⟨j, hcount, hcap⟩ := CoreGap.scale_window hm
  have ppos (i : ℕ) : 0 < P i := Nat.pow_pos hell0
  have nest {a b : ℕ} (h : a ≤ b) : C a ⊆ C b :=
    CoreGap.core_antitone S F (Nat.div_le_div_left (CoreGap.scale_mono hell0 h) (ppos a))
  have csub (i : ℕ) : C i ⊆ S := CoreGap.core_sub ..
  have seed : m < ell^2 * (C 0).card := by
    simpa only [C, P, CoreGap.scale_zero] using CoreGap.initial_core_size hell hF he
  have last : (C j).card < (64^4)^j * (C 0).card := calc
    (C j).card ≤ m := Finset.card_le_card (csub j)
    _ < ell^2 * (C 0).card := seed
    _ ≤ (64^4)^j * (C 0).card := Nat.mul_le_mul_right _ hcount
  obtain ⟨i, hi, hgap⟩ := CoreGap.exists_slow_step (fun t => (C t).card) (64^4) j last
  let p := P i
  let W := C i
  let V := C (i+1)
  let Z := V \ W
  have hWV : W ⊆ V := nest (Nat.le_succ i)
  have h0 : (C 0).Nonempty := by
    apply Finset.card_pos.mp
    by_cases h : (C 0).card = 0
    · simp [h] at seed
    · omega
  have hW : W.Nonempty := h0.mono (nest (Nat.zero_le i))
  have hdeg (w : ℕ) (hw : w ∈ W) : m / (2*p) ≤ (N F W w).card :=
    (Nat.div_le_div_left (by omega : p ≤ 2*p) (ppos i)).trans
      (CoreGap.core_minDegree S F (m/p) w hw)
  refine ⟨p, W, Z, {
    W_sub := csub i
    Z_sub := Finset.sdiff_subset_sdiff_left W (csub (i+1))
    Z_card := (Finset.card_le_card (show Z ⊆ V from Finset.sdiff_subset)).trans hgap
    p_lower := ?_
    p_upper := by dsimp only [p, P, ell, m]; exact hcap i hi
    W_nonempty := hW
    W_card := ?_
    degree := hdeg
    outside := ?_ }⟩
  · simpa only [CoreGap.scale_zero] using CoreGap.scale_mono hell0 (Nat.zero_le i)
  · obtain ⟨w, hw⟩ := hW
    exact (hdeg w hw).trans (Finset.card_le_card (Finset.filter_subset _ _))
  · intro b hb
    have hbV : b ∈ S \ V := by rwa [show W ∪ Z = V from Finset.union_sdiff_of_subset hWV] at hb
    have hout : (N F W b).card < m / P (i+1) :=
      (CoreGap.degree_mono F hWV b).trans_lt (CoreGap.degree_outside_core hbV)
    simpa only [P, CoreGap.scale_succ] using hout.le

/-- Dense core gap for all sufficiently large orders. The cutoff is uniform in
`S,F` and can be increased to enforce *any* prescribed constant `pmin`. -/
theorem dense_core_gap (pmin : ℕ) :
    ∃ M : ℕ, ∀ {S : Finset ℕ} {F : Finset Edge},
      M ≤ S.card → Valid S F → S.card^2 / (S.card.log2 + 1)^4 < F.card →
      ∃ (p : ℕ) (W Z : Finset ℕ), pmin ≤ p ∧ DenseCoreGap S F p W Z := by
  refine ⟨2^(max pmin (2^48)), ?_⟩
  intro S F hm hF he
  have hm0 : 0 < S.card := (Nat.two_pow_pos _).trans_le hm
  have hlog := (Nat.le_log2 hm0.ne').mpr hm
  have hlarge := hlog.trans (Nat.le_succ _)
  obtain ⟨p, W, Z, h⟩ := dense_core_gap_of_log ((le_max_right ..).trans hlarge) hF he
  exact ⟨p, W, Z, ((le_max_left ..).trans hlarge).trans
    ((Nat.le_self_pow (by decide : 8 ≠ 0) _).trans h.p_lower), h⟩

end EG184
