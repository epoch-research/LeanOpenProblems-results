import Submission.FrameWindowPhysicalRow
import Submission.MiddleF118773

/-! # First moment of the primitive flat counts on the original law

For a good short subprobability on ordered pairs, `hcount` goes directly from
a four-word test in the original boxes to the `flatCount` premise of
`MiddleInput.bounded_original_f118`. The latter's minor-scale and squared-tail
hypotheses are separate. No atom is conditioned on passing either test.
-/

noncomputable section
namespace Erdos773.FrameWindowPhysical
open Finset FrameWindow MiddleInput TriCRT

abbrev label (b : Short) (z : ℤ) : Triple := natLabel (b.1,b.2,z)

/-- Definitionally `MiddleInput.ofPairs U (fun _ ↦ (lags H).erase 0)`;
no fiber-counting or inverse-theorem imports are required to form this set. -/
abbrev rows (U : Finset Short) (H : ℕ) : Finset Triple :=
  (U.sigma fun _ ↦ (lags H).erase 0).map (((Equiv.sigmaEquivProd Short ℤ).trans
    (Equiv.prodAssoc ℕ ℕ ℤ)).toEmbedding.trans natLabel)

/-- The original joint weight, not the conditional law on the nonzero lags. -/
def joint (p : Short → ℝ) (H : ℕ) (x : Triple) : ℝ :=
  p ((m x).toNat,(n x).toNat) * lagWeight H (a x)

@[simp] theorem joint_label (p : Short → ℝ) (H : ℕ) (b : Short) (z : ℤ) :
    joint p H (label b z) = p b * lagWeight H z := rfl

theorem sum_rows (U : Finset Short) (H : ℕ) (T : Triple → ℝ) :
    ∑ x ∈ rows U H, T x = ∑ b ∈ U, ∑ z ∈ (lags H).erase 0, T (label b z) := by
  rw [rows, sum_map, sum_sigma]; rfl

theorem good_label {b : Short} (hb : Good (label b 0)) (z : ℤ) : Good (label b z) :=
  ⟨hb.mpos,hb.npos,hb.mOdd,hb.nOdd,hb.cop,hb.offDiag⟩

theorem rows_spec {U : Finset Short} {H : ℕ} (hgood : ∀ b ∈ U, Good (label b 0))
    {x : Triple} (hx : x ∈ rows U H) : Good x ∧ a x ≠ 0 := by
  obtain ⟨⟨b,z⟩,hb,rfl⟩ := mem_map.mp hx
  obtain ⟨hb,hz⟩ := mem_sigma.mp hb
  exact ⟨good_label (hgood b hb) z,(mem_erase.mp hz).1⟩

theorem joint_subprob {U : Finset Short} {H : ℕ} (hH : 0<H) {p : Short → ℝ}
    (hp : ∀ b ∈ U, 0 ≤ p b) (hsub : ∑ b ∈ U, p b ≤ 1) :
    (∀ x ∈ rows U H, 0 ≤ joint p H x) ∧ (∑ x ∈ rows U H, joint p H x) ≤ 1 := by
  constructor
  · intro x hx; obtain ⟨⟨b,z⟩,hb,rfl⟩ := mem_map.mp hx
    exact mul_nonneg (hp b (mem_sigma.mp hb).1) (lagWeight_nonneg H z)
  · rw [sum_rows]; simp_rw [joint_label, ← mul_sum]
    exact (sum_le_sum fun b hb ↦ mul_le_of_le_one_right (hp b hb) (lagWeight_nonzero_total hH)).trans hsub

/-- Same signed determinants, lattice, conjugation order, and physical prefactor. -/
theorem flatCount_eq {M N L W : ℕ} (hM : 0<M) (hN : N=M*L) (F : PrimitiveFrame) (z : ℤ)
    (f g h : BoundedWord W) :
    F.flatCount N ((M:ℝ)^2) z f g h = count (1/(L:ℝ)^2) F.m F.n z f.val g.val h.val := by
  subst N
  rw [← physical_scale hM.ne' (L := L)]
  unfold PrimitiveFrame.flatCount count; push_cast; rfl

/-- This estimate already holds for the outer mean of the absolute *conditional
box means*. In particular it needs no common Fourier mode or assumed first
moment of any derivative. The killed partner `e b` may even depend on the row. -/
theorem hcount_of_row_norms {M N L H : ℕ} (hM : 0<M) (hL : 0<L) (hH : 0<H) (hN : N=M*L)
    (hHM : H*M≤L) (U : Finset Short) (hU : U ⊆ Icc M (2*M) ×ˢ Icc M (2*M))
    (hgood : ∀ b ∈ U, Good (label b 0)) (p : Short → ℝ) (hp : ∀ b ∈ U, 0≤p b)
    (hsub : ∑ b ∈ U, p b ≤ 1) (f g h : BoundedWord N) (e : Short → ℤ → ℂ)
    (he : ∀ b ∈ U, ∀ y, ‖e b y‖≤1) {δ : ℝ} (hδ : 0≤δ)
    (hit : δ ≤ ∑ b ∈ U, p b * ‖rowMean M N b f.val g.val h.val (e b)‖) :
    δ^2/(810000*(Real.log (10*(N:ℝ)))^4) - 25/H ≤ ∑ x ∈ rows U H,
      joint p H x * ‖(originalFrame x).flatCount N ((M:ℝ)^2) (a x) g f h‖ := by
  let flat (b : Short) (z : ℤ) := count (1/(L:ℝ)^2) (halfM b) (halfN b) z g.val f.val h.val
  have eqn (b) (hb : b ∈ U) (z : ℤ) :
      (originalFrame (label b z)).flatCount N ((M:ℝ)^2) z g f h = flat b z := by
    obtain ⟨hm,hn⟩ := originalFrame_coords (good_label (hgood b hb) z)
    rw [flatCount_eq hM hN,hm,hn]; rfl
  have hpos : 0 < Real.log (10*(N:ℝ)) := by
    apply Real.log_pos
    have h1 : (1:ℝ) ≤ N := by exact_mod_cast (hN ▸ Nat.mul_pos hM hL : 0<N)
    linarith
  have hbound := lower_nonzero U p _ flat hH (B := 810000*(Real.log (10*(N:ℝ)))^4)
    (by positivity) (Z := 25) (by norm_num) hδ hp hsub hit
    (fun b hb ↦ physical_row hM hL hH hN hHM (hU hb) (hgood b hb).parity
      f.val g.val h.val (e b) f.off g.off (he b hb))
    (fun b hb ↦ (zero_count_le (by positivity) hM hN.le (short_sizes (hU hb)).1 g.val f.val h.val
      g.off f.off g.bound f.bound h.bound).trans (square_mass hL).2)
  apply hbound.trans_eq; rw [sum_rows]; refine sum_congr rfl fun b hb ↦ ?_
  rw [mul_sum]; refine sum_congr rfl fun z _ ↦ ?_
  change _ = (p b * lagWeight H z) * ‖(originalFrame (label b z)).flatCount N ((M:ℝ)^2) z g f h‖
  rw [eqn b hb, mul_assoc]

/-- Literal fourfold test, with arbitrary complex short weights dominated by a
subprobability envelope. The three f118 words are `(g,f,h)`, in THAT order. -/
theorem hcount {M N L H : ℕ} (hM : 0<M) (hL : 0<L) (hH : 0<H) (hN : N=M*L) (hHM : H*M≤L)
    (U : Finset Short) (hU : U ⊆ Icc M (2*M) ×ˢ Icc M (2*M)) (hgood : ∀ b ∈ U, Good (label b 0))
    (p : Short → ℝ) (w : Short → ℂ) (hw : ∀ b ∈ U, ‖w b‖ ≤ p b) (hsub : ∑ b ∈ U, p b ≤ 1)
    (f g h e : BoundedWord N) {δ : ℝ} (hδ : 0 ≤ δ)
    (hit : δ ≤ ‖∑ b ∈ U, w b * rowMean M N b f.val g.val h.val e.val‖) :
    δ^2/(810000*(Real.log (10*(N:ℝ)))^4) - 25/H ≤ ∑ x ∈ rows U H,
      joint p H x * ‖(originalFrame x).flatCount N ((M:ℝ)^2) (a x) g f h‖ := by
  apply hcount_of_row_norms hM hL hH hN hHM U hU hgood p (fun b hb ↦ (norm_nonneg _).trans (hw b hb))
    hsub f g h (fun _ ↦ e.val) (fun _ _ ↦ e.bound) hδ
  exact hit.trans ((norm_sum_le ..).trans (sum_le_sum fun b hb ↦ by rw [norm_mul]; gcongr; exact hw b hb))

set_option exponentiation.threshold 1024 in
/-- Canonical integer scales: `N=M^1000`, `L=M^999`, consecutive kernel length `H=M^998`. -/
theorem hcount_pow {M : ℕ} (hM : 0<M) (U : Finset Short) (hU : U ⊆ Icc M (2*M) ×ˢ Icc M (2*M))
    (hgood : ∀ b ∈ U, Good (label b 0)) (p : Short → ℝ) (w : Short → ℂ)
    (hw : ∀ b ∈ U, ‖w b‖ ≤ p b) (hsub : ∑ b ∈ U, p b ≤ 1) (f g h e : BoundedWord (M^1000))
    {δ : ℝ} (hδ : 0 ≤ δ) (hit : δ ≤ ‖∑ b ∈ U, w b * rowMean M (M^1000) b f.val g.val h.val e.val‖) :
    δ^2/(810000*(Real.log (10*((M^1000:ℕ):ℝ)))^4) - 25/((M^998:ℕ):ℝ) ≤ ∑ x ∈ rows U (M^998),
      joint p (M^998) x * ‖(originalFrame x).flatCount (M^1000) ((M:ℝ)^2) (a x) g f h‖ :=
  hcount hM (pow_pos hM 999) (pow_pos hM 998) (pow_succ' M 999) (pow_succ M 998).ge
    U hU hgood p w hw hsub f g h e hδ hit

end Erdos773.FrameWindowPhysical
