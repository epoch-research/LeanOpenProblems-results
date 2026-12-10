import Submission.RichSmall
import Submission.Thin
import Submission.RouteLift
namespace Apex571
open Finset SimpleGraph
open scoped Classical

/-- Choose the short-segment tests simultaneously. At degree `d ≥ 2k`, the total
path count costs a factor `2^k`, and the discard budget is one quarter of that
lower bound. Here `k = m+3` is the length including both apex edges. -/
private theorem many_good_paths {V E : Type} [Fintype V] [Fintype E] (B : Bi V E)
    (m K : ℕ) (hK : 1 ≤ K) : ∃ (L : ℕ → ℕ) (D₀ : ℕ),
    ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (c : W → Bool), Proper G c →
    ∀ d : ℕ, D₀ ≤ d → 2*(m+3) ≤ d → (∀ v, d ≤ deg G v ∧ deg G v ≤ K*d) →
    ¬Nonempty (Lift B m G) →
    Fintype.card W * d^(m+3) ≤ (2 * 2^(m+3)) * (goodPaths G (m+3) (m+1) L).card := by
  classical
  let k := m+3
  let b := (k+1)^2 * K^k
  let A := b * (4 * 2^k)
  choose! L cut hcut using fun (j : ℕ) (hj : 2 ≤ j) (hm : j ≤ m+1) =>
    rich_small B m j A hj hm
  let D₀ := (range (m+2)).sup cut
  refine ⟨L, D₀, ?_⟩
  intro W _ G c hc d hcutoff hd hdeg hfree
  let n := Fintype.card W
  let P := paths G k
  let Q := goodPaths G k (m+1) L
  have hmax (v : W) : deg G v ≤ K*d := (hdeg v).2
  have hshort (j : ℕ) (hj : 2 ≤ j) (hm : j ≤ m+1) :
      A * (richPaths G j (L j)).card ≤ n * (K*d)^j := by
    have hjcut : cut j ≤ D₀ := le_sup (f := cut) (mem_range.mpr (by omega))
    exact hcut j hj hm W G c hc (K*d)
      (hjcut.trans (hcutoff.trans (Nat.le_mul_of_pos_left d hK))) hmax hfree
  have hbad : (4 * 2^k) * (P \ Q).card ≤ n * d^k := by
    apply Nat.le_of_mul_le_mul_left (c := b) ?_ (by dsimp [b]; positivity)
    calc
      b * ((4 * 2^k) * (P \ Q).card) = A * (P \ Q).card := (Nat.mul_assoc ..).symm
      _ ≤ (k+1)^2 * n * (K*d)^k := nbad_bound G k (m+1) (K*d) A L hmax hshort
      _ = b * (n * d^k) := by rw [mul_pow]; unfold b; ring
  have hdk : d ≤ 2*(d-k) := by change 2*k ≤ d at hd; omega
  have hall : n * d^k ≤ 2^k * P.card := calc
    n * d^k ≤ n * (2*(d-k))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdk k)
    _ = 2^k * (n * (d-k)^k) := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (paths_ge G k d (fun v => (hdeg v).1))
  have hsplit : (P \ Q).card + Q.card = P.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [← hsplit, Nat.mul_add] at hall
  rw [Nat.mul_assoc] at hbad
  change n * d^k ≤ (2 * 2^k) * Q.card
  rw [Nat.mul_assoc]
  omega

/-- A largest ordered endpoint fiber costs at most the square of the order. -/
private theorem many_at_pair {W : Type} [Fintype W] {k : ℕ} (P : Finset (Chain W k))
    (hn : 0 < Fintype.card W) : ∃ s t : W, P.card ≤ (Fintype.card W)^2 *
      (P.filter (fun p => p 0 = s ∧ p (Fin.last k) = t)).card := by
  classical
  have : Nonempty W := Fintype.card_pos_iff.mp hn
  let ends (p : Chain W k) := (p 0, p (Fin.last k))
  let size (e : W × W) := (P.filter (fun p => ends p = e)).card
  obtain ⟨⟨s,t⟩, _, hmax⟩ := (univ : Finset (W × W)).exists_max_image size univ_nonempty
  refine ⟨s, t, ?_⟩
  calc
    P.card ≤ size (s,t) * (univ : Finset (W × W)).card :=
      card_le_mul_card_image_of_maps_to (f := ends) (fun _ _ => mem_univ _) _ hmax
    _ = _ := by simp [size, ends, pow_two, Nat.mul_comm]

/-- After thinning, `d^(m+3) ≤ H*n*r`. The exponent left over after paying for
`d^(1+η)` is exactly the reciprocal of the exponent in the density hypothesis. -/
private theorem thick_of_dense {m K H n d M r : ℕ} {η C : ℝ}
    (hη : η < 1) (hn : 0 < n) (hd : 0 < d) (hM : 1 ≤ M)
    (hconst : (H : ℝ) * C * (2 * (K : ℝ))^(1+η) < M)
    (hdense : (M : ℝ) * (n : ℝ)^(1 / ((m : ℝ)+2-η)) ≤ d)
    (hcount : d^(m+3) ≤ H * n * r) : C * (2 * ((K*d : ℕ) : ℝ))^(1+η) < r := by
  let a : ℝ := (m : ℝ)+2-η
  have ha : 1 ≤ a := by dsimp [a]; have := Nat.cast_nonneg (α := ℝ) m; linarith
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hraised : (M : ℝ)^a * (n : ℝ) ≤ (d : ℝ)^a := calc
    _ = ((M : ℝ) * (n : ℝ)^(1/a))^a := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le _), one_div,
        Real.rpow_inv_rpow hn0.le ha0.ne']
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hdense ha0.le
  have hbudget : ((H : ℝ) * C * (2 * (K : ℝ))^(1+η)) * n < (d : ℝ)^a :=
    (mul_lt_mul_of_pos_right (hconst.trans_le
      (Real.self_le_rpow_of_one_le (by exact_mod_cast hM) ha)) hn0).trans_le hraised
  have he : a + (1+η) = ((m+3 : ℕ) : ℝ) := by dsimp [a]; push_cast; ring
  refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℝ) ≤ (H : ℝ) * n)
  calc
    (H : ℝ) * n * (C * (2 * ((K*d : ℕ) : ℝ))^(1+η)) =
        (((H : ℝ) * C * (2 * (K : ℝ))^(1+η)) * n) * (d : ℝ)^(1+η) := by
      rw [Nat.cast_mul, ← mul_assoc (2 : ℝ), Real.mul_rpow (by positivity) hd0.le]
      ring
    _ < (d : ℝ)^a * (d : ℝ)^(1+η) :=
      mul_lt_mul_of_pos_right hbudget (Real.rpow_pos_of_pos hd0 _)
    _ = (d : ℝ)^(m+3) := by rw [← Real.rpow_add hd0, he, Real.rpow_natCast]
    _ ≤ _ := by exact_mod_cast hcount

theorem light_lift {V E : Type} [Fintype V] [Fintype E] (B : Bi V E) (η : ℝ)
    (h0 : 0 ≤ η) (h1 : η < 1) (hB : Upper B η) (m K : ℕ) (hK : 1 ≤ K) :
    ∃ M : ℕ, ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (c : W → Bool), Proper G c →
    ∀ d : ℕ, 0 < Fintype.card W → M ≤ d →
    (M : ℝ) * (Fintype.card W : ℝ) ^ (1 / ((m : ℝ)+2-η)) ≤ d →
    (∀ v, d ≤ deg G v ∧ deg G v ≤ K*d) → Nonempty (Lift B m G) := by
  classical
  obtain ⟨C, hC, upper⟩ := hB
  obtain ⟨L, D₀, lower⟩ := many_good_paths B m K hK
  obtain ⟨F, hF, fibers⟩ := goodFiber_bound (m+1) L
  obtain ⟨T, _, pack⟩ := thin m F hF
  let H := (2 * 2^(m+3)) * T
  -- All counting constants are now fixed independently of the host.
  obtain ⟨N, hN⟩ := exists_nat_gt ((H : ℝ) * C * (2 * (K : ℝ))^(1+η))
  let M := N + D₀ + 2*(m+3) + 1
  have hNM : N ≤ M := by dsimp [M]; omega
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hconst : (H : ℝ) * C * (2 * (K : ℝ))^(1+η) < M :=
    hN.trans_le (by exact_mod_cast hNM)
  refine ⟨M, ?_⟩
  intro W _ G c hc d hn hMd hdense hdeg
  by_contra hfree
  let n := Fintype.card W
  have hcutoff : D₀ ≤ d := by dsimp [M] at hMd; omega
  have hlength : 2*(m+3) ≤ d := by dsimp [M] at hMd; omega
  have hP := lower W G c hc d hcutoff hlength hdeg hfree
  obtain ⟨s, t, hst⟩ := many_at_pair (goodPaths G (m+3) (m+1) L) hn
  obtain ⟨R, hR⟩ := pack W G L s t (fibers W G)
  have hcount : d^(m+3) ≤ H * n * R.P.card := by
    apply Nat.le_of_mul_le_mul_left (c := n) ?_ hn
    calc
      n * d^(m+3) ≤ (2 * 2^(m+3)) * (n^2 * (T * R.P.card)) :=
        hP.trans (Nat.mul_le_mul_left _ (hst.trans (Nat.mul_le_mul_left _ hR)))
      _ = n * (H * n * R.P.card) := by simp only [H, pow_two]; ac_rfl
  have hr := thick_of_dense h1 hn (hM.trans hMd) hM hconst hdense hcount
  exact hfree (routes_lift B η C h0 hC upper R (fun v => (hdeg v).2) hr)
end Apex571
