import Submission.VdcDiff
import Submission.VdcFirst

/-! The higher derivative test by induction. At each step the new amplitude for a
shift `h` is `L*h/X`. Use shifts spaced far enough apart that even the smallest
shift has sufficiently large amplitude. -/

noncomputable section
namespace E773.Vdc
open Finset
open scoped ComplexConjugate

private lemma spacing_core {X Y L P U : ℝ} {M : ℕ}
    (hP : 1 ≤ P) (hU : 0 < U) (hM : 2*M*P^2 ≤ U)
    (hX : U ≤ X) (hY : U ≤ Y) (hL : U ≤ L) (hLX : U*L ≤ Y*X) :
    ∃ S : ℕ, 0 < S ∧ (M : ℝ)*S ≤ X ∧ ∀ h : ℕ, S ≤ h → h ≤ M*S →
      P ≤ L*(h/X) ∧ P*(L*(h/X)) ≤ Y := by
  have p : 0 < P := by linarith
  have l := hU.trans_le hL
  have x := hU.trans_le hX
  let S := ⌈P*X/L⌉₊
  have hs : (S : ℝ) ≤ P*X/L+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hm : 2*M*P ≤ U := by
    refine le_trans ?_ hM
    gcongr
    exact le_self_pow₀ hP (by decide)
  have hm' : 2*(M : ℝ) ≤ U := (le_mul_of_one_le_right (by positivity) hP).trans hm
  refine ⟨S, Nat.ceil_pos.mpr (by positivity), ?_, ?_⟩
  · calc
      _ ≤ (M : ℝ)*(P*X/L+1) := by gcongr
      _ ≤ X := by
        have hh : 2*M*(P*X/L) ≤ X := by
          rw [← mul_div_assoc, div_le_iff₀ l]
          calc
            _ = X*(2*M*P) := by ring
            _ ≤ _ := by gcongr; exact hm.trans hL
        linarith only [hh, hm'.trans hX]
  intro h hlo hup
  have ha : P*X/L ≤ h := (Nat.le_ceil _).trans (by exact_mod_cast hlo)
  have hb : (h : ℝ) ≤ (M : ℝ)*(P*X/L+1) := by
    exact (show (h : ℝ) ≤ (M : ℝ)*S by exact_mod_cast hup).trans (by gcongr)
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ x, mul_comm L]
    exact (div_le_iff₀ l).mp ha
  · have hh : 2*P*M*L/X ≤ Y := by
      rw [div_le_iff₀ x]
      calc
        _ = 2*M*P*L := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hm l.le).trans hLX
    calc
      _ ≤ P*(L*((M*(P*X/L+1))/X)) := by gcongr
      _ = (M:ℝ)*P^2 + (2*P*M*L/X)/2 := by field_simp
      _ ≤ Y := by linarith only [hh, hM.trans hY]

private lemma spacing (k d : ℕ) {X B L : ℝ} (hB : 10 ≤ B)
    (hX : B^(8*d+6) ≤ X) (hL : B^(8*d+6) ≤ L) (hLX : B^(8*d+6)*L ≤ X^(k+2)) :
    ∃ M S : ℕ, B^4 ≤ M ∧ 0 < S ∧ (M : ℝ)*S ≤ X ∧
      ∀ h : ℕ, S ≤ h → h ≤ M*S →
        (B^4)^d ≤ L*(h/X) ∧ (B^4)^d * (L*(h/X)) ≤ X^(k+1) := by
  have b : 1 ≤ B := by linarith
  have b0 : 0 < B := by linarith
  have x : 1 ≤ X := (one_le_pow₀ b).trans hX
  have hY : B^(8*d+6) ≤ X^(k+1) := hX.trans (le_self_pow₀ x (by omega))
  let M := ⌈B^4⌉₊
  have hm : 2*M*((B^4)^d)^2 ≤ B^(8*d+6) := by
    have h1 : (M : ℝ) ≤ B^4+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 1 ≤ B^4 := one_le_pow₀ b
    have h3 : 4 ≤ B^2 := by nlinarith
    calc
      _ ≤ (B^2*B^4)*((B^4)^d)^2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ B^4)]
      _ = _ := by
        rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add, show 2+4+4*(d*2) = 8*d+6 by omega]
  rw [pow_succ] at hLX
  obtain ⟨S, hs, hs', hc⟩ := spacing_core (one_le_pow₀ (one_le_pow₀ b)) (by positivity)
    hm hX hY hL hLX
  exact ⟨M, S, Nat.le_ceil _, hs, hs', hc⟩

/-- Forward difference (with sign chosen for the correlation). -/
def diff (F : ℕ → ℝ → ℝ) (t : ℝ) : ℕ → ℝ → ℝ := fun i y => F i y - F i (y+t)

lemma Ders.diff {F : ℕ → ℝ → ℝ} (hF : Ders F) (t : ℝ) : Ders (diff F t) :=
  fun i x => (hF i x).sub ((hF i (x+t)).comp_add_const x t)

lemma Band.shift {F : ℕ → ℝ → ℝ} {N h k : ℕ} {x X B L : ℝ}
    (hf : Band F (k+1) x X N B L) (hF : Ders F) (hh : h ≤ N) (hX : 0 < X)
    (hB : 1 ≤ B) (hL : 0 ≤ L) :
    Band (diff F (h/X)) k x X (N-h) (B^4) (L*(h/X)) := by
  intro y hy
  have hy' : y ≤ y + h/X := le_add_of_nonneg_right (by positivity)
  have hi : Set.Icc y (y + h/X) ⊆ Set.Icc x (x + N/X) := by
    apply Set.Icc_subset_Icc hy.1
    calc
      _ ≤ x + ((N-h:ℕ):ℝ)/X + h/X := add_le_add_left hy.2 _
      _ = _ := by rw [Nat.cast_sub hh]; ring
  have hmv (i : ℕ) : ∃ z ∈ Set.Icc x (x+N/X),
      |diff F (h/X) i y| = |F (i+1) z| * (h/X) := by
    obtain ⟨z, hz, he⟩ := hF.mv i hy'
    refine ⟨z, hi hz, ?_⟩
    dsimp [diff]
    rw [abs_sub_comm, he, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ h/X)]
  obtain ⟨z, hz, he⟩ := hmv k
  obtain ⟨w, hw, he'⟩ := hmv (k+1)
  rw [he, he']
  have hB' : B*L ≤ B^4*L := by
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hB (by decide)) hL
  rw [← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (hf z hz).1 (by positivity),
    mul_le_mul_of_nonneg_right ((hf z hz).2.1.trans hB') (by positivity),
    mul_le_mul_of_nonneg_right ((hf w hw).2.2.trans hB') (by positivity)⟩

/-- `Test k d` is the `k`-th derivative criterion with a loss exponent `d`.
No explicit value of the loss exponent is needed. -/
def Test (k d : ℕ) : Prop :=
  ∀ {B X L x : ℝ} {N : ℕ}, 10 ≤ B → B^d ≤ X → (N : ℝ) ≤ 5*X →
    B^d ≤ L → B^d * L ≤ X^k → ∀ {F : ℕ → ℝ → ℝ}, Ders F → Band F k x X N B L →
    ‖∑ n ∈ range N, E (F 0 (x + n/X))‖ ≤ X/B

private lemma Test.succ {k d : ℕ} (ih : Test (k+1) d) : Test (k+2) (8*d+6) := by
  intro B X L x N hB hX hN hL hLX F hF hf
  have b : 1 ≤ B := by linarith
  have b0 : 0 < B := by linarith
  have l : 0 < L := lt_of_lt_of_le (by positivity) hL
  have xx : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hb' : 10 ≤ B^4 := hB.trans (le_self_pow₀ b (by decide))
  have hx' : (B^4)^d ≤ X := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ b (by omega : 4*d ≤ 8*d+6)).trans hX
  obtain ⟨M, S, hm, _, hs, hc⟩ := spacing k d hB hX hL hLX
  refine differencing xx hB hN hm hs _ (fun n => norm_E _) ?_
  intro h h1 h2
  by_cases hh : h ≤ N
  · obtain ⟨hl, hl'⟩ := hc h h1 h2
    have hn : ((N-h:ℕ):ℝ) ≤ 5*X := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hN
    refine le_trans (le_of_eq ?_) (ih hb' hx' hn hl hl' (hF.diff _) (hf.shift hF hh xx b l.le))
    congr 1
    apply sum_congr rfl
    intro n _
    dsimp [diff]
    rw [E_sub, Nat.cast_add, add_div, add_assoc]
  · rw [Nat.sub_eq_zero_of_le (by omega : N ≤ h), range_zero, sum_empty, norm_zero]
    positivity

/-- **Higher derivative test.** The amplitude can range from a large power of
`B` to `X^k` divided by a large power of `B`. -/
theorem exists_test (k : ℕ) (hk : 0 < k) : ∃ d : ℕ, Test k d := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero =>
      refine ⟨6, ?_⟩
      intro B X L x N hB hX hN hL hLX F hF hf
      rw [pow_one] at hLX
      exact first hB (lt_of_lt_of_le (by positivity) hX) hN hL hLX hF hf
    | succ k ih =>
      obtain ⟨d, hd⟩ := ih (Nat.succ_pos _)
      exact ⟨_, hd.succ⟩

end E773.Vdc
