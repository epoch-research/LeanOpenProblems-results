import Submission.Pressure
import Submission.Cost
import Submission.LossScale

/-! Uniform graph pressure at the dyadic scales. -/
namespace E821.Band
open Filter Finset

private lemma press_slots (M : ℕ) : ∀ᶠ l : ℕ in atTop, l+M*l ≤ 2^l := by
  filter_upwards [eventually_ge_atTop (M+1),
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 2 one_lt_two).bound zero_lt_one]
    with l hl h
  have h' : (l:ℝ)^2 ≤ 2^l := by
    simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (l:ℝ)^2),
      Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^l), one_mul] using h
  calc
    _ = (M+1)*l := by rw [add_mul, one_mul, add_comm]
    _ ≤ l^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hl
    _ ≤ _ := by exact_mod_cast h'

/-- Even after amplification the rounding factor costs at most two. -/
private lemma press_round {k : ℕ} (hk : 2 ≤ k) :
    (1+1/(k:ℝ)^50)^(2*k^28*(k+1)) ≤ 2 := by
  have h2 : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hs : (k:ℝ)+1 ≤ 2*k := by linarith
  calc
    _ ≤ Real.exp (1/(k:ℝ)^50) ^ (2*k^28*(k+1)) := by
      apply pow_le_pow_left₀ (by positivity)
      rw [add_comm]; exact Real.add_one_le_exp _
    _ ≤ Real.exp (1/2) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      grow [hs, h2]
    _ ≤ 1/(1-1/2) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ = 2 := by norm_num

private lemma press_move {h Y k : ℕ} (hk : 6 ≤ k) (hY : 1 < Y) (hh : h ≤ Y) :
    (h+1)*(Y+1)^(k+1)+1 ≤ Y^(k^2) := by
  have hy : Y+1 ≤ Y^2 := by
    simpa using Nat.succ_le_of_lt (Nat.pow_lt_pow_right hY (by decide : 1 < 2))
  apply Nat.succ_le_of_lt
  calc
    _ ≤ Y^2 * (Y^2)^(k+1) := Nat.mul_le_mul ((Nat.succ_le_succ hh).trans hy)
      (Nat.pow_le_pow_left hy _)
    _ < _ := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_lt_pow_right hY (by nlinarith)

set_option maxHeartbeats 800000 in
theorem press_scale (A C : ℕ) : ∃ M : ℕ, 1 ≤ M ∧ ∀ᶠ l : ℕ in Filter.atTop,
    let k : ℕ := 2^l
    let B : ℕ := 2^(k^2)
    let P : ℝ := 2^(k^4)
    0 < M*l ∧ l+M*l ≤ k ∧ (2:ℝ)^(M*l) ≤ P ∧
    ∀ (b : Band) (h Z : ℕ), Real.exp (10*b.L) ≤ (k:ℝ)^C → b.L ≤ k →
      (∀ p ∈ b.P, 2^(k^19) ≤ p) → (∀ p ∈ b.P, p < 2^(k^22)) →
      1 ≤ h → h ≤ B → 2^(k^199) ≤ Z →
      b.Pressure (Fin k) l (M*l) B h Z (k^25) (P^4) (1/(k:ℝ)^A) := by
  obtain ⟨M, hM, loss⟩ := loss_scale A C
  refine ⟨M, hM, ?_⟩
  have tend := tendsto_pow_atTop_atTop_of_one_lt (r := (2:ℕ)) one_lt_two
  filter_upwards [loss, tend.eventually (cost_scale A), press_slots M,
    eventually_ge_atTop 1000] with l hloss hcost hlm hl
  intro k B P
  have hk : 1000 ≤ k := hl.trans Nat.lt_two_pow_self.le
  have hk0 : 0 < k := by omega
  have hk1 : 1 < k := by omega
  have hl0 : 0 < l := by omega
  have hm : 0 < M*l := Nat.mul_pos hM hl0
  have hmk : M*l ≤ k := (Nat.le_add_left _ _).trans hlm
  refine ⟨hm, hlm, pow_le_pow_right₀ one_le_two (hmk.trans (Nat.le_pow (by decide))), ?_⟩
  intro b h Z hL hLk hmin hmax hh hhB hZ
  let Y : ℕ := 2^(k^22)
  let D : ℕ := 2^(k^24)
  have dy {i j : ℕ} (hij : i ≤ j) : (2:ℕ)^(k^i) ≤ 2^(k^j) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hk0 hij)
  have absorb {i j n : ℕ} (hij : i < j) (hn : n ≤ k) : k^i*n ≤ k^j := by
    apply le_trans _ (Nat.pow_le_pow_right hk0 hij)
    rw [pow_succ]; exact Nat.mul_le_mul_left _ hn
  have hB : 1000 ≤ B := hk.trans ((Nat.le_pow (by decide)).trans Nat.lt_two_pow_self.le)
  have hBY : B ≤ Y := dy (by decide)
  have hY : 1 < Y := (show 1 < B by omega).trans_le hBY
  have hp : ∀ p ∈ b.P, p ≤ Y := fun p h => (hmax p h).le
  have hDZ : D ≤ Z := (dy (by decide : 24 ≤ 199)).trans hZ
  have hminB : B^201 ≤ 2^(k^19) := by
    dsimp only [B]; rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (absorb (by decide) (by omega))
  have hok : b.RangeOK B (k^22) k := by
    refine ⟨hB, fun p h => hminB.trans (hmin p h), hmax, ?_⟩
    have succ (n : ℕ) : k^n+1 ≤ k^(n+1) := Nat.pow_lt_pow_right hk1 (Nat.lt_succ_self _)
    calc
      _ ≤ k^23 * k^2 := Nat.mul_le_mul (succ 22) (by simpa using succ 1)
      _ = k^25 := (pow_add k 23 2).symm
      _ ≤ (2^k)^25 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ ≤ B := by
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
  -- A single envelope bounds the support, the label count and both weights.
  have hD : D = Y^(k^2) := by
    dsimp only [D, Y]
    rw [← pow_mul (2:ℕ) (k^22), ← pow_add]
  have hmove (s : b.Labels (Fin k)) (T I : Finset (Fin k)) (u : ℕ)
      (hu : u ∈ b.shifts B I s) : b.move h T I s u < D := by
    refine (b.move_bound B h Y hp s T I u hu).trans_le ?_
    rw [Fintype.card_fin, hD]
    exact press_move (by omega) hY (hhB.trans hBY)
  have hprod : Y^(k+1) ≤ D := by
    rw [hD]; exact Nat.pow_le_pow_right (by omega) (by nlinarith only [hk1])
  have hS : Y^k ≤ D := (Nat.pow_le_pow_right (by omega : 0 < Y) (Nat.le_succ k)).trans hprod
  have hA : 2^(M*l) * (B^40+1) ≤ D := by
    calc
      _ ≤ B * B^41 := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (hmk.trans (Nat.le_pow (by decide))))
        (Nat.pow_lt_pow_right (by omega : 1 < B) (by decide : 40 < 41))
      _ = B^42 := (pow_succ' B 41).symm
      _ ≤ B^201 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ D := hminB.trans (dy (by decide))
  have hT : P^4 ≤ (D:ℝ) := by
    dsimp only [P, D]; push_cast; rw [← pow_mul]
    exact pow_le_pow_right₀ one_le_two (absorb (by decide) (by omega))
  have hZlo : 10 ≤ Z := (show 10 ≤ B by omega).trans ((dy (by decide : 2 ≤ 24)).trans hDZ)
  refine ⟨hZlo, by positivity, by positivity, ?_, D, hDZ, hmove, ?_⟩
  · intro s T
    have ht : T.card ≤ k := by simpa using card_le_univ T
    calc
      _ ≤ Y * Y^T.card := Nat.mul_le_mul hY (prod_le_pow_card T (fun i => (s i).val) Y
        fun i _ => hp _ (s i).property)
      _ ≤ Y * Y^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ht)
      _ = Y^(k+1) := (pow_succ' Y k).symm
      _ ≤ _ := hprod.trans (dy (by decide))
  · intro W hW t f g F hF hf hg hbox hsup
    obtain ⟨K, hK, he⟩ := hloss b.L b.mass hL
    have hj : (2:ℕ)^(28*l) = k^28 := by rw [mul_comm, pow_mul]
    have hJ : 1 ≤ (k:ℝ)^50 := one_le_pow₀ (by exact_mod_cast hk1.le)
    refine b.graph_bound l (M*l) B h (k^22) k D (4*W) (28*l) (k^80) Y t ((k:ℝ)^50) K
      hmove hJ hK hl0 hm (by simpa using hlm) hlm hh hhB hok hY.le hp
      D D D (1/(k:ℝ)^(A+2)) F (1/(k:ℝ)^A) (by positivity) (by exact_mod_cast hA)
      ?_ (by positivity) ?_ ?_ f g hf hg hbox (fun s u => (hsup s u).trans hT) ?_
    · rw [Fintype.card_fin]; exact_mod_cast hS
    · rw [Fintype.card_fin]; exact he
    · rw [Fintype.card_fin, hj]; exact press_round hk1
    · rw [hj]
      exact (hcost b.L W b.mass hLk (hZ.trans hW)).trans
        (mul_le_mul_of_nonneg_left hF (sq_nonneg _))

end E821.Band
