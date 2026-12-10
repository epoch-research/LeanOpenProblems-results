import Submission.HeavyInterface
import Submission.ExtractRecords
import Submission.LinkGraph
import Submission.Regularize

/-! # The two-apex upper bound from clean path families -/

namespace Erdos571.Routing

open SimpleGraph Filter Asymptotics

/-- The loss in extracting records is a constant times `n²`; each surviving
record contributes an edge of a link of order at most twice the degree bound. -/
private theorem clean_link_count {V E : Type*} (L : Apex.Pattern V E) (k : ℕ)
    (hconn : L.graph.Connected) (hc : CleanData L k) (K : ℕ) (hK : 0 < K) :
    ∃ B d₀ : ℕ, ∀ (n : ℕ) [Nonempty (Fin n)]
      (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d →
      (L.subGraph k).Free G → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K * d) →
      ∃ h : ℕ, h ≤ 2 * (K * d) ∧ n * d ^ (k + 3) ≤ B * n ^ 2 * extremalNumber h L.graph := by
  classical
  obtain ⟨C, F, d₀, hclean⟩ := hc K hK
  refine ⟨C * extractConst k F, d₀, ?_⟩
  intro n _ G _ d h₀ hfree hdeg
  obtain ⟨S, T, hS, hvalid, hseg, hlight⟩ := hclean n G d h₀ hfree hdeg
  obtain ⟨A, u, v, χ, hA, hends, hχ, hpair, hmid, hsize⟩ :=
    exists_record_family (F := F) S T hvalid hseg (fun j hj hj' e ↦ by
      convert! hlight j hj hj' e using 1; congr!)
  obtain ⟨h, hh, he⟩ := bound_records_by_extremal L hconn hfree (fun w ↦ (hdeg w).2)
    A u v χ (fun p hp ↦ hvalid p (hA hp)) hends hχ hpair hmid
  refine ⟨h, hh, hS.trans ?_⟩
  rw [Fintype.card_fin] at hsize
  calc
    C * S.card ≤ C * (extractConst k F * n ^ 2 * A.card) := Nat.mul_le_mul_left C hsize
    _ = (C * extractConst k F) * n ^ 2 * A.card := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ he

/-- Enlarging the base to `max 1 n` does not affect the asymptotic estimate,
but makes the comparison function positive even at order zero. -/
private theorem global_rpow_bound (f : ℕ → ℕ) (p : ℝ)
    (hO : (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ p)) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, (f n : ℝ) ≤ A * ((max 1 n : ℕ) : ℝ) ^ p := by
  have hO' : (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] (fun n : ℕ ↦ ((max 1 n : ℕ) : ℝ) ^ p) := by
    apply hO.trans_eventuallyEq
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [max_eq_right hn]
  obtain ⟨A, hA, h⟩ := bound_of_isBigO_nat_atTop hO'
  refine ⟨A, hA, fun n ↦ ?_⟩
  have hn : 0 < ((max 1 n : ℕ) : ℝ) := by exact_mod_cast Nat.zero_lt_one.trans_le (le_max_left 1 n)
  have hp := Real.rpow_pos_of_pos hn p
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg (f n)), Real.norm_of_nonneg hp.le] using
    h (x := n) hp.ne'

/-- Cancel the positive `n` and `d^p` before taking the `1/t` power. -/
private theorem degree_of_rpow_count {n d B t p : ℝ} (hn : 0 < n) (hd : 0 < d) (hB : 0 ≤ B)
    (ht : 0 < t) (hcount : n * d ^ (t + p) ≤ B * n ^ 2 * d ^ p) :
    d ≤ B ^ (1 / t) * n ^ (1 / t) := by
  rw [← Real.mul_rpow hB hn.le, one_div, Real.le_rpow_inv_iff_of_pos hd.le (mul_nonneg hB hn.le) ht]
  apply (mul_le_mul_iff_right₀ hn).mp
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hd p)).mp
  calc
    n * d ^ t * d ^ p = n * d ^ (t + p) := by rw [Real.rpow_add hd, mul_assoc]
    _ ≤ B * n ^ 2 * d ^ p := hcount
    _ = n * (B * n) * d ^ p := by ring

/-- A connected pattern with clean path data inherits the two-apex exponent.
Here `k` counts middle vertices, so a full record has `k + 3` edges. -/
theorem two_apex_upper_of_clean {V E : Type*} (L : Apex.Pattern V E) (k : ℕ) (x : ℝ)
    (hconn : L.graph.Connected) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hBigO : (fun n : ℕ ↦ (extremalNumber n L.graph : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + x))) (hc : CleanData L k) :
    (fun n : ℕ ↦ (extremalNumber n (L.subGraph k) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + (1 / ((k : ℝ) + 2 - x)))) := by
  let t : ℝ := (k : ℝ) + 2 - x
  have ht : 1 < t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht₀ : 0 < t := zero_lt_one.trans ht
  obtain ⟨A, hA, hglobal⟩ := global_rpow_bound (fun h ↦ extremalNumber h L.graph) (1 + x) hBigO
  apply Regularize.extremalNumber_isBigO_of_almostRegular_pos (L.subGraph k)
    (one_div_pos.mpr ht₀) ((div_lt_one ht₀).2 ht)
  intro K hK
  obtain ⟨B, d₀, hB⟩ := clean_link_count L k hconn hc K hK
  let C : ℝ := (B : ℝ) * A * (2 * (K : ℝ)) ^ (1 + x)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C ^ (1 / t), d₀, ?_⟩
  intro n G _ d hn hd h₀ hfree hdeg
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨h, hh, hcount⟩ := hB n G d h₀ hfree hdeg
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hmax : max 1 h ≤ 2 * (K * d) := max_le (show 0 < 2 * (K * d) by positivity) hh
  have hm : ((max 1 h : ℕ) : ℝ) ≤ (2 * (K : ℝ)) * d := by
    exact_mod_cast hmax.trans_eq (Nat.mul_assoc 2 K d).symm
  have he : (extremalNumber h L.graph : ℝ) ≤ A * ((2 * (K : ℝ)) ^ (1 + x) * (d : ℝ) ^ (1 + x)) :=
    calc
      _ ≤ A * ((max 1 h : ℕ) : ℝ) ^ (1 + x) := hglobal h
      _ ≤ A * ((2 * (K : ℝ)) * d) ^ (1 + x) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hm (by linarith)) hA.le
      _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ 2 * (K : ℝ)) hd'.le]
  apply degree_of_rpow_count (p := 1 + x) hn' hd' hC ht₀
  calc
    (n : ℝ) * (d : ℝ) ^ (t + (1 + x)) = (n : ℝ) * (d : ℝ) ^ (k + 3) := by
      rw [show t + (1 + x) = ((k + 3 : ℕ) : ℝ) by dsimp [t]; push_cast; ring, Real.rpow_natCast]
    _ ≤ (B : ℝ) * (n : ℝ) ^ 2 * (extremalNumber h L.graph : ℝ) := by exact_mod_cast hcount
    _ ≤ (B : ℝ) * (n : ℝ) ^ 2 * (A * ((2 * (K : ℝ)) ^ (1 + x) * (d : ℝ) ^ (1 + x))) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = C * (n : ℝ) ^ 2 * (d : ℝ) ^ (1 + x) := by dsimp only [C]; ring

end Erdos571.Routing
