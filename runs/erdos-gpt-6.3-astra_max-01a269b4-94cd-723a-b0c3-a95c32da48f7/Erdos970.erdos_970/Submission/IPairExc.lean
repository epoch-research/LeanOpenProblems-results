import Submission.IPairScale
import Submission.Col

/-!
# Transferring the exceptions to a short interval

For `d = r*s`, factor the column by `d` and then enlarge the new interval
slightly. Its integral length `len x d` is independent of the residue `a`.
The loss in the exceptional threshold from this rounding is absorbed by
choosing the parameter `a₀` of compression at least `1000*A`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Loc.PairAux
open Real Finset Zip

def len (x : ℝ) (d : ℕ) : ℕ := ⌊x/d⌋₊ + 2

private lemma len_lower (x : ℝ) (d : ℕ) : x/d + 1 ≤ (len x d : ℝ) := by
  rw [len, Nat.cast_add, Nat.cast_ofNat]
  linarith only [Nat.lt_floor_add_one (x/d)]

private lemma len_upper {x : ℝ} (hx : 0 ≤ x) (d : ℕ) : (len x d : ℝ) ≤ x/d + 2 := by
  rw [len, Nat.cast_add, Nat.cast_ofNat]
  exact add_le_add_left (Nat.floor_le (by positivity)) _

/-- Factoring off `d` changes `x/d` by less than one, since the chosen
representative `rem a d` is strictly greater than `-d`. -/
private lemma col_len (x : ℝ) (a : ℤ) {d p : ℕ} (hd : 0 < d)
    (hr : ∀ q ∈ Nat.primesBelow p, ¬ q ∣ d) :
    col x a (d*p) p ≤ col (len x d) (shift a d) p p := by
  rw [col_factor x a d p p hd hr]
  apply col_mono
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hrem : -(d:ℝ) < rem a d := by exact_mod_cast neg_lt_rem a d hd
  have h := (lt_div_iff₀ hd').mpr (show -1 * (d:ℝ) < rem a d by simpa using hrem)
  rw [sub_div]
  linarith only [h, len_lower x d]

private lemma rough_pair {x R S P : ℝ} {r s p : ℕ} (w : Window x R S P)
    (hr : r ∈ block R) (hs : s ∈ block S) (hp : p ∈ block P) :
    ∀ q ∈ Nat.primesBelow p, ¬ q ∣ r*s := by
  obtain ⟨hr', hR, -⟩ := mem_pr.mp hr
  obtain ⟨hs', hS, -⟩ := mem_pr.mp hs
  have hP := (mem_pr.mp hp).2.2
  intro q hq hdvd
  have hq' := Nat.prime_of_mem_primesBelow hq
  have hqp : (q:ℝ) < p := Nat.cast_lt.mpr (Nat.lt_of_mem_primesBelow hq)
  rcases hq'.dvd_mul.mp hdvd with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq' hr').mp h
    linarith only [hqp, hP, hR, w.hS, w.hPS, w.hR]
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq' hs').mp h
    linarith only [hqp, hP, hS, w.hPS]

/-- The lengths per residue are `y` before rounding and `z` after.
Only the crude estimate `log y ≤ y` is needed to compare thresholds. -/
private lemma threshold {y z u v : ℝ} (hy : 4 ≤ y) (hyz : y ≤ z) (hz : z ≤ y+2)
    (hu : 1 ≤ u) (hv : 5*u/2 ≤ v) :
    z/(log z/2 + v) ≤ y/(log y/2 + u) := by
  have hy0 : 0 < y := by linarith only [hy]
  have hu0 := zero_lt_one.trans_le hu
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hly := log_nonneg (show 1 ≤ y by linarith only [hy])
  have hlog := log_le_log hy0 hyz
  have hlz := hly.trans hlog
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (y+2) * (log y/2 + u) := mul_le_mul_of_nonneg_right hz (by positivity)
    _ ≤ y * (log y/2 + 5*u/2) := by
      linarith only [log_le_sub_one_of_pos hy0, le_mul_of_one_le_right hy0.le hu,
        mul_le_mul_of_nonneg_right hy hu0.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hv, hlog]) hy0.le

private lemma exc_bad {A x R S P T : ℝ} {a₀ k b r s p : ℕ} {a : ℤ}
    (w : Ready x R S P T a₀ k b) (hA : 1 ≤ A) (ha₀ : 1000*A ≤ (a₀:ℝ))
    (hr : r ∈ block R) (hs : s ∈ block S) (hlong : 2*P^2 ≤ x/((r*s:ℕ):ℝ))
    (hp : p ∈ block P) (he : exc A x a r s p) :
    bad a₀ T (len x (r*s)) (shift a (r*s)) p := by
  have hd := Nat.mul_pos (mem_pr.mp hr).1.pos (mem_pr.mp hs).1.pos
  have hp1 : (1:ℝ) ≤ p := by linarith only [w.hP4, (mem_pr.mp hp).2.1]
  have hp0 := zero_lt_one.trans_le hp1
  have hy : 4 ≤ x/((r*s:ℕ):ℝ)/p := by
    refine w.hP4.trans ((le_div_iff₀ hp0).mpr ?_)
    have hP0 := zero_le_one.trans w.win.hP.le
    linarith only [mul_le_mul_of_nonneg_left (mem_pr.mp hp).2.2 hP0, hlong]
  have hyz : x/((r*s:ℕ):ℝ)/p ≤ (len x (r*s):ℝ)/p :=
    div_le_div_of_nonneg_right (by linarith only [len_lower x (r*s)]) hp0.le
  have hz : (len x (r*s):ℝ)/p ≤ x/((r*s:ℕ):ℝ)/p + 2 := by
    apply (div_le_iff₀ hp0).mpr
    rw [add_mul, div_mul_cancel₀ _ hp0.ne']
    linarith only [len_upper w.hx.le (r*s), hp1]
  have hu : 1 ≤ A * log (log x) := one_le_mul_of_one_le_of_one_le hA w.hL
  have hv : 5 * (A * log (log x)) / 2 ≤ (a₀:ℝ) * log T / 4 := by
    rw [w.hlogT]
    linarith only [mul_le_mul_of_nonneg_right ha₀ (zero_le_one.trans w.hL)]
  dsimp only [exc] at he
  rw [Nat.cast_mul (r*s) p, div_mul_eq_div_div] at he
  exact lt_of_le_of_lt (threshold hy hyz hz hu hv)
    (he.trans_le (col_len x a hd (rough_pair w.win hr hs hp)))

private lemma product_window {x R S P : ℝ} {r s : ℕ} (w : Window x R S P) (hx : 0 < x)
    (hr : r ∈ block R) (hs : s ∈ block S) :
    x/(R*S)/4 ≤ x/((r*s:ℕ):ℝ) ∧ x/((r*s:ℕ):ℝ) ≤ x/(R*S) := by
  obtain ⟨-, hRr, hr'⟩ := mem_pr.mp hr
  obtain ⟨-, hSs, hs'⟩ := mem_pr.mp hs
  have hS := zero_lt_one.trans w.hS
  have hR : 0 < R := by linarith only [hS, w.hR]
  have hr0 := hR.trans hRr
  have hs0 := hS.trans hSs
  rw [Nat.cast_mul, div_div]
  constructor
  · apply div_le_div_of_nonneg_left hx.le (by positivity)
    calc
      _ ≤ 2*R * (2*S) := mul_le_mul hr' hs' hs0.le (by positivity)
      _ = _ := by ring
  · exact div_le_div_of_nonneg_left hx.le (by positivity)
      (mul_le_mul hRr.le hSs.le hS.le hr0.le)

/-- Conditions on an integral length for an application of compression. -/
structure Admissible (P T : ℝ) (a₀ k m : ℕ) : Prop where
  mem : m ∈ seg (T^k)
  long : 2*P^2 ≤ (m:ℝ)
  root : ∀ p ∈ block P, √((m:ℝ)/p) * T^(a₀+1) ≤ p

/-- All data needed about a single exceptional product. -/
structure PairInfo (x P T : ℝ) (a₀ k : ℕ) (a : ℤ) (d : ℕ) : Prop where
  member : d ∈ seg x
  valid : Admissible P T a₀ k (len x d)
  count : P/T ≤ (((block P).filter (bad a₀ T (len x d) (shift a d))).card:ℝ)

lemma pair_info {A x R S P T : ℝ} {a₀ k b : ℕ} (w : Ready x R S P T a₀ k b)
    (hA : 1 ≤ A) (ha₀ : 1000*A ≤ (a₀:ℝ)) (a : ℤ) :
    ∀ d ∈ pairs A x R S P a, PairInfo x P T a₀ k a d := by
  intro d hd
  obtain ⟨⟨r, s⟩, h, rfl⟩ := mem_image.mp hd
  obtain ⟨hrs, hn⟩ := mem_filter.mp h
  obtain ⟨hr, hs⟩ := mem_product.mp hrs
  have hd := Nat.mul_pos (mem_pr.mp hr).1.pos (mem_pr.mp hs).1.pos
  have hd0 : (0:ℝ) < ((r*s:ℕ):ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨hlo, hhi⟩ := product_window w.win w.hx hr hs
  have hlong := w.low.trans hlo
  have hn2 : 2 ≤ x/((r*s:ℕ):ℝ) := by
    linarith only [hlong, one_le_pow₀ w.win.hP.le (n := 2)]
  have hm0 : 0 < len x (r*s) := by unfold len; omega
  have hm : (len x (r*s):ℝ) ≤ 2 * (x/(R*S)) := by
    linarith only [len_upper w.hx.le (r*s), hn2, hhi]
  refine ⟨mem_seg.mpr ⟨hd, ?_⟩, ⟨mem_seg.mpr ⟨hm0, hm.trans w.high⟩, ?_,
    w.root _ (Nat.cast_pos.mpr hm0) hm⟩, ?_⟩
  · simpa only [one_mul] using (le_div_iff₀ hd0).mp
      (show 1 ≤ x/((r*s:ℕ):ℝ) by linarith only [hn2])
  · linarith only [hlong, len_lower x (r*s)]
  · refine (w.hden.trans hn).trans (Nat.cast_le.mpr (card_le_card ?_))
    exact monotone_filter_right _ fun _ hp he ↦ exc_bad w hA ha₀ hr hs hlong hp he

end E970.Loc.PairAux
