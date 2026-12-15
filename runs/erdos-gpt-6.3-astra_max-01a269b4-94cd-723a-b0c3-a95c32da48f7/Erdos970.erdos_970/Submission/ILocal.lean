import Submission.Base
import Submission.LocDef
import Submission.Col
import Submission.ILocalCentre
import Submission.ILocalScale

/-!
# Local gain from an exceptional slice

A failure of the gain supplies fixed `s,p` and a centre for more than 95%
of the first primes. Factoring off `s*p` gives exactly one length `R*y`
and one shifted residue for all these primes. The pulled-back centre thus
contradicts the rational column bound at this length, with sieve level `p`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Loc
open Real Filter Finset Inc

namespace LocalAux

/-- Here `t` is the original length per residue and `u = R*y/r` the shifted
one. The factors `1.01` and `0.505` leave room since `1.95*1.01*0.505 < 1`. -/
private lemma threshold {y t u v : ℝ} (hy : 10 ≤ y) (hv : 1 ≤ v) (herr : 200*v ≤ log y)
    (hlo : y/2 ≤ u) (hhi : u ≤ y) (htu : t ≤ u) (hut : u ≤ 1.01*t) :
    1.95 * u / log y ≤ t / (log t / 2 + v) := by
  have ht : 1 < t := by linarith only [hy, hlo, hut]
  have ht0 := zero_lt_one.trans ht
  have hlt := log_pos ht
  have hly := hlt.trans_le (log_le_log ht0 (htu.trans hhi))
  have hv0 := zero_lt_one.trans_le hv
  have hd : log t / 2 + v ≤ 0.505 * log y := by
    linarith only [log_le_log ht0 (htu.trans hhi), herr]
  apply (div_le_div_iff₀ hly (by positivity)).mpr
  calc
    _ ≤ 1.95 * (1.01*t) * (0.505 * log y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hut (by norm_num)) hd (by positivity) (by positivity)
    _ ≤ _ := by linarith only [mul_pos ht0 hly]

private lemma rough {x R S P : ℝ} {s p : ℕ} (w : Window x R S P)
    (hs : s ∈ block S) (hp : p ∈ block P) : ∀ q ∈ Nat.primesBelow p, ¬ q ∣ s*p := by
  have hps : p < s := Nat.cast_lt.mp
    ((mem_pr.mp hp).2.2.trans_lt (w.hPS.trans (mem_pr.mp hs).2.1))
  intro q hq h
  have hq' := Nat.prime_of_mem_primesBelow hq
  have hqp := Nat.lt_of_mem_primesBelow hq
  rcases hq'.dvd_mul.mp h with h | h
  · exact (hqp.trans hps).ne ((Nat.prime_dvd_prime_iff_eq hq' (mem_pr.mp hs).1).mp h)
  · exact hqp.ne ((Nat.prime_dvd_prime_iff_eq hq' (mem_pr.mp hp).1).mp h)

/-- Pass an exceptional triple to the column test at the common length. -/
lemma large_column {K r s p : ℕ} {A x R S P y : ℝ} {a : ℤ} (w : Window x R S P)
    (g : Scale K A x R y a s p) (hr : r ∈ block R) (hs : s ∈ block S) (hp : p ∈ block P)
    (he : exc A x a r s p) : 1.95 * (R*y/r) / log y < col (R*y) (shift a (s*p)) r p := by
  have hsp := Nat.mul_pos (mem_pr.mp hs).1.pos (mem_pr.mp hp).1.pos
  have hcol : col x a (r*s*p) p = col (R*y) (shift a (s*p)) r p := by
    rw [show r*s*p = s*p*r by ring, col_factor x a _ _ _ hsp (rough w hs hp), ← g.len]
  obtain ⟨hr', hRr, hrR⟩ := mem_pr.mp hr
  have hr0 : (0:ℝ) < r := Nat.cast_pos.mpr hr'.pos
  have hy0 : 0 ≤ y := by linarith only [g.hy]
  have hlo : y/2 ≤ R*y/r := by
    apply (le_div_iff₀ hr0).mpr
    linarith only [mul_le_mul_of_nonneg_right hrR hy0]
  have hhi : R*y/r ≤ y := by
    apply (div_le_iff₀ hr0).mpr
    linarith only [mul_le_mul_of_nonneg_right hRr.le hy0]
  have hu : R*y/r = (x - rem a (s*p))/((r*s*p:ℕ):ℝ) := by
    rw [g.len, div_div, ← Nat.cast_mul, show s*p*r = r*s*p by ring]
  have htu : x/((r*s*p:ℕ):ℝ) ≤ R*y/r := by
    rw [hu]
    exact div_le_div_of_nonneg_right
      ((le_sub_self_iff x).mpr (by exact_mod_cast rem_le a (s*p) hsp)) (Nat.cast_nonneg _)
  have hut : R*y/r ≤ 1.01 * (x/((r*s*p:ℕ):ℝ)) := by
    rw [hu, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right g.shift_le (Nat.cast_nonneg _)
  rw [← hcol]
  exact (threshold g.hy g.hA g.error hlo hhi htu hut).trans_lt he

end LocalAux

/-- A bad slice would violate the first-prime bound for the reduced centre. -/
theorem local_of_slice (hs : SliceStep) (hr : E970.RatCol.RatBound) : E970.LocalGain := by
  intro A C hA hC
  filter_upwards [hs A C hA hC, eventually_ge_atTop (1000*A)] with B hsB hB
  obtain ⟨K, hK⟩ := exists_nat_gt (2*C*B)
  obtain ⟨R₀, hrat⟩ := eventually_atTop.mp (hr K)
  filter_upwards [hsB, LocalAux.scales hA hC hB hK.le R₀] with x hsx hg
  intro R S P hS hR hP hPS hSlog hlo hhi hPl hPu a
  have w : Window x R S P := ⟨hS, hR, hP, hPS, hSlog, hPl, hPu⟩
  have hreg : Regime B C x R S P := ⟨w, hlo, hhi⟩
  apply le_of_not_gt
  intro hbad
  obtain ⟨s, hsm, p, hpm, c, hc, hcs, hmany⟩ := hsx R S P hreg a hbad
  obtain ⟨hR₀, hg'⟩ := hg R S P hreg
  obtain ⟨y, g⟩ := hg' a s hsm p hpm
  obtain ⟨q, hden, hnum, halign⟩ := LocalAux.pull_centre w hsm hpm hc hcs g.hV g.hU
  have hparams : RatCol.Params K R y p q.num q.den :=
    ⟨by linarith only [g.hy], g.hlo, g.hhi, (mem_pr.mp hpm).1.two_le,
      g.hzlo, g.hzhi, q.den_pos, hden, hnum, q.reduced.symm⟩
  have hfew := hrat R hR₀ y p (shift a (s*p)) q.num q.den hparams
  apply hmany.not_ge
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans hfew
  exact monotone_filter_right _ fun r hrr h ↦
    ⟨halign r hrr h.1, LocalAux.large_column w g hrr hsm hpm h.2⟩

end E970.Loc
