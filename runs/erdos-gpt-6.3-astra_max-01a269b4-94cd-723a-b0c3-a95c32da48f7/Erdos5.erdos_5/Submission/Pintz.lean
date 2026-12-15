import Submission.PtBalance
import Submission.PtInterval
import Submission.PtLocations
import Submission.PtMarks

/-!
# An initial interval of limit points

Choose the sites in a short real interval, and discretize by a dilation
parameter confined to a short relative range. The number of sites and the
length of the interval are fixed *before* any site spacing is prescribed.

## Route to the prescribed-sites estimate

* `PtLocations` approximates the desired offsets, in units of `log X`,
  by `W i * t` with `M*T < t ≤ (M+1)*T`. All the coefficients `W i`
  are divisible by a common small primorial; outside it, the coefficients
  are distinct modulo each sieving prime.
* The weight is the square of `total`, the sum defined in `AvShape`. At a
  prime p a summand can select at most one of the sites. The corresponding
  local factors are centered and have disjoint supports (`PtMarks`).
  The product of the selected primes is cut off at R. `AvWeigh` bounds
  the unconditioned second moment and the mass retained after the cut.
* For the prime contribution at site j, change variables to the prime
  m = n + W j * t. `AvPoint` expands the average over t as a main term
  plus periodic tests in m. The average over t makes the tests small
  pointwise (`AvTime`, `AvError`); this is used at small moduli in
  `AvEstimate`. For larger moduli the estimate uses `AvVaughan` and
  `AvBilinear`. `PtProfit` localizes the gain to the indicated range of t.
* Two prime hits need not be consecutive. `PtUpper` bounds the weighted
  count of primes at **unmarked** offsets by applying a second sieve,
  omitting primes at which that offset coincides with a site. `PtSing`
  controls the cost of the omissions on summing over offsets. Taking the
  whole window short enough, `PtBalance` makes this contribution small
  enough for `count_found` in `PtCount` to give a consecutive pair.

## Why this proves an initial interval

If arbitrarily small positive limits were missing, the open complement
of the limit set would contain all pair distances of some k distinct sites
in the short interval. Indeed, starting with one site, one can place a
new site at a sufficiently small missing distance from the last one;
all its other distances remain in the open complement. `PtInterval`
then takes a subsequence on which the pair supplied by `many_sites` is
fixed. Its distance is a limit, a contradiction. This argument needs
missing distances arbitrarily close to zero: `many_sites` does not
prescribe which pair of sites occurs.
-/

open Filter Real Finset
open scoped Topology
namespace Erdos5
open Av

private theorem approx_dist {n a b : ℕ} {Y u v ε : ℝ} (h : n+a < n+b) (hy : 0 < Y)
    (ha : |(a:ℝ)/Y-u| < ε/2) (hb : |(b:ℝ)/Y-v| < ε/2) :
    abs (((↑(n+b:ℕ):ℝ) - ↑(n+a:ℕ)) / Y - |u-v|) < ε := by
  have he : ((↑(n+b:ℕ):ℝ) - ↑(n+a:ℕ)) / Y = |(a:ℝ)/Y - b/Y| := by
    rw [abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (by omega : a ≤ b)) hy.le)), Nat.cast_add, Nat.cast_add]
    ring
  rw [he]
  refine (abs_abs_sub_abs_le _ _).trans_lt ?_
  rw [show (a:ℝ)/Y-b/Y-(u-v) = (a/Y-u)-(b/Y-v) by ring]
  exact (abs_sub _ _).trans_lt (by linarith only [ha,hb])

/-- A uniform prescribed-sites result for all choices of `k` distinct points
in a sufficiently short interval. -/
theorem many_sites {k l : ℕ} (hl : 10000000000000 ≤ l) (hk : 2^l ≤ k) :
    ∃ d : ℝ, 0 < d ∧ ∀ u : Fin k → ℝ, Function.Injective u → (∀ i, 0 < u i ∧ u i < d) →
      ∀ ε : ℝ, 0 < ε → ∀ Y : ℕ, ∃ X p q : ℕ, Y ≤ X ∧ X / (16*k) < p ∧ p ≤ X ∧ Consecutive p q ∧
        ∃ i j : Fin k, i ≠ j ∧ abs (((q:ℝ)-p) / log X - |u i - u j|) < ε := by
  have hk' : 0 < k := (Nat.two_pow_pos l).trans_le hk
  let N := spanPower k l
  have hn : 0 < N := by unfold N spanPower; positivity
  obtain ⟨d,hd,h⟩ := sites_found k l hl hk
  refine ⟨d,hd,?_⟩
  intro u hi hu ε he Y
  obtain ⟨M,a,hm,ha,hz⟩ := locations hn hd (half_pos he) u hi hu
  have hall : ∀ᶠ w : ℕ in atTop, ∀ i : Fin k, a i.val ≤ w :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  obtain ⟨w,hw,hk4,hf⟩ := (hall.and ((eventually_ge_atTop (4*k)).and (h M hm))).exists
  let W := fun n => primorial w * a n
  have hpos := primorial_pos w
  have hdv (i : Fin k) : primorial w ∣ W i.val := dvd_mul_right _ _
  have hin (i j : Fin k) (he : W i.val = W j.val) := ha i j (Nat.mul_left_cancel hpos he)
  obtain ⟨z,hy,hz2,⟨T,hT,hmin,hloc⟩,hfound⟩ := ((eventually_ge_atTop Y).and
    ((eventually_ge_atTop 2).and ((hz _ hpos).and hf))).exists
  have hmarks (p) (hp : p ∈ zone w z l) : ∃ y, Marks p k W y := by
    obtain ⟨hp1,hp2⟩ := mem_sdiff.mp hp
    have hpr := (Sift.mem_small.mp hp1).1
    have hlt : w < p := lt_of_not_ge fun he => hp2 (Sift.mem_small.mpr ⟨hpr,he⟩)
    have hco := hpr.coprime_iff_not_dvd.mpr
      (show ¬ p ∣ primorial w from fun he => hlt.not_ge (hpr.dvd_primorial_iff.mp he))
    refine custom_marks W hk' (hk4.trans_lt hlt) ?_
    intro i j he
    exact ha i j ((Nat.ModEq.cancel_left_of_coprime hco he).eq_of_lt_of_lt
      ((hw i).trans_lt hlt) ((hw j).trans_lt hlt))
  choose! x hx using hmarks
  obtain ⟨t,ht,n,i,j,hne,hp₁,hp₂,hpair⟩ :=
    hfound hx hdv hin hT hmin (fun t h i => (hloc t h i).1)
  let X := ((z^N)^2)^200
  have hx' : z ≤ X := (Nat.le_self_pow hn.ne' _).trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_self_pow (by decide : 200 ≠ 0) _))
  have hy' := log_pos (Nat.one_lt_cast.mpr (show 1 < X from hz2.trans hx'))
  exact ⟨X,_,_,hy.trans hx',hp₁,hp₂,hpair,i,j,hne,
    approx_dist hpair.2.2.1 hy' (hloc t ht i).2 (hloc t ht j).2⟩

/-- Every nonnegative real up to some positive constant occurs as a
subsequential limit of the normalized consecutive gaps. -/
theorem pintz : ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c → ∃ n : ℕ → ℕ, StrictMono n ∧
    Tendsto (fun i => (primeGap (n i):ℝ) / log (n i)) atTop (𝓝 C) := by
  obtain ⟨l,hl⟩ := exists_gt (10000000000000 : ℕ)
  obtain ⟨k,hk⟩ := exists_gt (2^l : ℕ)
  have hk0 : 0 < k := (Nat.two_pow_pos l).trans hk
  obtain ⟨d,hd,h⟩ := many_sites hl.le hk.le
  exact interval_of_sites (B := 16*k) (by omega) hd h

end Erdos5
