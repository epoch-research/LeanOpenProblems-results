import Submission.Proof.PackSupply
import Submission.Proof.PackEdges
import Submission.Proof.PackClique

/-! # Pointwise pairwise-coprime packings on square-length integer intervals

The chosen sites are actual integers within the interval, not just offsets with
an unspecified CRT lift. At a constant fraction of the square-root cutoff the
pointwise supply yields a packing of order `x / log x`. At the larger cutoff
`x * ceil(log x)` a supply of the same order would yield an order-`x` packing.
-/
namespace Erdos970.Research.Brun.Pack
open Finset Real Filter

/-- Pairwise coprimality of distinct signed integer sites, tested on magnitudes. -/
def Honest (T : Finset ℤ) : Prop := (T : Set ℤ).Pairwise (fun i j => i.natAbs.Coprime j.natAbs)

/-- Finite conversion with a lower input `S₀` for the population and a budget for
ordered edges. It may be used with a subset of any presieved interval. -/
theorem honest_of_energy {S : Finset ℤ} {g S₀ : ℝ} (hg : 0 < g) (hpop : S₀ ≤ S.card)
    (hdiag : 2 * g ≤ S₀) (hedge : 2 * g * (conflictCount S : ℝ) ≤ S₀ ^ 2) :
    ∃ T ⊆ S, Honest T ∧ g ≤ T.card := by
  obtain ⟨T, hT, ht, hsize⟩ := pack_clique_real S (fun i j : ℤ => ¬ i.natAbs.Coprime j.natAbs)
    (fun _ _ h hc => h hc.symm)
  change (S.card : ℝ)^2 ≤ (T.card : ℝ) * (S.card + (conflictCount S : ℝ)) at hsize
  refine ⟨T, hT, fun _ hi _ hj hij => not_not.mp (ht hi hj hij), ?_⟩
  by_contra! hbad
  have hpos := (mul_pos two_pos hg).trans_le hdiag
  have h₁ := mul_lt_mul_of_pos_right hbad (hpos.trans_le hpop)
  have h₂ := mul_le_mul_of_nonneg_right hbad.le (Nat.cast_nonneg (conflictCount S) : (0 : ℝ) ≤ _)
  have h₃ := mul_le_mul_of_nonneg_right (hdiag.trans hpop) (Nat.cast_nonneg S.card)
  have h₄ := hedge.trans (pow_le_pow_left₀ hpos.le hpop 2)
  nlinarith only [hsize, h₁, h₂, h₃, h₄]

/-- No restrictions on the translate `a`, including its sign or size. -/
theorem honest_log_square : ∃ c > (0 : ℝ), ∀ᶠ x : ℕ in atTop, ∀ a : ℤ,
    ∃ T ⊆ Ico a (a + (x^2 : ℕ)), Honest T ∧ c * (x : ℝ) / log x ≤ T.card := by
  obtain ⟨d, hd, c, hc, hs⟩ := Edge.Buffer.pack_supply
  let C : ℝ := 5152 * d
  have hC : 0 < C := mul_pos (by norm_num) (Nat.cast_pos.mpr hd)
  let b := min (c / 2) (c^2 / (2*C))
  have hb : 0 < b := lt_min (div_pos hc two_pos) (div_pos (sq_pos_of_pos hc) (mul_pos two_pos hC))
  have hb₁ : 2*b ≤ c := by linarith only [show b ≤ c/2 from min_le_left ..]
  have hb₂ : 2*b*C ≤ c^2 := by
    have hh := (le_div_iff₀ (mul_pos two_pos hC)).mp (show b ≤ c^2/(2*C) from min_le_right ..)
    linarith only [hh]
  refine ⟨b, hb, ?_⟩
  filter_upwards [hs, pack_edges_div d hd, eventually_gt_atTop (1 : ℕ)] with x hcard he hx a
  have hx' : 1 < (x : ℝ) := Nat.one_lt_cast.mpr hx
  have hL := log_pos hx'
  let u : ℝ := x / log x
  have hu : 1 ≤ u := (one_le_div hL).mpr (by linarith only [log_le_sub_one_of_pos (zero_lt_one.trans hx')])
  have hu₀ := zero_lt_one.trans_le hu
  obtain ⟨T,hT,ht,hbT⟩ := honest_of_energy (S := liv (Nat.primesLE (x/d)) 1 a (x^2))
    (g := b*u) (S₀ := c*u^2) (mul_pos hb hu₀) (by simpa only [u, div_pow, mul_div_assoc] using hcard a)
    (calc 2*(b*u) = (2*b)*u := by ring
          _ ≤ c*u := mul_le_mul_of_nonneg_right hb₁ hu₀.le
          _ ≤ c*u^2 := mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_right hu hu₀.le] : u ≤ u^2) hc.le)
    (calc _ ≤ 2*(b*u)*(C*u^3) := mul_le_mul_of_nonneg_left (by simpa only [C, u, div_pow, mul_div_assoc] using he a) (by positivity)
          _ = (2*b*C)*u^4 := by ring
          _ ≤ c^2*u^4 := mul_le_mul_of_nonneg_right hb₂ (by positivity)
          _ = (c*u^2)^2 := by ring)
  exact ⟨T,hT.trans (filter_subset ..),ht,by simpa only [u, mul_div_assoc] using hbT⟩

/-- Actual survivors at the postcritical cutoff on just the translate being packed
suffice. No lower bound at that cutoff is asserted. -/
theorem honest_of_log_cut {c : ℝ} (hc : 0 < c) : ∃ b > (0 : ℝ), ∀ᶠ x : ℕ in atTop, ∀ a : ℤ,
    c*(x : ℝ)^2/(log x)^2 ≤ ((liv (Nat.primesLE (x*⌈log (x : ℝ)⌉₊)) 1 a (x^2)).card : ℝ) →
    ∃ T ⊆ Ico a (a + (x^2 : ℕ)), Honest T ∧ b*(x : ℝ) ≤ T.card := by
  let b := min (c/2) (c^2/(2*2576))
  have hb : 0 < b := lt_min (div_pos hc two_pos) (by positivity)
  have hb₁ : 2*b ≤ c := by linarith only [show b ≤ c/2 from min_le_left ..]
  have hb₂ : 2*b*2576 ≤ c^2 := by linarith only [show b ≤ c^2/(2*2576) from min_le_right ..]
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 (s := 1) (by norm_num)).bound one_pos
  refine ⟨b,hb,?_⟩
  filter_upwards [pack_edges_log, tendsto_natCast_atTop_atTop.eventually hsmall,
    eventually_gt_atTop (1 : ℕ)] with x he hxL hx a hs
  have hx' : 1 < (x : ℝ) := Nat.one_lt_cast.mpr hx
  have hL := log_pos hx'
  have hsq : (log (x : ℝ))^2 ≤ x := by
    simpa only [rpow_ofNat, rpow_one, norm_of_nonneg (sq_nonneg _), norm_of_nonneg x.cast_nonneg, one_mul] using hxL
  have hx₀ := zero_lt_one.trans hx'
  obtain ⟨T,hT,ht,hbT⟩ := honest_of_energy (g := b*x) (mul_pos hb hx₀) hs
    (by rw [le_div_iff₀ (sq_pos_of_pos hL)]
        nlinarith only [mul_le_mul hb₁ hsq (sq_nonneg _) hc.le |> fun h => mul_le_mul_of_nonneg_right h hx₀.le])
    (calc _ ≤ (2*(b*x))*(2576*(x : ℝ)^3/(log x)^4) := mul_le_mul_of_nonneg_left (he a) (by positivity)
          _ = (2*b*2576)*((x : ℝ)^4/(log x)^4) := by ring
          _ ≤ c^2*((x : ℝ)^4/(log x)^4) := mul_le_mul_of_nonneg_right hb₂ (by positivity)
          _ = (c*x^2/(log x)^2)^2 := by ring)
  exact ⟨T,hT.trans (filter_subset ..),ht,hbT⟩

/-- A full cover injects any actual pairwise-coprime family into its payer labels. -/
theorem honest_le_primeFactors {n m : ℕ} (hn : 0 < n) {a : ℤ} (hcov : Sharp.Covered n a m)
    {T : Finset ℤ} (hT : T ⊆ Ico a (a + m)) (ht : Honest T) : T.card ≤ n.primeFactors.card := by
  have pay (i : T) : ∃ p ∈ n.primeFactors, p ∣ i.val.natAbs := by
    obtain ⟨hl, hlt⟩ := mem_Ico.mp (hT i.property)
    let j := (i.val-a).toNat
    have hij : a+j = i.val := by dsimp only [j]; rw [Int.toNat_of_nonneg (by omega)]; omega
    have hj : j < m := by omega
    obtain ⟨p,hp,hi,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hcov j hj)
    exact ⟨p,hp.mem_primeFactors hpn hn.ne',hij ▸ hi⟩
  choose f hf hp using pay
  let g := fun i : T => (⟨f i, hf i⟩ : n.primeFactors)
  have inj : Function.Injective g := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have he : f i = f j := congrArg Subtype.val hij
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨f i,Nat.prime_of_mem_primeFactors (hf i),hp i,he.symm ▸ hp j⟩
      (ht i.property j.property hne)
  simpa using Fintype.card_le_of_injective g inj

/-- A pointwise order-`x` honest packing would suffice for the conjecture. -/
theorem quadratic_of_pointwise_packing (hp : ∃ b > (0 : ℝ), ∀ᶠ x : ℕ in atTop, ∀ a : ℤ,
    ∃ T ⊆ Ico a (a + (x^2 : ℕ)), Honest T ∧ b*(x : ℝ) ≤ T.card) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (uniformLength k : ℝ) ≤ C*k^2 := by
  by_contra hneg
  obtain ⟨b,hb,hw⟩ := hp
  obtain ⟨K,hK⟩ := eventually_atTop.mp hw
  obtain ⟨u, hu⟩ := exists_nat_gt (1/b)
  let A := max (max 1 u) K
  have hA : 0 < A := (lt_of_lt_of_le (by decide : 0 < 1) (le_max_left 1 u)).trans_le (le_max_left ..)
  have hbA : 1 < b*(A : ℝ) := by
    have h := (div_lt_iff₀ hb).mp (hu.trans_le (Nat.cast_le.mpr ((le_max_right 1 u).trans (le_max_left (max 1 u) K))))
    linarith only [h]
  obtain ⟨k,hk,hbad⟩ := not_quadratic_iff_bad.mp hneg (A^2) (pow_pos hA 2)
  rw [← mul_pow] at hbad
  unfold IntervalBound at hbad
  push Not at hbad
  obtain ⟨n,hn,hnc,a,hcov⟩ := hbad
  obtain ⟨T,hT,ht,hbc⟩ := hK (A*k) ((le_max_right ..).trans (Nat.le_mul_of_pos_right _ hk)) a
  have hle := (honest_le_primeFactors hn hcov hT ht).trans hnc
  push_cast at hbc
  have h := mul_lt_mul_of_pos_right hbA (Nat.cast_pos.mpr hk : (0:ℝ) < k)
  linarith only [h, hbc, (show (T.card : ℝ) ≤ k by exact_mod_cast hle)]

/-- A shift-uniform postcritical population of order `x²/log²(x)` would suffice
by honest packing on the original interval itself. -/
theorem quadratic_of_log_cut_supply (hp : ∃ c > (0 : ℝ), ∀ᶠ x : ℕ in atTop, ∀ a : ℤ,
    c*(x : ℝ)^2/(log x)^2 ≤ ((liv (Nat.primesLE (x*⌈log (x : ℝ)⌉₊)) 1 a (x^2)).card : ℝ)) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (uniformLength k : ℝ) ≤ C*k^2 := by
  obtain ⟨c,hc,hs⟩ := hp
  obtain ⟨b,hb,hp⟩ := honest_of_log_cut hc
  apply quadratic_of_pointwise_packing
  exact ⟨b,hb,hs.mp (hp.mono fun _ h h' a => h a (h' a))⟩

end Erdos970.Research.Brun.Pack
