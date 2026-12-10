import Submission.Proof.Mass13

/-! # From normalized Dirichlet modes to short integer intervals

Use `L=log X` and `log n/L²` as the circle coordinate. The period may grow
polynomially here: arbitrary mode savings are available before the interval is
extracted. This choice makes the anti-alias tail exponentially small.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset Real
open scoped Classical
namespace Fejer13

noncomputable def dyadError (k N : ℕ) (L η E : ℝ) : ℝ :=
  momentCost k*(1+2*L) * sqrt ((((η/L^2)⁻¹/4)^2)*(4/(N:ℝ))) + (N:ℝ)*E +
    momentCost k*exp (-(L/2)/4)*(1+2*L) + 2*(momentCost k*(4*η+exp (η-L)))

/-- Extract a full weighted integer interval; no boundary/tail hypotheses
other than the unconditionally true majorant `wt` remain. -/
theorem weighted_dyad {N : ℕ} [NeZero N] {a : ℕ → ℂ} (k : ℕ) {L η E : ℝ}
    (hL : 4≤L) (hη : 0<η) (hη' : 2*η≤1) (hE : 0≤E) (ha : ∀ n, ‖a n‖ ≤ wt k L n)
    (ht : ∀ r ∈ range N, ∀ s ∈ range N,
        ‖∑' n : ℕ, a n * phase (((r:ℝ)-(s:ℝ))*(log n/L^2))‖ ≤ E)
    (u v : ℕ) (hu : 0<u) (hlu : L ≤ log u) (huv : u≤v) (hv : log v ≤ 2*L) :
    ‖∑ n ∈ Ioc u v, a n‖ ≤ dyadError k N L η E := by
  let Z := L^2
  have hp : 0<L := by linarith
  have hz : 0<Z := sq_pos_of_pos hp
  have q (p : ℕ) : 0 ≤ log p/Z := div_nonneg (logNat_nonneg _) hz.le
  have u' : 0<(u:ℝ) := by exact_mod_cast hu
  have v' : 0<(v:ℝ) := by exact_mod_cast hu.trans_le huv
  have uv' := log_le_log u' (Nat.cast_le.mpr huv : (u:ℝ) ≤ (v:ℝ))
  have hhalf : log v/Z ≤ 1/2 := by apply (div_le_iff₀ hz).mpr; dsimp [Z]; nlinarith
  obtain ⟨has,hm⟩ := full_mass k hp ha
  have hw := window a has (fun p => log p/Z) q (u:=log u/Z) (v:=log v/Z) (h:=η/Z)
    (q u) (div_le_div_of_nonneg_right uv' hz.le) hhalf (div_pos hη hz) hE ht
  have hequiv (n : ℕ) : (log u/Z < log n/Z ∧ log n/Z ≤ log v/Z) ↔ n ∈ Ioc u v := by
    rw [div_lt_div_iff_of_pos_right hz,div_le_div_iff_of_pos_right hz,mem_Ioc]
    rcases eq_or_ne n 0 with rfl|hn
    · simp only [Nat.cast_zero,log_zero,not_lt_of_ge (logNat_nonneg u),false_and,Nat.not_lt_zero]
    · have hn' : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [log_lt_log_iff u' hn',log_le_log_iff hn' v',Nat.cast_lt,Nat.cast_le]
  simp_rw [hequiv] at hw
  rw [tsum_eq_sum (s:=Ioc u v) (fun n hn => if_neg hn)] at hw
  simp only [sum_ite_mem,inter_self] at hw
  have hz' (p n : ℕ) (h : |log n/Z-log p/Z|≤η/Z) : |log n-log p|≤η := by
    rwa [← sub_div,abs_div,abs_of_pos hz,div_le_div_iff_of_pos_right hz] at h
  let tail := fun n : ℕ => if L/2 ≤ log n/L then ‖a n‖ else 0
  let strip := fun (p n : ℕ) => if |log n-log p|≤η then ‖a n‖ else 0
  let cost := fun n : ℕ => if seam (log u/Z) (log v/Z) (η/Z) (log n/Z) then ‖a n‖ else 0
  have hs0 (p n : ℕ) : 0 ≤ strip p n := by dsimp [strip]; split <;> positivity
  have hss (p : ℕ) : Summable (strip p) := Summable.of_nonneg_of_le (hs0 p) (fun n => by dsimp [strip]; split <;> simp) has
  obtain ⟨hts,htb⟩ := tail_mass k hp ha (L/2)
  have ht0 (n : ℕ) : 0 ≤ tail n := by dsimp [tail]; split <;> positivity
  have hpoint (n : ℕ) : cost n ≤ (tail n+strip u n)+strip v n := by
    dsimp only [cost]; split_ifs with hh
    · rcases hh with hf|hl|hr
      · have ht' : L/2 ≤ log n/L := by
          apply (le_div_iff₀ hp).mpr
          have := (lt_div_iff₀ hz).mp hf
          dsimp [Z] at this
          nlinarith
        dsimp only [tail]; rw [if_pos ht']; linarith [hs0 u n,hs0 v n]
      · have hu' : strip u n = ‖a n‖ := if_pos (hz' u n hl)
        rw [hu']; linarith [ht0 n,hs0 v n]
      · have hv' : strip v n = ‖a n‖ := if_pos (hz' v n hr)
        rw [hv']; linarith [ht0 n,hs0 u n]
    · linarith [hs0 u n,hs0 v n,ht0 n]
  have hc0 (n) : 0 ≤ cost n := by dsimp [cost]; split <;> positivity
  have htS : Summable tail := hts
  have rhs := (htS.add (hss u)).add (hss v)
  have hcost := (Summable.of_nonneg_of_le hc0 hpoint rhs).tsum_le_tsum hpoint rhs
  rw [Summable.tsum_add (htS.add (hss u)) (hss v),htS.tsum_add (hss u)] at hcost
  have hb (p : ℕ) (hh : L ≤ log p) : (∑' n, strip p n) ≤ momentCost k*(4*η+exp (η-L)) :=
    (strip_mass (Cpos k).le (fun n => (ha n).trans (wt_harm _ hp n)) (log p) hη.le hη').trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (exp_le_exp.mpr (by linarith)) _) (Cpos k).le)
  have hb' : ((∑' n, tail n)+(∑' n, strip u n))+(∑' n, strip v n) ≤
      momentCost k*exp (-(L/2)/4)*(1+2*L) + 2*(momentCost k*(4*η+exp (η-L))) := by
    linarith [show (∑' n, tail n) ≤ _ from htb,hb u hlu,hb v (hlu.trans uv')]
  have hcp := hcost.trans hb'
  apply hw.trans
  dsimp only [dyadError]
  exact (add_le_add (add_le_add_left (mul_le_mul_of_nonneg_right hm (sqrt_nonneg _)) _) hcp).trans_eq (by ring)

end Fejer13
