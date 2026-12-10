import Submission.E713.PortProbeWedge
import Submission.E713.PortTrimDegrees

/-! # Uniform cap for a hereditary record

Only the arc estimate for subgraphs on the original labels is required. The
wedge and probe budgets below use the same matching in the same trimmed graph.
-/

open SimpleGraph
open scoped Classical
noncomputable section
namespace E713.Port

/-- After the degree trim the residual square root costs at most `20000 L n`. -/
private theorem coarse_moment {n : ℕ} (H : SimpleGraph (Fin n)) {L : ℝ}
    (hL : 1 ≤ L) (hS : (Darts H : ℝ) ≤ L*n*Real.sqrt n) :
    Real.sqrt (probeMomentBound H ⌊16384*L*Real.sqrt n⌋₊) ≤ 20000*L*n := by
  let N : ℝ := n
  let d := Real.sqrt N
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d^2 = N := Real.sq_sqrt hN
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have hΔ : (⌊16384*L*d⌋₊ : ℝ) ≤ 16384*L*d := Nat.floor_le (by positivity)
  have hprod : (Darts H : ℝ)*(⌊16384*L*d⌋₊ : ℝ) ≤ (L*N*d)*(16384*L*d) :=
    mul_le_mul hS hΔ (Nat.cast_nonneg _) (by positivity)
  have hsq : N^2 ≤ (L*N)^2 := pow_le_pow_left₀ hN
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hN) 2
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    ((probeMomentBound H ⌊16384*L*d⌋₊ : ℕ) : ℝ) =
        128128033*N^2 + 16000*((Darts H : ℝ)*(⌊16384*L*d⌋₊ : ℝ)) := by
      norm_num [probeMomentBound,bigK,N]; ring
    _ ≤ 128128033*N^2 + 16000*((L*N*d)*(16384*L*d)) := by gcongr
    _ = 128128033*N^2 + 262144000*(L*N)^2 := by rw [← hd2]; ring
    _ ≤ (20000*L*N)^2 := by linarith only [hsq, sq_nonneg (L*N)]

/-- For large `L`, the wedge budget forces quadratic matched mass and hence
cubic expenditure, before normalizing by `N² d`. -/
private theorem coarse_lower {N d L S m e : ℝ}
    (hL : 3000000 ≤ L) (hN : 0 ≤ N) (hd : 1 ≤ d) (hd2 : d^2 = N)
    (hS : 1/2*L*N*d ≤ S) (hwed : (1/16*L*d-1)*S ≤ 2*m + N*e)
    (he : e ≤ 20000*L*N) :
    (1/8192 : ℝ)*L^3*(N^2*d) ≤ (1/16*L*d-3)*m := by
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hd0 : 0 ≤ d := le_trans zero_le_one hd
  have hLd : L ≤ L*d := le_mul_of_one_le_right hL0 hd
  have hlo3 : 1/32*L*d ≤ 1/16*L*d-3 := by linarith only [hL,hLd]
  have hlo1 : 1/32*L*d ≤ 1/16*L*d-1 := by linarith only [hlo3]
  have hlo0 : 0 ≤ 1/32*L*d := by positivity
  have hw : (1/64 : ℝ)*L^2*N^2 ≤ (1/16*L*d-1)*S := calc
    _ = (1/32*L*d)*(1/2*L*N*d) := by rw [← hd2]; ring
    _ ≤ _ := mul_le_mul hlo1 hS (by positivity) (hlo0.trans hlo1)
  have herr : 20000*L*N^2 ≤ 1/128*L^2*N^2 := calc
    _ = 20000*(L*N^2) := by ring
    _ ≤ (L/128)*(L*N^2) := mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
    _ = _ := by ring
  have hm : 1/256*L^2*N^2 ≤ m := by
    linarith only [hw.trans hwed, mul_le_mul_of_nonneg_left he hN, herr]
  calc
    _ = (1/32*L*d)*(1/256*L^2*N^2) := by ring
    _ ≤ _ := mul_le_mul hlo3 hm (by positivity) (hlo0.trans hlo3)

/-- In the arc term, `N^(5/3) sqrt d ≤ N²` with `d = sqrt N`; the
remaining square root of `L` gives the saving over the cubic lower bound. -/
private theorem coarse_upper {N L R : ℝ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hR : 0 ≤ R) :
    let d := Real.sqrt N
    3*taboo*(16384*L*d)*N^2 + R*N^(5/3 : ℝ)*(L*(2*(16384*L*d))*Real.sqrt (2*(16384*L*d))) ≤
      (24576000+8388608*R)*(L^2*Real.sqrt L)*(N^2*d) := by
  intro d
  let u := Real.sqrt L
  have hN' : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : 1 ≤ u := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL
  have hpow : Real.sqrt d = N^(1/4 : ℝ) := by
    change Real.sqrt (Real.sqrt N) = _
    rw [Real.sqrt_eq_rpow (Real.sqrt N),Real.sqrt_eq_rpow,← Real.rpow_mul hN'.le]
    norm_num
  have hprod : N^(5/3 : ℝ)*Real.sqrt d ≤ N^2 := calc
    _ = N^(23/12 : ℝ) := by rw [hpow, ← Real.rpow_add hN']; norm_num
    _ ≤ N^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    _ = _ := by norm_num
  have hroot : Real.sqrt (2*(16384*L*d)) ≤ 256*u*Real.sqrt d := calc
    _ = Real.sqrt 32768*u*Real.sqrt d := by
      rw [show (2*(16384*L*d)) = (32768*L)*d by ring,
        Real.sqrt_mul (by positivity : 0 ≤ 32768*L),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 32768)]
    _ ≤ _ := by
      gcongr
      exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hLin : L ≤ L^2*u := calc
    L ≤ L*L := le_mul_of_one_le_right hL0 hL
    _ = L^2 := (sq L).symm
    _ ≤ _ := le_mul_of_one_le_right (sq_nonneg L) hu1
  have htab : 3*taboo*(16384*L*d)*N^2 ≤ 24576000*(L^2*u)*(N^2*d) := calc
    _ = 24576000*L*(N^2*d) := by norm_num [taboo]; ring
    _ ≤ _ := by gcongr
  have harc : R*N^(5/3 : ℝ)*(L*(2*(16384*L*d))*Real.sqrt (2*(16384*L*d))) ≤
      (8388608*R)*(L^2*u)*(N^2*d) := calc
    _ ≤ R*N^(5/3 : ℝ)*(L*(2*(16384*L*d))*(256*u*Real.sqrt d)) := by gcongr
    _ = (8388608*R*(L^2*u)*d)*(N^(5/3 : ℝ)*Real.sqrt d) := by ring
    _ ≤ (8388608*R*(L^2*u)*d)*N^2 := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by ring
  exact (add_le_add htab harc).trans_eq (by dsimp only [u]; ring)

/-- A same-label arc bound on all subgraphs uniformly caps a hereditary
record, independently of its order. No sign condition on `R` is needed. -/
theorem coarseCap (R : ℝ) : ∃ B : ℝ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℝ),
    0 < L → 0 < n → (Darts G : ℝ) = L * n * Real.sqrt n → HereditaryBound G L →
    (∀ H : SimpleGraph (Fin n), H ≤ G → (arcCount H : ℝ) ≤ R * (n : ℝ)^(5/3 : ℝ)) → L ≤ B := by
  refine ⟨max 3000000 ((8192*(24576000+8388608*R))^2), ?_⟩
  intro n G L hL hn hD hh hAll
  by_cases hsmall : L ≤ 3000000
  · exact hsmall.trans (le_max_left ..)
  have hbig : 3000000 ≤ L := (lt_of_not_ge hsmall).le
  have hL1 : 1 ≤ L := by linarith only [hbig]
  let N : ℝ := n
  let d := Real.sqrt N
  have hN : 1 ≤ N := by change 1 ≤ (n : ℝ); exact_mod_cast (show 1 ≤ n from hn)
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hd : 1 ≤ d := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  have hdp : 0 < d := Real.sqrt_pos.mpr hNp
  have hd2 : d^2 = N := Real.sq_sqrt hNp.le
  obtain ⟨H,hsub,hreg,hloss⟩ := trim_regular (δ := 1/2) hL (by norm_num) hh
  have hreg' : SemiRegular H (1/16*L*d) (16384*L*d) := by
    simpa only [Fintype.card_fin, show ((1/2 : ℝ)/8) = 1/16 by norm_num,
      show (64/(1/2 : ℝ))^2 = 16384 by norm_num] using hreg
  have hS : 1/2*L*N*d ≤ (Darts H : ℝ) := by
    rw [Fintype.card_fin,hD] at hloss
    change L*N*d - Darts H ≤ 1/2*L*N*d at hloss
    linarith only [hloss]
  have hShi : (Darts H : ℝ) ≤ L*N*d := (Nat.cast_le.mpr (trim_darts_mono hsub)).trans_eq hD
  have hΔ (v : Fin n) : H.degree v ≤ ⌊16384*L*d⌋₊ := Nat.le_floor (hreg'.2 v)
  have hwed := probe_budget_lower H _ hreg'.1 hΔ
  rw [Fintype.card_fin] at hwed
  have hlower := coarse_lower hbig hNp.le hd hd2 hS hwed (coarse_moment H hL1 hShi)
  have hArc := hAll H hsub
  have hR : 0 ≤ R := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hArc)
    (Real.rpow_pos_of_pos hNp _)
  have hprobe := probe_budget_crude_of_arcCount (probeMatching H) hL.le (by positivity)
    (hh.mono hsub) hreg' (by simpa only [Fintype.card_fin] using hArc)
  rw [Fintype.card_fin] at hprobe
  have h := (hlower.trans hprobe).trans (coarse_upper hN hL1 hR)
  have h' := le_of_mul_le_mul_right h (by positivity : 0 < N^2*d)
  let u := Real.sqrt L
  have hup : 0 < u := Real.sqrt_pos.mpr hL
  have hu2 : u^2 = L := Real.sq_sqrt hL.le
  have hfinal : u*(L^2*u) ≤ (8192*(24576000+8388608*R))*(L^2*u) := calc
    _ = L^3 := by rw [← hu2]; ring
    _ ≤ _ := by
      change 1/8192*L^3 ≤ (24576000+8388608*R)*(L^2*u) at h'
      linarith only [h']
  have hu := le_of_mul_le_mul_right hfinal (by positivity : 0 < L^2*u)
  exact (hu2.symm.le.trans (pow_le_pow_left₀ hup.le hu 2)).trans (le_max_right ..)

end E713.Port
