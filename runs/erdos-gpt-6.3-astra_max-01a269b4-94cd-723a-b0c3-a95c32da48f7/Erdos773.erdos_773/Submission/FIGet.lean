import Submission.FIInterfaces
import Submission.FILattice
import Submission.FIFinner

/-! # A joint spectral witness from a large triple with small alias tails -/

noncomputable section
open Filter Finset
namespace E773.FI

private def shifted (s : ℕ → ZZ × ℤ) (u : ZZ → ℤ) (f : Fam) : Fam :=
  fun i => diff (f i) (u (s i).1 * (2 * (s i).2))

private lemma shifted_bdd [Scale] (s : ℕ → ZZ × ℤ) (u : ZZ → ℤ) {f : Fam}
    (hf : Bdd f) : Bdd (shifted s u f) := by
  obtain ⟨hf, A, hA, hF⟩ := hf
  refine ⟨?_, fun i => A i ^ 2, hA.pow 2, ?_⟩
  · filter_upwards [hf] with i hi
    intro x hx
    simp [shifted, diff, hi x hx]
  · filter_upwards [hF] with i hi
    intro x
    rw [shifted, diff, norm_mul, norm_star, sq]
    exact mul_le_mul (hi _) (hi _) (norm_nonneg _) hi.nonneg

private def PeriodOK (q : ℕ) (u : ℤ) (m : ℕ) : Prop := u ≠ 0 ∧ 0 < m ∧ m ≤ 64 * q^2

private lemma good_periods (hs : GoodSizes) {r K : ℕ} {p : ZZ} (hr : 1024 ≤ r)
    (hp : Good r K p) : PeriodOK (r^2) (pyU p) (m1 p) ∧ PeriodOK (r^2) (pyV p) (m2 p) ∧
      PeriodOK (r^2) (pyW p) (m3 p) := by
  obtain ⟨_,hu,hv,hw,_,_,_,_,_,_,_,h1,h2,h3⟩ := hs r K p hr hp
  have hu' := Int.natAbs_pos.mpr hu
  have hv' := Int.natAbs_pos.mpr hv
  have hw' := Int.natAbs_pos.mpr hw
  exact ⟨⟨hu, Nat.mul_pos hv' hw', h1⟩, ⟨hv, Nat.mul_pos hu' hw', h2⟩,
    ⟨hw, Nat.mul_pos hu' hv', h3⟩⟩

private lemma period_le [Scale] : ∀ᶠ i in U, 64 * Q i ^ 2 ≤ N i := by
  filter_upwards [R_atTop 64] with i hi
  have hq : 64 ≤ Q i := hi.trans (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ Q i * Q i ^ 2 := Nat.mul_le_mul_right _ hq
    _ = Q i ^ 3 := (pow_succ' _ _).symm
    _ ≤ N i := Nat.pow_le_pow_right (by omega) (by have := D_big; omega)

private lemma sign_cases {u : ℤ} (hu : u ≠ 0) : (u.sign : ℝ) = 1 ∨ (u.sign : ℝ) = -1 := by
  rcases lt_or_gt_of_ne hu with h|h
  · right; simp [Int.sign_eq_neg_one_of_neg h]
  · left; simp [Int.sign_eq_one_of_pos h]

/-- On the scale `Q²`, the first two moments of a mass are moderate and
its truncated second moment is tiny. -/
private lemma mass_estimates [Scale] (hm : MassBounds) {f : Fam} (hf : Bdd f)
    {m T J : ℕ → ℕ} {u : ℕ → ℤ} (a : ℕ → ℝ)
    (hp : ∀ᶠ i in U, PeriodOK (Q i) (u i) (m i))
    (hT : Tiny ((vn T + 1) / vn J))
    (ht : Tiny (val fun i => aliasTail (N i) (f i) (m i) (T i))) :
    (val fun i => ∑ j ∈ range (grid (N i)), mass (N i) (f i) (m i) (u i).sign (a i) j) ≪ₛ qH^2 ∧
    (val fun i => ∑ j ∈ range (grid (N i)), mass (N i) (f i) (m i) (u i).sign (a i) j ^ 2) ≪ₛ qH^2 ∧
    Tiny ((val fun i => ∑ j ∈ range (grid (N i)),
      smallMass (N i) (f i) (m i) (u i).sign (a i) (1 / J i) j ^ 2) / qH^2) := by
  obtain ⟨A,hA,hf'⟩ := hf.2
  let B i := max (A i) 1
  have hB : Mild (val B) := hA.max mild_one
  have h := (hp.and (period_le.and hf')).mono fun i hi =>
    hm (N i) (m i) (T i) (f i) (B i) (u i).sign (a i) (1 / J i) hi.1.2.1
      (hi.1.2.2.trans hi.2.1) (hi.2.2.mono (le_max_left ..)) (le_max_right ..)
      (sign_cases hi.1.1) (by positivity)
  have hper : vn m ≪ₛ qH^2 := by
    refine SLe.intro (mild_const 64) (vn_nonneg _) ?_
    to_ev
    filter_upwards [hp] with i hi
    exact_mod_cast hi.2.2
  have hC := (mild_const 1000).mul (hB.pow 2)
  have hsum : (val fun i => ∑ j ∈ range (grid (N i)),
      mass (N i) (f i) (m i) (u i).sign (a i) j) ≪ₛ qH^2 := by
    refine (SLe.intro hC (val_nonneg fun i => by unfold mass; positivity) ?_).trans hper
    exact vle.mpr (h.mono fun _ hi => hi.2.1)
  refine ⟨hsum, ?_, ?_⟩
  · refine (SLe.intro hC (val_nonneg fun i => by positivity) ?_).trans hsum
    to_ev
    filter_upwards [h] with i hi
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hi.1 j) (by unfold mass; positivity)
  · have hsmall := ((mild_const 1000).mul hper.mild_div).mul_tiny
      (((hB.pow 2).mul_tiny (hT.pow (by decide : 0 < 2))).add ht)
    refine hsmall.mono (div_nonneg (val_nonneg fun i => by positivity) (sq_nonneg _)) ?_
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [show val B ^ 2 * ((vn T + 1) / vn J)^2 =
          val B ^ 2 * (vn T + 1)^2 * (1 / vn J)^2 by ring]
    exact vle.mpr (h.mono fun _ hi => hi.2.2)

/-- Normalizing the Finner estimate uses one tiny and three moderate factors. -/
private lemma tiny_scan [Scale] {S C X Y Z : H} (hC : Mild C) (hX : Tiny (X / qH^2))
    (hY : Y ≪ₛ qH^2) (hZ : Z ≪ₛ qH^2) (hle : S^4 ≤ C * X * Y * Z^2) :
    Tiny (S / qH^2) := by
  apply Tiny.of_pow (n := 4)
  rw [div_pow]
  refine (((hC.mul_tiny hX).mul hY.mild_div).mul (hZ.mild_div.pow 2)).mono (by positivity) ?_
  calc
    _ ≤ _ := div_le_div_of_nonneg_right hle (show 0 ≤ (qH^2)^4 by positivity)
    _ = _ := by ring

/-- The lattice inversion costs only moderate factors after replacing the
three lengths by `Q/K` and using `Q * spanR² = N²`. -/
private lemma large_scan [Scale] (hs : GoodSizes) {i K : ℕ} {p : ZZ} {f g h : Fn}
    (hr : 1024 ≤ R i) (hn : 0 < N i) (hp : Good (R i) K p)
    (hf : Supported (N i) f) (hg : Supported (N i) g) (hh : Supported (N i) h)
    (htri : (spanR i : ℝ)^2 ≤ K * ‖tri (extent i) p f g h‖) :
    ∃ a b c : ℝ, ∃ l : ℕ, 0 < l ∧ l ≤ 2*K ∧
      (∃ x : ℤ, (l:ℝ)*a = x) ∧ (∃ y : ℤ, (l:ℝ)*b = y) ∧ (∃ z : ℤ, (l:ℝ)*c = z) ∧
      (Q i : ℝ)^2 ≤ (K:ℝ)^4 * (l:ℝ)^3 * scan (N i) p f g h a b c := by
  obtain ⟨_,_,hv,hw,hU,hV,hW,_⟩ := hs _ _ _ hr hp
  have he : 10 * N i ≤ R i * extent i := by
    rw [extent, show N i = R i * spanR i by rw [N_eq, Q, sq, spanR, mul_assoc]]
    exact (Nat.mul_le_mul_right _ (by decide : 10 ≤ 20)).trans_eq (Nat.mul_left_comm ..)
  obtain ⟨a,b,c,l,hl,hl',ha,hb,hc,hscan⟩ :=
    tri_to_scan (by omega) hn he hp.1 hv hw hf hg hh
  refine ⟨a,b,c,l,hl,hl'.trans (Nat.mul_le_mul_left _ hp.2.1),ha,hb,hc,?_⟩
  have hL : (Q i : ℝ)^3 ≤ (K:ℝ)^3 * scaleLen p := by
    have hL' : Q i ^ 3 ≤ K ^ 3 * scaleLen p := calc
      _ = Q i * Q i * Q i := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hU hV) hW
      _ = _ := by unfold scaleLen; ring
    exact_mod_cast hL'
  have hgri : (N i:ℝ) ≤ grid (N i) := by
    exact_mod_cast (show N i ≤ grid (N i) by unfold grid; omega)
  apply le_of_mul_le_mul_left _ (show 0 < (N i:ℝ)^3 by positivity)
  calc
    _ = (N i:ℝ) * (Q i:ℝ)^3 * (spanR i:ℝ)^2 := by
      rw [N_eq, Q, spanR]; push_cast; ring
    _ ≤ (grid (N i):ℝ) * ((K:ℝ)^3 * scaleLen p) * (K * ‖tri (extent i) p f g h‖) :=
      mul_le_mul (mul_le_mul hgri hL (by positivity) (by positivity)) htri
        (by positivity) (by positivity)
    _ = (K:ℝ)^4 * ((grid (N i):ℝ) * scaleLen p * ‖tri (extent i) p f g h‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscan (show 0 ≤ (K:ℝ)^4 by positivity)
    _ = _ := by ring

/-- The rational translates produced by lattice inversion have moderate
common denominator. Without a witness, Finner forces their scan to be tiny
on its natural scale, contradicting the lower bound from the triple. -/
theorem get_witness [Scale] (hs : GoodSizes) (hm : MassBounds) : GetWitness := by
  intro f g h K T J s hf hg hh hK hJ hT htf htg hth htri
  let F := shifted s pyU f
  let G := shifted s pyV g
  let H₀ := shifted s pyW h
  have hF : Bdd F := shifted_bdd s pyU hf
  have hG : Bdd G := shifted_bdd s pyV hg
  have hH : Bdd H₀ := shifted_bdd s pyW hh
  have hr := (R_atTop 1024).and htri
  have hsupport := hF.1.and (hG.1.and hH.1)
  have hex := (hr.and (N_pos.and hsupport)).mono fun i hi =>
    large_scan hs hi.1.1 hi.2.1 hi.1.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2 hi.1.2.2
  obtain ⟨a,ha⟩ := ev_ex.mp hex
  obtain ⟨b,hb⟩ := ev_ex.mp ha
  obtain ⟨c,hc⟩ := ev_ex.mp hb
  obtain ⟨l,hscan⟩ := ev_ex.mp hc
  let S i := scan (N i) (s i).1 (F i) (G i) (H₀ i) (a i) (b i) (c i)
  have hl : Mild (vn l) := by
    refine ((mild_const 2).mul hK).mono (vn_nonneg _) ?_
    to_ev
    filter_upwards [hscan] with i hi
    exact_mod_cast hi.2.1
  have hlarge : qH^2 ≪ₛ val S := SLe.intro ((hK.pow 4).mul (hl.pow 3))
    (sq_nonneg _) (vle.mpr (hscan.mono fun _ hi => hi.2.2.2.2.2))
  have hlJ : ∀ᶠ i in U, l i ≤ J i := by
    apply vn_le.mp
    simpa only [abs_of_nonneg (vn_nonneg _)] using (hl.lt_of_big hJ).le
  by_contra hno
  have hsmall : ∀ᶠ i in U, ∀ θ : ℝ,
      ‖ft (N i) (F i) (a i + (pyU (s i).1 : ℝ) * θ)‖ ≤ 1 / J i ∨
      ‖ft (N i) (G i) (b i + (pyV (s i).1 : ℝ) * θ)‖ ≤ 1 / J i ∨
      ‖ft (N i) (H₀ i) (c i + (pyW (s i).1 : ℝ) * θ)‖ ≤ 1 / J i := by
    filter_upwards [hscan, hlJ, ev_false hno] with i hi hle hn
    obtain ⟨hpos,_,hx,hy,hz,_⟩ := hi
    have hj : 0 < (J i:ℝ) := Nat.cast_pos.mpr (hpos.trans_le hle)
    have big {x : ℝ} (hx : 1 / J i < x) : 1 ≤ J i * x := by
      rw [mul_comm]; exact ((div_lt_iff₀ hj).mp hx).le
    intro θ
    by_contra! ht
    exact hn ⟨θ,a i,b i,c i,l i,hpos,hle,hx,hy,hz,big ht.1,big ht.2.1,big ht.2.2⟩
  have hcut := (hr.and hsmall).mono fun i hi =>
    let ⟨_,hu,hv,hw,_,_,_,_,huv,huw,hvw,_⟩ := hs _ _ _ hi.1.1 hi.1.2.1
    scan_le_of_small (n := N i) (f := F i) (h := G i) (t := H₀ i)
      (a := a i) (b := b i) (c := c i) (η := 1 / J i) hu hv hw huv huw hvw
      (fun j _ k _ => hi.2 (angle (N i) (s i).1 j k))
  -- In each of the three cases the truncated factor gives the saving.
  have hp := hr.mono fun _ hi => good_periods hs hi.1 hi.2.1
  obtain ⟨_,hf₂,hfₛ⟩ := mass_estimates hm hF a (hp.mono fun _ hi => hi.1) hT htf
  obtain ⟨hg₁,hg₂,hgₛ⟩ := mass_estimates hm hG b (hp.mono fun _ hi => hi.2.1) hT htg
  obtain ⟨hh₁,_,hhₛ⟩ := mass_estimates hm hH c (hp.mono fun _ hi => hi.2.2) hT hth
  have hgcd : Mild (vn fun i => 2 * K i ^ 2) := by
    convert (mild_const 2).mul (hK.pow 2) using 1
    to_ev; simp
  have hC := ((mild_const 3).pow 4).mul (hgcd.pow 6)
  have hlow := hlarge.div_right (qH^2)
  rw [div_self (pow_ne_zero _ qH_pos.ne')] at hlow
  apply hlow.not_tiny not_tiny_one
  rcases ev_or.mp hcut with hx|hyz
  · exact tiny_scan hC hfₛ hg₂ hh₁ (vle.mpr hx)
  rcases ev_or.mp hyz with hy|hz
  · exact tiny_scan hC hgₛ hf₂ hh₁ (vle.mpr hy)
  · exact tiny_scan hC hhₛ hf₂ hg₁ (vle.mpr hz)

end E773.FI
