import Submission.NumData

/-! # Real-root isolation for the four words

We measure the quartic root coordinate `w` in units of `1/S`, with
`S = 2^512`. Evaluating the cleared quartic over `ℤ` certifies a sign
change in each interval `[rootLo, rootLo+1]` in this coordinate.
The integer endpoint tests also certify the symbol enclosures after
one square-root operation. -/

namespace E97
namespace SymbolCert

def S : ℤ := 2^512
def R : ℤ := 2^240
def den : ℤ := S * R
def gain : ℤ := 2^152
def oddPar (f : Fin 4) : ℤ := 2 * (f.val : ℤ) + 1

def rootLo : Fin 4 → Fin 4 → ℤ :=
  ![![12319914080513533932346594034339528555850169335642703120556863277309524470228101500457407779087037117889894994105937229634010299868620692038796462665138547,
      14558016008638139295270009584210296798529331063418323716724016939203105468227585792413774288602417103211213464237855561886248072553383803565209971413766036,
      52481023641074846202600115406818933838867498039543643171893790279405714682140149091595597202232100035238945826694574692382521341506349046166958273616654443,
      54719125569199451565523530956689702081546659767319263768060943941299295680139633383551963711747480020560264296826493024634759114191112157693371782365281932],
    ![10296515272071020491620435617477036474144174762977897667193014662262357433367184529464438669320691966109789153287087705344339185895731685390559357826842094,
      17098375826055818869028845380677351145291297101052095246296892389736414371812805309803198124824229825454993317629541048795024995715477219125874310589508929,
      49940663823657166628841279610351879492105532001909871642320914828872405778554929574206173366010287312995165973302889205473744418344255630606293934440911550,
      56742524377641965006249689373552194163252654339984069221424792556346462717000550354544932821513825172340370137645342548924430228164001164341608887203578385],
    ![8435808034098519528643124725377308890516369030992588650139092292062986506369732784196154409392773745986787459761244462216196671473841104624215767250816571,
      20111711894913895649361037497308769191219048730888590066585342165582646045110320465202811447250355141535047787279729076280630824217919854919650486930898943,
      46927327754799089848509087493720461446177780372073376822032465053026174105257414418806560043584161996915111503652701177988138589841812994812517758099521536,
      58603231615614465969227000265651921746880460071969378238478714926545833643998002099813217081441743392463371831171185792052572742585891745107952477779603908],
    ![6703903964971298549787012499102923063739682910296196688861780721860882015036773488400937149083451713845015929093243025426876941405973284973216837656379391,
      24038767916747316022102536039862456058613872807449653580516460274253757771705726617209230017009837836218146554852035344510316389791625114215647083977931731,
      43000271732965669475767588951166774578782956295512313308101346944355062378662008266800141473824679302232012736080394909758453024268107735516521161052488748,
      60335135684741686948083112491926307573657146192665770199756026496747938135330961395608434341751065424605143361839187228841892472653759564758951407374041088]]

/-- The quartic after substituting `y = (n-s*r)/(s*r)` and clearing
its positive denominator. Keeping it in this form avoids cancellation
in real arithmetic; the endpoint checks use exact integer products. -/
def quart {K : Type*} [CommRing K] (s r m n : K) : K :=
  let p := (n-s)*(n-4*s)
  let c := s*r
  16*r^4*p^2 - m^2*((c^2+4*p)^2-16*p*(n-c)^2)

private theorem int_signs : ∀ f j : Fin 4,
    quart S R (oddPar f) (rootLo f j) * quart S R (oddPar f) (rootLo f j + 1) < 0 := by
  decide +kernel

private theorem disjoint_intervals : ∀ (f i j : Fin 4), i < j → rootLo f i + 1 < rootLo f j := by
  decide +kernel

private theorem int_boxes : ∀ (f i : Fin 4),
    let l := rootLo f i
    let r := urNum f (i.castAdd 4)
    let v := uiNum f (i.castAdd 4)
    0 ≤ l ∧ l+1 ≤ 2*den ∧
    (r-1)*gain ≤ den-(l+1) ∧ den-l ≤ (r+1)*gain ∧ 1 ≤ v ∧
    ((v-1)*gain)^2 ≤ l*(2*den-(l+1)) ∧ (l+1)*(2*den-l) ≤ ((v+1)*gain)^2 := by
  decide +kernel

theorem table_mirror : ∀ (f j : Fin 4),
    urNum f (j.natAdd 4) = urNum f (j.castAdd 4) ∧
      uiNum f (j.natAdd 4) = -uiNum f (j.castAdd 4) := by
  decide +kernel

private theorem exists_coord (f i : Fin 4) : ∃ n : ℝ,
    n ∈ Set.Icc (rootLo f i : ℝ) (rootLo f i + 1 : ℝ) ∧
    quart (S : ℝ) R (oddPar f) n = 0 := by
  let g := quart (S : ℝ) R (oddPar f)
  have hc : Continuous g := by unfold g quart; fun_prop
  have h : g (rootLo f i) * g ((rootLo f i : ℝ) + 1) < 0 := by
    dsimp [g, quart]
    exact_mod_cast (show _ from int_signs f i)
  have hl : (rootLo f i : ℝ) ≤ rootLo f i + 1 := by linarith
  rcases mul_neg_iff.mp h with h | h
  · exact intermediate_value_Icc' hl hc.continuousOn ⟨h.2.le, h.1.le⟩
  · exact intermediate_value_Icc hl hc.continuousOn ⟨h.1.le, h.2.le⟩

/-- `coord` is the chosen quartic root in units of `2^-512`. -/
noncomputable def coord (f i : Fin 4) : ℝ := Classical.choose (exists_coord f i)

theorem coord_spec (f i : Fin 4) :
    coord f i ∈ Set.Icc (rootLo f i : ℝ) (rootLo f i + 1 : ℝ) ∧
    quart (S : ℝ) R (oddPar f) (coord f i) = 0 := Classical.choose_spec (exists_coord f i)

theorem coord_injective (f : Fin 4) : Function.Injective (coord f) := by
  apply StrictMono.injective
  intro i j hij
  have h : (rootLo f i : ℝ) + 1 < (rootLo f j : ℝ) := by
    exact_mod_cast disjoint_intervals f i j hij
  exact (coord_spec f i).1.2.trans_lt (h.trans_le (coord_spec f j).1.1)

noncomputable def upper (f i : Fin 4) : ℂ :=
  let n := coord f i
  ⟨(den - n) / den, Real.sqrt (n*(2*den-n)) / den⟩

theorem den_pos : 0 < (den : ℝ) := by
  exact_mod_cast (show 0 < den by decide +kernel)

private theorem radicand_nonneg (f i : Fin 4) : 0 ≤ coord f i * (2*(den : ℝ)-coord f i) := by
  have hl : (0 : ℝ) ≤ rootLo f i := by exact_mod_cast (int_boxes f i).1
  have hu : (rootLo f i : ℝ) + 1 ≤ 2*den := by exact_mod_cast (int_boxes f i).2.1
  exact mul_nonneg (hl.trans (coord_spec f i).1.1) (sub_nonneg.mpr ((coord_spec f i).1.2.trans hu))

theorem upper_normSq (f i : Fin 4) : Complex.normSq (upper f i) = 1 := by
  simp only [upper, Complex.normSq_apply]
  field_simp [den_pos.ne']
  rw [mul_comm (den : ℝ) 2, Real.sq_sqrt (radicand_nonneg f i)]
  ring

private theorem gain_pos : 0 < (gain : ℝ) := by
  exact_mod_cast (show 0 < gain by decide +kernel)

private theorem scaled_error {x v : ℝ} (hl : (v-1)*gain ≤ x) (hr : x ≤ (v+1)*gain) :
    |x / den * 2^600 - v| ≤ 1 := by
  have hg : (den : ℝ) = gain * (2 : ℝ)^600 := by
    have h : den = gain*2^600 := by decide +kernel
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z : ℝ)) h
  have hx : x / den * 2^600 = x / gain := by rw [hg]; field_simp
  rw [hx, abs_le]
  constructor
  · linarith only [(le_div_iff₀ gain_pos).2 hl]
  · linarith only [(div_le_iff₀ gain_pos).2 hr]

theorem upper_bounds (f i : Fin 4) :
    |(upper f i).re * 2^600 - (urNum f (i.castAdd 4) : ℝ)| ≤ 1 ∧
    |(upper f i).im * 2^600 - (uiNum f (i.castAdd 4) : ℝ)| ≤ 1 := by
  let l : ℝ := rootLo f i
  let v : ℝ := uiNum f (i.castAdd 4)
  let r : ℝ := urNum f (i.castAdd 4)
  let n := coord f i
  have h : 0 ≤ l ∧ l+1 ≤ 2*(den : ℝ) ∧ (r-1)*gain ≤ den-(l+1) ∧
      den-l ≤ (r+1)*gain ∧ 1 ≤ v ∧ ((v-1)*gain)^2 ≤ l*(2*den-(l+1)) ∧
      (l+1)*(2*den-l) ≤ ((v+1)*gain)^2 := by
    dsimp [l, v, r]
    exact_mod_cast (int_boxes f i)
  rcases h with ⟨hl0, hhi, hr0, hr1, hv0, hv1, hv2⟩
  obtain ⟨hl, hu⟩ : l ≤ n ∧ n ≤ l+1 := (coord_spec f i).1
  have hn : 0 ≤ n := hl0.trans hl
  have hd : 0 ≤ 2*(den : ℝ)-(l+1) := sub_nonneg.mpr hhi
  have hrad : 0 ≤ n*(2*(den : ℝ)-n) := radicand_nonneg f i
  constructor
  · apply scaled_error
    · exact hr0.trans (sub_le_sub_left hu _)
    · exact (sub_le_sub_left hl _).trans hr1
  · apply scaled_error
    · apply (Real.le_sqrt (mul_nonneg (sub_nonneg.mpr hv0) gain_pos.le) hrad).mpr
      exact hv1.trans (mul_le_mul hl (sub_le_sub_left hu _) hd hn)
    · apply Real.sqrt_le_iff.mpr
      refine ⟨mul_nonneg (by linarith only [hv0]) gain_pos.le, ?_⟩
      exact (mul_le_mul hu (sub_le_sub_left hl _) (sub_nonneg.mpr (hu.trans hhi))
        (hn.trans hu)).trans hv2

end SymbolCert
end E97
