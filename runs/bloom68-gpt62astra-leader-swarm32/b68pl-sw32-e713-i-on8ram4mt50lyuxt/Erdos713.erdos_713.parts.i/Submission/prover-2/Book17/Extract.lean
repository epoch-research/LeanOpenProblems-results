import Submission.Book17.Balls
/-! # Extraction of uniform Hamming balls from the book moment estimates -/
noncomputable section
open Finset
open scoped BigOperators
namespace Erdos713.BookStability
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ball using raw (not normalized) Hamming distance. -/
def hamBall (s : V → Finset V) (i : V) (r : ℝ) : Finset V := univ.filter fun z => ham s i z ≤ r
/-- Vertices whose degrees differ from `D` by more than `e*D`. -/
def degBad (s : V → Finset V) (D e : ℝ) : Finset V := univ.filter fun z => e*D < |drow s z-D|
/-- Codegree mass of specified bad partners at root `i`. -/
def hit (s p : V → Finset V) (B : Finset V) (i : V) : ℝ := ∑ z ∈ p i ∩ B, cod s i z

private lemma def_nonneg (s p : V → Finset V) (i : V) : 0 ≤ partDef s p i :=
  sum_nonneg (fun z _ => mul_nonneg (cod_nonneg _ _ _) (sub_nonneg.mpr (cod_le _ _ _)))
private lemma dev_nonneg (s : V → Finset V) (w : V → V → ℝ) (i : V) : 0 ≤ rowDev s w i :=
  sum_nonneg (fun z _ => abs_nonneg _)
private lemma hit_nonneg (s p : V → Finset V) (B : Finset V) (i : V) : 0 ≤ hit s p B i :=
  sum_nonneg fun z _ => cod_nonneg _ _ _
private lemma hitsum (s p : V → Finset V) (hp : IsSymmRow p) (B : Finset V) :
    ∑ i, hit s p B i = ∑ z ∈ B, partM s p z := by
  calc
    _ = ∑ z ∈ B, ∑ i ∈ p z, cod s i z := sum_comm' (fun i z => by simp [hp i z])
    _ = _ := by simp only [partM]; apply sum_congr rfl; intro z _; apply sum_congr rfl; intro i _; apply cod_comm

private lemma markov {g : V → ℝ} (hg : ∀ i, 0 ≤ g i) (k : ℝ) :
    (((univ.filter (fun i => k < g i)).card : ℝ) * k) ≤ ∑ i, g i := by
  calc
    _ = ∑ _i ∈ univ.filter (fun i => k < g i), k := by simp
    _ ≤ ∑ i ∈ univ.filter (fun i => k < g i), g i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hg i

private lemma degfew (s : V → Finset V) (D e : ℝ) (hD : 0 < D) (he : 0 < e) (he' : e ≤ 1)
    (hdeg : (∑ i, (drow s i-D)^2) ≤ e^6*(Fintype.card V : ℝ)*D^2) :
    ((degBad s D e).card : ℝ) ≤ e^4*(Fintype.card V : ℝ) ∧
    (∑ i ∈ degBad s D e, drow s i) ≤ 2*e^4*(Fintype.card V : ℝ)*D := by
  let B := degBad s D e
  have hB (i) (hi : i∈B) : e*D ≤ |drow s i-D| := (mem_filter.mp (show i ∈ univ.filter _ from hi)).2.le
  have hle : (∑ i ∈ B,(drow s i-D)^2) ≤ ∑ i, (drow s i-D)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  constructor
  · apply le_of_mul_le_mul_left (a:=(e*D)^2) _ (by positivity)
    have h := sum_le_sum (s:=B) (f:=fun _ => (e*D)^2) (g:=fun i => (drow s i-D)^2) (fun i hi => (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr (hB i hi) |>.trans <| (sq_abs _).le)
    simp only [sum_const,nsmul_eq_mul] at h
    change (e*D)^2 * B.card ≤ _
    nlinarith only [h, hle, hdeg]
  · apply le_of_mul_le_mul_left (a:=(e*D)^2) _ (by positivity)
    have h := sum_le_sum (s:=B) (f:=fun i => (e*D)^2*drow s i) (g:=fun i => (2*D)*(drow s i-D)^2) (fun i hi => by
      have ha := abs_nonneg (drow s i-D)
      have hl := hB i hi
      have hb := (sq_le_sq₀ (show 0≤e*D by positivity) ha).mpr hl
      have hc := mul_le_mul_of_nonneg_left hl ha
      rw [sq_abs] at hb
      rw [←sq, sq_abs] at hc
      have h1 := mul_le_mul_of_nonneg_left hc (show 0 ≤ e*D by positivity)
      have heD : e*D ≤ D := by nlinarith only [mul_le_mul_of_nonneg_right he' hD.le]
      nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self (drow s i-D)) (sq_nonneg (e*D)), mul_le_mul_of_nonneg_left hb hD.le, h1, mul_le_mul_of_nonneg_right heD (sq_nonneg (drow s i-D))])
    simp only [← mul_sum] at h
    change (e*D)^2 * (∑ i ∈ B, drow s i) ≤ _
    nlinarith only [h, mul_le_mul_of_nonneg_left (hle.trans hdeg) (show 0≤2*D by positivity)]

private lemma ball_local (s p : V → Finset V) (hs : IsSymmRow s) (i : V) (b D e : ℝ)
    (hb : 0 < b) (hD : 0 < D) (he : 0 < e) (he' : e ≤ 1/100)
    (hin : ∀ z, D/2 ≤ cod s i z → z ∈ p i)
    (hd : |drow s i-D| ≤ e*D) (hr : rowDev s (wingW s p b) i ≤ e*D)
    (hδ : partDef s p i ≤ e^2*b*D^2) (hhit : hit s p (degBad s D e) i ≤ e*b*D) :
    (1-4*e)*b ≤ ((hamBall s i (4*e*D)).card:ℝ) ∧ ((hamBall s i (8*e*D)).card:ℝ) ≤ (1+10*e)*b := by
  classical
  let B := degBad s D e
  let d := drow s i
  let m := partM s p i
  let small := hamBall s i (4*e*D)
  let large := hamBall s i (8*e*D)
  have heD := mul_le_mul_of_nonneg_right he' hD.le
  have hpd : 0 < d := by change 0 < drow s i; linarith [(abs_le.mp hd).1]
  have hdc : D - e*D ≤ d := by linarith [(abs_le.mp hd).1]
  have hdhi : d ≤ D+e*D := by linarith [(abs_le.mp hd).2]
  have hM := (row_error s p hs b hb i).trans (mul_le_mul_of_nonneg_left hr hb.le)
  change |m - b*d| ≤ b*(e*D) at hM
  obtain ⟨hmlo,hmhi⟩ := abs_le.mp hM
  constructor
  · have hpt (z) : cod s i z ≤ (if z∈B then cod s i z else 0) +
        cod s i z * (d-cod s i z)/(e*D) + (if z∈small then d else 0) := by
      have hz := cod_nonneg s i z
      have hd' : cod s i z ≤ d := cod_le _ _ _
      have hδ₀ : 0 ≤ cod s i z *(d-cod s i z)/(e*D) := by positivity [sub_nonneg.mpr hd']
      by_cases hzb : z∈B
      · simp only [if_pos hzb]; split_ifs <;> linarith
      simp only [if_neg hzb,zero_add]
      by_cases hzs : z∈small
      · rw [if_pos hzs]; linarith
      rw [if_neg hzs, add_zero]
      have hwz : |drow s z-D| ≤ e*D := by simpa [B,degBad] using hzb
      have dhfar : 4*e*D < ham s i z := by simpa [small,hamBall] using hzs
      rw [ham_eq] at dhfar
      apply (le_div_iff₀ (by positivity)).mpr
      apply mul_le_mul_of_nonneg_left _ hz
      change _ ≤ drow s i - cod s i z
      linarith [(abs_le.mp hd).1, (abs_le.mp hwz).2]
    have hh := sum_le_sum (s:=p i) (fun z _ => hpt z)
    simp only [sum_add_distrib, ← sum_div, sum_ite_irrel, ← sum_filter, sum_const, nsmul_eq_mul] at hh
    have hBident : (p i).filter (fun z => z∈B) = p i ∩ B := by ext; simp
    have hsident : (p i).filter (fun z => z∈small) = p i ∩ small := by ext; simp
    rw [hBident,hsident] at hh
    change m ≤ hit s p B i + partDef s p i / (e*D) + ((p i ∩ small).card:ℝ)*d at hh
    have hdef : partDef s p i / (e*D) ≤ e*b*D := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hδ])
    have hcs : ((p i ∩ small).card:ℝ) ≤ small.card := by exact_mod_cast card_le_card (show p i ∩ small ⊆ small from inter_subset_right)
    apply le_of_mul_le_mul_right (a:=d) _ hpd
    have he4 : (3:ℝ)*D ≤ 4*d := by linarith
    nlinarith only [hmlo, hhit, hdef, hh, mul_le_mul_of_nonneg_right hcs hpd.le, mul_le_mul_of_nonneg_right he4 (mul_nonneg he.le hb.le)]
  · have hClose (z) (hz : z∈large) : d-8*e*D ≤ cod s i z := by
      have hhz : ham s i z ≤ 8*e*D := (mem_filter.mp hz).2
      rw [ham_eq] at hhz
      have hzc := cod_le s z i
      rw [cod_comm s z i] at hzc
      linarith
    have hSub : large ⊆ p i := fun z hz => hin z (by linarith [hClose z hz])
    have hmass := sum_le_sum (s:=large) (fun z hz => hClose z hz)
    simp only [sum_const,nsmul_eq_mul] at hmass
    have hm2 : (∑ z ∈ large, cod s i z) ≤ m := sum_le_sum_of_subset_of_nonneg hSub fun z _ _ => cod_nonneg s i z
    apply le_of_mul_le_mul_right (a:=d-8*e*D) _ (by linarith)
    have hfac : 9*D ≤ 10*(d-8*e*D) := by linarith
    nlinarith only [hmass, hm2, hmhi, mul_le_mul_of_nonneg_left hfac (mul_nonneg he.le hb.le)]

/-- Most vertices lie in Hamming balls with the prescribed small/large radius bounds.
Bad degrees and the codegree mass of bad partners are accounted for separately. -/
theorem balls_of_defect (s p : V → Finset V) (hs : IsSymmRow s) (hp : IsSymmRow p)
    (b D e : ℝ) (hb : 0 < b) (hD : 0 < D) (he : 0 < e) (he' : e ≤ 1/100)
    (hin : ∀ i z, D/2 ≤ cod s i z → z∈p i)
    (hw : ∀ i, ∀ x∈s i, wingW s p b i x ≤ 4)
    (hdeg : (∑ i, (drow s i-D)^2) ≤ e^6*(Fintype.card V : ℝ)*D^2)
    (hrow : (∑ i, rowDev s (wingW s p b) i) ≤ 2*e^4*(Fintype.card V : ℝ)*D)
    (hdef : (∑ i, partDef s p i) ≤ 13*e^4*b*(Fintype.card V : ℝ)*D^2) :
    ∃ U : Finset V, ((univ \ U).card : ℝ) ≤ e*(Fintype.card V:ℝ) ∧
      ∀ i ∈ U, |drow s i-D| ≤ e*D ∧ (1-4*e)*b ≤ ((hamBall s i (4*e*D)).card:ℝ) ∧
         ((hamBall s i (8*e*D)).card:ℝ) ≤ (1+10*e)*b := by
  classical
  let B := degBad s D e
  let W := univ.filter fun i => e*D < rowDev s (wingW s p b) i
  let A := univ.filter fun i => e^2*b*D^2 < partDef s p i
  let Z := univ.filter fun i => e*b*D < hit s p B i
  let n : ℝ := Fintype.card V
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have h1 : e ≤ 1 := by linarith
  obtain ⟨hB1, hB2⟩ := degfew s D e hD he h1 hdeg
  change (B.card : ℝ) ≤ e^4*n at hB1
  change (∑ i ∈ B, drow s i) ≤ 2*e^4*n*D at hB2
  change _ ≤ 2*e^4*n*D at hrow
  change _ ≤ 13*e^4*b*n*D^2 at hdef
  have hW : (W.card : ℝ) ≤ 2*e^3*n := by
    have hm := (markov (dev_nonneg s (wingW s p b)) (e*D)).trans hrow
    change (W.card : ℝ)*(e*D) ≤ _ at hm
    apply le_of_mul_le_mul_right (a:=e*D) _ (by positivity)
    nlinarith only [hm]
  have hA : (A.card : ℝ) ≤ 13*e^2*n := by
    have hm := (markov (def_nonneg s p) (e^2*b*D^2)).trans hdef
    change (A.card : ℝ)*(e^2*b*D^2) ≤ _ at hm
    apply le_of_mul_le_mul_right (a:=e^2*b*D^2) _ (by positivity)
    nlinarith only [hm]
  have hpM (i) : partM s p i ≤ 4*b*drow s i := by
    rw [partM_wing s p hs b hb]
    have hh := sum_le_sum (fun x (hx:x∈s i) => hw i x hx)
    simp only [sum_const, nsmul_eq_mul] at hh
    dsimp [drow]
    nlinarith only [mul_le_mul_of_nonneg_left hh hb.le]
  have hHit : (∑ i, hit s p B i) ≤ 8*e^4*b*n*D := by
    rw [hitsum s p hp B]
    have hh := sum_le_sum (s:=B) (fun i _ => hpM i)
    rw [←mul_sum] at hh
    nlinarith only [hh, mul_le_mul_of_nonneg_left hB2 (show 0 ≤ 4*b by positivity)]
  have hZ : (Z.card : ℝ) ≤ 8*e^3*n := by
    have hm := (markov (hit_nonneg s p B) (e*b*D)).trans hHit
    change (Z.card:ℝ)*(e*b*D) ≤ _ at hm
    apply le_of_mul_le_mul_right (a:=e*b*D) _ (by positivity)
    nlinarith only [hm]
  let X := B ∪ W ∪ A ∪ Z
  have hX : (X.card : ℝ) ≤ (B.card:ℝ)+W.card+A.card+Z.card := by
    exact_mod_cast (show X.card ≤ B.card+W.card+A.card+Z.card by
      dsimp [X]; have h2 := card_union_le B W; have h3 := card_union_le (B∪W) A; have h4 := card_union_le (B∪W∪A) Z; omega)
  refine ⟨univ \ X, ?_, ?_⟩
  · have hdiff : univ \ (univ \ X) = X := by ext v; simp
    rw [hdiff]
    have h4 : e^4 ≤ e^2 := pow_le_pow_of_le_one he.le h1 (by norm_num)
    have h3 : e^3 ≤ e^2 := pow_le_pow_of_le_one he.le h1 (by norm_num)
    have h24 : 24 * e^2 ≤ e := by nlinarith only [mul_le_mul_of_nonneg_right he' he.le, he.le]
    change (X.card:ℝ) ≤ e*n
    nlinarith only [hX, hB1, hW, hA, hZ, mul_le_mul_of_nonneg_right h4 hn, mul_le_mul_of_nonneg_right h3 hn, mul_le_mul_of_nonneg_right h24 hn]
  · intro i hi
    have h₀ := (mem_sdiff.mp hi).2
    simp only [X, mem_union, not_or] at h₀
    have hd : |drow s i-D| ≤ e*D := by simpa [B,degBad] using h₀.1.1.1
    have hr : rowDev s (wingW s p b) i ≤ e*D := by simpa [W] using h₀.1.1.2
    have hd' : partDef s p i ≤ e^2*b*D^2 := by simpa [A] using h₀.1.2
    have hh : hit s p B i ≤ e*b*D := by simpa [Z] using h₀.2
    exact ⟨hd, ball_local s p hs i b D e hb hD he he' (hin i) hd hr hd' hh⟩

/-- Uniform closed-wing stability theorem ready for use on a book-free host. The error `a^2`
suppresses the absolute local wing exceptions (the latter only cost `a^2*n^2`, not
`a^2*b*n^2`). For every fixed target resolution `e`, the hypotheses on `a` are independent
of the clone multiplicity `b`. -/
theorem twin_estimate (s p : V → Finset V) (hs : IsSymmRow s) (hp : IsSymmRow p)
    (b D e a : ℝ) (hb : 1 ≤ b) (hD : 0 < D) (hDD : D^2 = b*(Fintype.card V:ℝ))
    (he : 0 < e) (he' : e ≤ 1/100) (ha : 0 < a) (ha' : a ≤ e^8/20000)
    (hself : ∀ i, i∈p i) (hin : ∀ i z, D/2 ≤ cod s i z → z∈p i)
    (hw : ∀ i, ∀ x∈s i, wingW s p b i x ≤ 4)
    (hlo : (1-a^2)*(Fintype.card V : ℝ)*D ≤ mass s) (hhi : mass s ≤ (1+a^2)*(Fintype.card V : ℝ)*D)
    (hws : total s (wingW s p b) ≤ (1+a^2)*(Fintype.card V : ℝ)*D)
    (hbad : total s (badW s p) ≤ a^2*(Fintype.card V : ℝ)^2) :
    (∑ i, (drow s i-D)^2) ≤ e^8*(Fintype.card V:ℝ)*D^2 ∧
    ∃ U : Finset V, ((univ \ U).card:ℝ) ≤ e*(Fintype.card V:ℝ) ∧
      ∀ i ∈ U, |drow s i-D| ≤ e*D ∧ (1-4*e)*b ≤ ((hamBall s i (4*e*D)).card:ℝ) ∧
         ((hamBall s i (8*e*D)).card:ℝ) ≤ (1+10*e)*b := by
  classical
  let n : ℝ := Fintype.card V
  let w := wingW s p b
  let t := e^4
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hb' : 0 < b := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have he1 : e ≤ 1 := by linarith
  have heOne : e^8 ≤ 1 := pow_le_one₀ he.le he1
  have ha1 : a ≤ 1 := by linarith
  have htlt : t ≤ 1/10 := by
    have h : e^4 ≤ e^1 := pow_le_pow_of_le_one he.le he1 (by norm_num)
    dsimp [t]; rw [pow_one] at h; linarith
  have hw' : ∀ i, ∀ x∈s i, 0 < w i x ∧ w i x ≤ 4 := by
    intro i x hx; refine ⟨?_,hw i x hx⟩
    apply div_pos _ hb'
    exact_mod_cast card_pos.mpr ⟨i, mem_inter.mpr ⟨(hs i x).mp hx,hself i⟩⟩
  have hrec : total s (fun i x => drow s i / w i x) ≤ (1+a^2)*n*D^2 := by
    apply (reciproc_wing s p hs b hb' hself).trans
    change b*(n^2+total s (badW s p)) ≤ (1+a^2)*n*D^2
    change D^2 = b*n at hDD
    change total s _ ≤ a^2*n^2 at hbad
    nlinarith only [mul_le_mul_of_nonneg_left hbad hb'.le, congrArg (fun x:ℝ => (1+a^2)*n*x) hDD]
  obtain ⟨hE, hV, hW⟩ := numeric_bounds s w D a hD ha ha1 hw' hlo hhi hws hrec
  have hsmall : a^2 ≤ a := by nlinarith only [mul_le_mul_of_nonneg_right ha1 ha.le]
  have ht2 : t^2 = e^8 := by dsimp [t]; ring
  have hVs : (∑ i, (drow s i-D)^2) ≤ e^8*n*D^2 := hV.trans <| by gcongr ?_ * _ * _; linarith
  have he8 : e^8 ≤ t := pow_le_pow_of_le_one he.le he1 (by norm_num)
  have ha4 : a^2 ≤ t := by linarith
  have hmk : (1-t)*n*D ≤ mass s := le_trans (by gcongr : _ ≤ (1-a^2)*n*D) hlo
  have hmu : mass s ≤ (1+t)*n*D := hhi.trans <| by gcongr
  have hVt : (∑ i, (drow s i-D)^2) ≤ t^2*n*D^2 := ht2.symm ▸ hVs
  have hEt : total s (fun i x => (w i x-1)^2) ≤ t^2*n*D := hE.trans <| by gcongr ?_*_*_; rw [ht2]; linarith
  have hWt : total s (fun i x => drow s i*(w i x-1)^2) ≤ t^2*n*D^2 := hW.trans <| by gcongr ?_*_*_; rw [ht2]; linarith
  have hBt : total s (badW s p) ≤ t*n*D^2 := hbad.trans <| by
    change a^2 * n^2 ≤ _
    rw [show D^2 = b*n from hDD]
    have hh : a^2 ≤ t*b := ha4.trans <| by nlinarith [mul_le_mul_of_nonneg_left hb ht.le]
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg n)]
  obtain ⟨hr,hδ⟩ := row_bounds s p hs b D t hb' hD hDD ht htlt hmk hmu hVt hEt hWt hBt
  refine ⟨hVs, balls_of_defect s p hs hp b D e hb' hD he he' hin hw (hVs.trans ?_) hr hδ⟩
  gcongr ?_*_*_
  exact pow_le_pow_of_le_one he.le he1 (by norm_num)

end Erdos713.BookStability
