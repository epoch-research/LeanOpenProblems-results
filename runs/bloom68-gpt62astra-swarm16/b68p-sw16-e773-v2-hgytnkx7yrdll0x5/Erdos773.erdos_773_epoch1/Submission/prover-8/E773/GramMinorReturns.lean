import Submission.E773.GramDefs

/-! A finite, anisotropic inverse lemma for dense sets of near-integer returns.
The short gap gives a candidate slope. An integral determinant is bounded on
all returns; the extreme points of one popular determinant fibre give the full
`1/(U V)` precision. This also works when the determinant bound exceeds one. -/
noncomputable section
set_option exponentiation.threshold 512
namespace E773.Gram.Minor
open Finset

private theorem close_pair {U K : ℕ} {S : Finset ℤ} (hK : 0 < K)
    (hs : S ⊆ intBox (2*U)) (hden : U ≤ K*S.card) (hU : 16*K ≤ U) :
    ∃ i ∈ S, ∃ j ∈ S, i < j ∧ j-i ≤ (16*K:ℕ) := by
  let B := 16*K
  let f (i : ℤ) := (i+(2*U:ℕ)).toNat / B
  have hB : 0 < B := by dsimp [B]; positivity
  have hnum : (range (4*U/B+1)).card < S.card := by
    rw [card_range]; by_contra! hh
    have h₁ := Nat.mul_le_mul_left K hh
    have h₂ := Nat.div_mul_le_self (4*U) B
    change 4*U/B*B ≤ 4*U at h₂
    dsimp only [B] at h₁ h₂
    nlinarith only [h₁,h₂,hden,hU,hK]
  have hf (i : ℤ) (hi : i ∈ S) : f i ∈ range (4*U/B+1) := by
    have hh := mem_Icc.mp (hs hi); simp only [Nat.cast_mul, Nat.cast_ofNat] at hh
    apply mem_range.mpr; apply Nat.lt_succ_of_le; apply Nat.div_le_div_right
    omega
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hnum hf
  have aux (i j : ℤ) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) (he : f i = f j) :
      ∃ i ∈ S, ∃ j ∈ S, i < j ∧ j-i ≤ (16*K:ℕ) := by
    have ha := mem_Icc.mp (hs hi); have hb := mem_Icc.mp (hs hj)
    have h₁ := Nat.div_mul_le_self (i+(2*U:ℕ)).toNat B
    have h₂ := Nat.lt_div_mul_add (a := (j+(2*U:ℕ)).toNat) hB
    change f i * B ≤ _ at h₁; change _ < f j * B + B at h₂
    rw [← he] at h₂; refine ⟨i,hi,j,hj,hij,?_⟩
    dsimp only [B] at h₁ h₂
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux x y hx hy h hxy
  · exact aux y x hy hx h hxy.symm

/-- A fibre of an integer label bounded by `M` retains `1/(2*M+1)` of the points. -/
private theorem popular {S : Finset ℤ} (M : ℕ) (f : ℤ → ℤ) (hf : ∀ x ∈ S, f x ∈ intBox M) :
    ∃ k : ℤ, S.card ≤ (2*M+1)*(S.filter (fun x => f x = k)).card := by
  let T := intBox M
  have hcard : T.card = 2*M+1 := by simp only [T,intBox,Int.card_Icc]; omega
  have hT : T.Nonempty := card_pos.mp (by rw [hcard]; omega)
  have ht : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr hT
  obtain ⟨k,_,hk⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s:=S) (t:=T)
    (b:=(S.card:ℝ)/T.card) hf hT (by rw [nsmul_eq_mul]; field_simp; exact le_rfl)
  refine ⟨k,?_⟩
  have hh := (div_le_iff₀ ht).mp hk
  rw [mul_comm,hcard] at hh
  exact_mod_cast hh

/-- From `U/K` near-integer returns in `[-2U,2U]`, each of accuracy `K/V`,
recover a slope of denominator at most `16K` and accuracy `68K³/(UV)`.
The integer witnesses need not even be nearest integers. -/
theorem dense_return_slope {U V K : ℕ} {θ : ℝ} {S : Finset ℤ} (z : ℤ → ℤ)
    (hK : 0 < K) (hUV : U ≤ V) (hU : 128*K^2 ≤ U)
    (hs : S ⊆ intBox (2*U)) (hden : U ≤ K*S.card)
    (hret : ∀ x ∈ S, |θ*(x:ℝ)-(z x:ℝ)| *(V:ℝ) ≤ K) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 16*K ∧ ∃ p : ℤ, |θ-p/(d:ℝ)| *(U:ℝ)*(V:ℝ) ≤ 68*(K:ℝ)^3 := by
  have hKK : K ≤ K^2 := by simpa only [pow_one] using (pow_le_pow_right' hK (by decide : 1 ≤ 2))
  have hu : 16*K ≤ U := by omega
  have hv : (0:ℝ) < V := by exact_mod_cast (by omega : 0 < V)
  have hur : (U:ℝ) ≤ V := by exact_mod_cast hUV
  obtain ⟨i,hi,j,hj,hij,hB⟩ := close_pair hK hs hden hu
  let d := (j-i).toNat
  let p := z j - z i
  have hdint : (d:ℤ) = j-i := Int.toNat_of_nonneg (by omega)
  have hdr : (d:ℝ) = (j:ℝ)-i := by exact_mod_cast hdint
  have hdp : 0 < d := by omega
  have hdp' : (0:ℝ) < d := by exact_mod_cast hdp
  have hdu : (d:ℝ) ≤ U := by exact_mod_cast (by omega : d ≤ U)
  have hdB : d ≤ 16*K := by omega
  let E (x : ℤ) := θ*(x:ℝ)-(z x:ℝ)
  have hshort : |(d:ℝ)*θ-p| *V ≤ 2*K := by
    have he : (d:ℝ)*θ-p = E j - E i := by dsimp [p,E]; rw [hdr]; push_cast; ring
    rw [he]; apply (mul_le_mul_of_nonneg_right (abs_sub _ _) hv.le).trans
    dsimp only [E]; nlinarith only [hret i hi, hret j hj]
  let J (x : ℤ) := (d:ℤ)*z x-p*x
  have hJ (x : ℤ) (hx : x ∈ S) : J x ∈ intBox (8*K) := by
    have hxle : |x| ≤ (2*U:ℕ) := abs_le.mpr (mem_Icc.mp (hs hx))
    have hxr : |(x:ℝ)| ≤ 2*(U:ℝ) := by exact_mod_cast hxle
    have he : (J x:ℝ) = ((d:ℝ)*θ-p)*(x:ℝ)-(d:ℝ)*E x := by dsimp [E,J]; push_cast; ring
    have hmag : |(J x:ℝ)| * V ≤ (8*(K:ℝ))*V := by
      rw [he]; apply (mul_le_mul_of_nonneg_right (abs_sub _ _) hv.le).trans
      rw [abs_mul,abs_mul,abs_of_pos hdp']
      have h₁ := mul_le_mul hshort hxr (abs_nonneg _) (by positivity : (0:ℝ) ≤ 2*K)
      have h₂ := mul_le_mul (hret x hx) hdu hdp'.le (Nat.cast_nonneg K)
      dsimp only [E]; nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left hur (by positivity : (0:ℝ) ≤ 5*K),
        mul_nonneg (Nat.cast_nonneg' K) hv.le]
    have hmag' : |(J x:ℝ)| ≤ 8*(K:ℝ) := le_of_mul_le_mul_right hmag hv
    have hz : |J x| ≤ (8*K:ℕ) := by exact_mod_cast hmag'
    exact mem_Icc.mpr (abs_le.mp hz)
  obtain ⟨k,hF⟩ := popular (8*K) J hJ
  let F := S.filter (fun x => J x = k)
  have hsize : U ≤ 17*K^2*F.card := by
    have ht : 2*(8*K)+1 ≤ 17*K := by omega
    exact hden.trans ((Nat.mul_le_mul_left K (hF.trans (Nat.mul_le_mul_right _ ht))).trans_eq (by dsimp [F]; ring))
  have hK2 : 0 < K^2 := pow_pos hK _
  have htwo : 2 ≤ F.card := by
    by_contra! hsmall
    have hh := Nat.mul_le_mul_left (17*K^2) (show F.card ≤ 1 by omega)
    nlinarith only [hsize,hU,hh,hK2]
  have hn : F.Nonempty := card_pos.mp (by omega)
  let a := F.min' hn
  let b := F.max' hn
  have ha := mem_filter.mp (show a ∈ F from F.min'_mem hn)
  have hb := mem_filter.mp (show b ∈ F from F.max'_mem hn)
  have hspan : F.card ≤ (Icc a b).card := card_le_card (fun x hx =>
    mem_Icc.mpr ⟨F.min'_le _ hx,F.le_max' _ hx⟩)
  rw [Int.card_Icc] at hspan
  have hba : a < b := by omega
  have hFint : (F.card:ℤ) ≤ 2*(b-a) := by omega
  have hFr : (F.card:ℝ) ≤ 2*((b:ℝ)-a) := by exact_mod_cast hFint
  have hspan' : (U:ℝ) ≤ 34*(K:ℝ)^2*((b:ℝ)-a) := by
    have h₁ : (U:ℝ) ≤ 17*(K:ℝ)^2*F.card := by exact_mod_cast hsize
    nlinarith only [h₁,mul_le_mul_of_nonneg_left hFr (by positivity : 0 ≤ 17*(K:ℝ)^2)]
  have hid : (d:ℤ)*z b - p*b = (d:ℤ)*z a - p*a := hb.2.trans ha.2.symm
  have hid' : (d:ℝ)*(z b:ℝ)-(p:ℝ)*b = (d:ℝ)*(z a:ℝ)-(p:ℝ)*a := by exact_mod_cast hid
  have he : (θ-p/(d:ℝ))*((b:ℝ)-a) = E b - E a := by
    dsimp [E]; field_simp [hdp'.ne']; linear_combination hid'
  have hgap : |θ-p/(d:ℝ)| *((b:ℝ)-a)*V ≤ 2*K := by
    rw [← abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast hba.le)), ← abs_mul, he]
    apply (mul_le_mul_of_nonneg_right (abs_sub _ _) hv.le).trans
    dsimp only [E]; nlinarith only [hret a ha.1,hret b hb.1]
  refine ⟨d,hdp,hdB,p,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hspan' (mul_nonneg (abs_nonneg (θ-p/(d:ℝ))) hv.le),
    mul_le_mul_of_nonneg_left hgap (by positivity : (0:ℝ) ≤ 34*K^2)]

/-- The anisotropic inverse in the normalization `U=Y⁹⁹`, `V=Y¹⁰¹`,
`UV=N²`.  Short boxes are covered by rounding to an integer. -/
theorem maj_of_returns {Y q K : ℕ} {t : ℝ} {S : Finset ℤ}
    (hY : 0 < Y) (hq : 0 < q) (hqK : q ≤ K) (hs : S ⊆ paramBox Y)
    (hden : longU Y ≤ K*S.card)
    (hret : ∀ x ∈ S, |(q:ℝ)*t*(x:ℝ) - (round ((q:ℝ)*t*(x:ℝ)):ℝ)| * ((rootN Y*Y:ℕ):ℝ) ≤ K) :
    Maj Y ((128*K^2)^3) 2 t := by
  let U := longU Y
  let V := rootN Y*Y
  have hK : 0 < K := hq.trans_le hqK
  have hUV : U ≤ V := by
    change Y^99 ≤ Y^100*Y
    rw [← pow_succ]; exact Nat.pow_le_pow_right hY (by decide)
  have hN : U*V = (rootN Y)^2 := by dsimp only [U,V]; rw [show rootN Y=longU Y*Y from rfl]; ring
  have hNr : (rootN Y:ℝ)^2 = (U:ℝ)*(V:ℝ) := by exact_mod_cast hN.symm
  have hKK : K ≤ K^2 := Nat.le_self_pow (by decide) _
  by_cases hlarge : 128*K^2 ≤ U
  · obtain ⟨d,hd,hdK,p,hp⟩ := dense_return_slope (θ:=(q:ℝ)*t) (V:=V) (fun x => round ((q:ℝ)*t*(x:ℝ)))
      hK hUV hlarge hs hden hret
    have hdq : q*d ≤ (128*K^2)^3 := by
      apply (Nat.mul_le_mul hqK hdK).trans
      apply le_trans _ (Nat.le_self_pow (by decide : 3 ≠ 0) _)
      nlinarith only [Nat.zero_le (K^2)]
    have hn : 68*K^3 ≤ (128*K^2)^3 := calc
      _ ≤ (128*K)^3 := by nlinarith only [Nat.zero_le (K^3)]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hKK) _
    refine ⟨q*d,Nat.mul_pos hq hd,hdq,p,?_⟩
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq
    have hd0 : (0:ℝ) < d := by exact_mod_cast hd
    have heq : t - (p:ℝ)/((q*d:ℕ):ℝ) = ((q:ℝ)*t - (p:ℝ)/d)/q := by
      push_cast; field_simp
    rw [heq,abs_div,abs_of_pos hq0,hNr,← mul_assoc]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hq')
      (Nat.cast_nonneg U)) (Nat.cast_nonneg V)).trans
    exact hp.trans (by exact_mod_cast hn)
  · have hsmall : (rootN Y)^2 ≤ (128*K^2)^3 := calc
      _ ≤ U^3 := by
        change (Y^100)^2 ≤ (Y^99)^3; rw [← pow_mul,← pow_mul]; exact Nat.pow_le_pow_right hY (by decide)
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    have hcond : 0 < (128*K^2)^3 := by positivity
    refine ⟨1,by decide,hcond,round t,?_⟩
    simp only [Nat.cast_one,div_one]; calc
      _ ≤ 1*(rootN Y:ℝ)^2 := by
        gcongr; linarith only [abs_sub_round t]
      _ ≤ _ := by rw [one_mul]; exact_mod_cast hsmall

end E773.Gram.Minor
