import Submission.Valdiff

/-! # The logarithm of a reduced pair sum -/

namespace Erdos126

/-- Relative sum height. We use its triangle inequality but do not require vanishing on the diagonal. -/
noncomputable def hsum8 (x y : ℕ) := Real.log (((x+y : ℕ) : ℝ) / x.gcd y)

lemma hsum8_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : 0 < hsum8 x y := by
  apply Real.log_pos
  have hg := Nat.gcd_pos_of_pos_left y hx
  rw [one_lt_div (by exact_mod_cast hg : 0 < (x.gcd y : ℝ))]
  exact_mod_cast (show x.gcd y < x+y by have := Nat.gcd_le_left y hx; omega)

lemma hsum8_comm (x y : ℕ) : hsum8 x y = hsum8 y x := by
  simp [hsum8, Nat.gcd_comm y x, add_comm y x]

lemma hsum8_triangle {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) :
    hsum8 x z ≤ hsum8 x y + hsum8 y z := by
  have hg : x.gcd y * y.gcd z ∣ y * x.gcd z := by
    rw [← Nat.gcd_mul_left y x z]
    apply Nat.dvd_gcd
    · rw [mul_comm y x]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)
  have hgc := Nat.gcd_pos_of_pos_left z hx
  have hxy := Nat.gcd_pos_of_pos_left y hx
  have hyz := Nat.gcd_pos_of_pos_left z hy
  have hgg := Nat.le_of_dvd (Nat.mul_pos hy hgc) hg
  have hm : (x+z)*y ≤ (x+y)*(y+z) := by nlinarith
  have h : (x+z)*(x.gcd y * y.gcd z) ≤ ((x+y)*(y+z))*x.gcd z := calc
    _ ≤ (x+z)*(y*x.gcd z) := Nat.mul_le_mul_left _ hgg
    _ = _ := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hm
  unfold hsum8
  rw [← Real.log_mul (by positivity) (by positivity), div_mul_div_comm]
  apply Real.log_le_log (by positivity)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast h

lemma hsum8_pivots {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) (hA : 2 ≤ A.card) :
    ∃ x ∈ A, ∃ y ∈ A, 0 < hsum8 x y ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → hsum8 a b ≤ hsum8 x y) ∧
      ∀ b ∈ A, ∃ a ∈ ({x, y} : Finset ℕ), a ≠ b ∧ hsum8 x y ≤ 2 * hsum8 a b := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hA
  have hn : A.offDiag.Nonempty := ⟨(u,v),Finset.mem_offDiag.mpr ⟨hu,hv,huv⟩⟩
  obtain ⟨⟨x,y⟩, he, hm⟩ := A.offDiag.exists_max_image (fun z => hsum8 z.1 z.2) hn
  obtain ⟨hx,hy,hxy⟩ := Finset.mem_offDiag.mp he
  have hp := hsum8_pos (hpos _ hx) (hpos _ hy)
  refine ⟨x,hx,y,hy,hp,fun a ha b hb hab => hm (a,b) (Finset.mem_offDiag.mpr ⟨ha,hb,hab⟩),?_⟩
  intro b hb
  by_cases hxb : x = b
  · subst b; refine ⟨y,by simp,hxy.symm,?_⟩; rw [hsum8_comm y x]; linarith
  by_cases hyb : y = b
  · subst b; exact ⟨x,by simp,hxy,by linarith⟩
  have h := hsum8_triangle (z := y) (hpos _ hx) (hpos _ hb)
  rw [hsum8_comm b y] at h
  rcases le_total (hsum8 x b) (hsum8 y b) with w|w
  · exact ⟨y,by simp,hyb,by linarith⟩
  · exact ⟨x,by simp,hxb,by linarith⟩

/-- Log-weight of the part of the `p`-valuation of `x+y` exceeding that of `2x`. -/
noncomputable def excess8 (p x y : ℕ) : ℝ :=
  (((x+y).factorization p - (2*x).factorization p : ℕ) : ℝ) * Real.log p

lemma excess8_le_hsum (p x y : ℕ) (hx : 0 < x) : excess8 p x y ≤ hsum8 x y := by
  let g := x.gcd y
  have hg := Nat.gcd_pos_of_pos_left y hx
  have hdiv : g ∣ x+y := dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have htwo : g ∣ 2*x := dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _
  have hfac := ((Nat.factorization_le_iff_dvd hg.ne' (by positivity : 2*x ≠ 0)).mpr htwo) p
  change g.factorization p ≤ (2*x).factorization p at hfac
  have hle : (x+y).factorization p - (2*x).factorization p ≤ ((x+y)/g).factorization p := by
    rw [Nat.factorization_div hdiv, Finsupp.tsub_apply]; omega
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle : (_:ℝ) ≤ _) (Real.log_natCast_nonneg p)
  refine h.trans ?_
  simpa only [Finset.sum_singleton, hsum8, Nat.cast_div_charZero hdiv] using sum_val_log_le ((x+y)/g) {p}

lemma sum_excess8 {x y : ℕ} {S : Finset ℕ} (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) (hs : (x+y).primeFactors ⊆ S) :
    hsum8 x y ≤ 2 * ∑ p ∈ S, excess8 p x y := by
  let z := x+y
  let g := x.gcd y
  let d := z.gcd (2*x)
  let q := z/d
  have hz : 0 < z := by dsimp [z]; omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hd : d ∣ z := Nat.gcd_dvd_left ..
  have hd' : d ∣ 2*x := Nat.gcd_dvd_right ..
  have hQ : q*d = z := Nat.div_mul_cancel hd
  have hdg : d ∣ 2*g := by
    have h := Nat.dvd_gcd (dvd_mul_of_dvd_right hd 2) hd'
    simpa [Nat.gcd_mul_left, g, z, Nat.add_comm y x, Nat.gcd_comm] using h
  have hdle := Nat.le_of_dvd (by omega : 0 < 2*g) hdg
  have hs' : d < z := by
    have h1 := Nat.gcd_le_left y hx
    have h2 := Nat.gcd_le_right x hy
    dsimp [g,z] at *; omega
  have hq : 2 ≤ q := by
    by_contra! h; have := Nat.mul_le_mul_right d (show q ≤ 1 by omega); omega
  have hbound : z ≤ q^2*g := calc
    _ = q*d := hQ.symm
    _ ≤ q*(2*g) := Nat.mul_le_mul_left _ hdle
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (q*g) hq]
  have hS : q.primeFactors ⊆ S := (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hz.ne').trans hs
  have hf (p : ℕ) : q.factorization p = z.factorization p - (2*x).factorization p := by
    dsimp [q,d]; rw [Nat.factorization_div hd, Nat.factorization_gcd hz.ne' (by positivity),
      Finsupp.tsub_apply, Finsupp.inf_apply]; omega
  have hR : (z:ℝ)/(g:ℝ) ≤ (q:ℝ)^2 := (div_le_iff₀ (by exact_mod_cast hg)).2 (by exact_mod_cast hbound)
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < (z:ℝ)/(g:ℝ)) hR
  rw [Real.log_pow, ← sum_val_log_eq hS] at hlog
  simp_rw [hf] at hlog
  exact_mod_cast hlog

lemma exists_p_excess8 {x y : ℕ} {S : Finset ℕ} (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) (hs : (x+y).primeFactors ⊆ S) :
    ∃ p ∈ S, hsum8 x y ≤ 2 * S.card * excess8 p x y := by
  have hn := (Nat.nonempty_primeFactors.mpr (show 1 < x+y by omega)).mono hs
  obtain ⟨p,hp,hm⟩ := S.exists_max_image (fun p => excess8 p x y) hn
  refine ⟨p,hp,(sum_excess8 hx hy hne hs).trans ?_⟩
  have h' := Finset.sum_le_sum hm
  simp only [Finset.sum_const, nsmul_eq_mul] at h'
  linarith

end Erdos126
