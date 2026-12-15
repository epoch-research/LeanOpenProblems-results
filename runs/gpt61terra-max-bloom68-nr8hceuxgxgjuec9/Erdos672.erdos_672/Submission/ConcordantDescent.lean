import Submission.EulerFourPartial

/-!
# Descent for concordant square forms

We prove the descent for coprime `A,D` for which `4*A^2+D^2` and
`16*A^2+D^2` are both squares.  The last algebraic cross-factor step is in
`EulerFourPartial`; this module supplies the Pythagorean parametrizations,
coprime factorization and infinite descent.  It also reduces a four-square
progression to an admissible pair and derives Fermat's four-squares theorem,
Euler's four-factor square-product theorem, and `Erdos672With 4 l` for even `l`.
The associated Euler curve's affine rational points are classified as well.
The imported specification's placeholder theorems are not used.
-/

namespace ConcordantDescent

/-- An admissible pair in the concordant-forms descent. -/
def Admissible (A D : ℕ) : Prop :=
  0 < A ∧ 0 < D ∧ A.Coprime D ∧ 2 ∣ A ∧ D % 2 = 1 ∧
    IsSquare (4*A^2 + D^2) ∧ IsSquare (16*A^2 + D^2)

/-- A rectangular cross-factorization of equal products.  Only the coprimality
of the first row is needed to obtain the opposite corner coprime; the reduced
middle factors are automatically coprime. -/
theorem cross_factor_equal_products {u v w z : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (huv : u.Coprime v) (heq : u*v = w*z) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a.Coprime d ∧ b.Coprime c ∧
      u = a*b ∧ v = c*d ∧ w = a*c ∧ z = b*d := by
  have hg : 0 < Nat.gcd u w := Nat.gcd_pos_of_pos_left w hu
  obtain ⟨a, b, c, ha, hbc, hu_eq, hw_eq⟩ := Nat.exists_coprime' hg
  have hb : 0 < b := by rw [hu_eq] at hu; exact Nat.pos_of_mul_pos_right hu
  have hc : 0 < c := by rw [hw_eq] at hw; exact Nat.pos_of_mul_pos_right hw
  have hbcv : b*v = c*z := by
    apply Nat.mul_left_cancel ha
    calc
      a * (b*v) = u*v := by rw [hu_eq]; ring
      _ = w*z := heq
      _ = a*(c*z) := by rw [hw_eq]; ring
  have hcv : c ∣ v := by
    apply hbc.symm.dvd_of_dvd_mul_left
    rw [hbcv]
    exact dvd_mul_right c z
  obtain ⟨d, hv_eq⟩ := hcv
  have hd : 0 < d := by rw [hv_eq] at hv; exact Nat.pos_of_mul_pos_left hv
  have hz_eq : z = b*d := by
    apply Nat.mul_left_cancel hc
    calc
      c*z = b*v := hbcv.symm
      _ = c*(b*d) := by rw [hv_eq]; ring
  have had : a.Coprime d := by
    apply huv.of_dvd
    · rw [hu_eq]; exact ⟨b, by ring⟩
    · rw [hv_eq]; exact ⟨c, by ring⟩
  refine ⟨a,b,c,d,ha,hb,hc,hd,had,hbc,?_,hv_eq,?_,hz_eq⟩
  · simpa [Nat.mul_comm] using hu_eq
  · simpa [Nat.mul_comm] using hw_eq

/-- Cross-factorization when the left-hand parameters of both factorizations
are even.  If `V` is odd, the common fourth factor is odd. -/
theorem cross_factor_even_parameters {U V W Z : ℕ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hUV : U.Coprime V) (hU2 : 2 ∣ U) (hW2 : 2 ∣ W)
    (hVodd : V % 2 = 1) (heq : U*V = W*Z) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a.Coprime d ∧ b.Coprime c ∧ d % 2 = 1 ∧
      U = 2*a*b ∧ V = c*d ∧ W = 2*a*c ∧ Z = b*d := by
  obtain ⟨u, hu⟩ := hU2
  obtain ⟨w, hw⟩ := hW2
  have hup : 0 < u := by rw [hu] at hU; exact Nat.pos_of_mul_pos_left hU
  have hwp : 0 < w := by rw [hw] at hW; exact Nat.pos_of_mul_pos_left hW
  have huv : u.Coprime V := by
    apply hUV.of_dvd_left
    rw [hu]
    exact ⟨2, by ring⟩
  have heq' : u*V = w*Z := by
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    calc
      2*(u*V) = U*V := by rw [hu]; ring
      _ = W*Z := heq
      _ = 2*(w*Z) := by rw [hw]; ring
  obtain ⟨a,b,c,d,ha,hb,hc,hd,had,hbc,huf,hvf,hwf,hzf⟩ :=
    cross_factor_equal_products hup hV hwp huv heq'
  have hodd : d % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero h
      have h2V : 2 ∣ V := by rw [hvf]; exact dvd_mul_of_dvd_right h2d c
      have : V % 2 = 0 := Nat.mod_eq_zero_of_dvd h2V
      omega
    · exact h
  refine ⟨a,b,c,d,ha,hb,hc,hd,had,hbc,hodd,?_,hvf,?_,hzf⟩
  · rw [hu,huf]; ring
  · rw [hw,hwf]; ring


/-- An odd square is `1` modulo `4`. -/
lemma odd_square_mod_four {n : ℕ} (hn : n % 2 = 1) : n^2 % 4 = 1 := by
  have hh : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hh with hh | hh <;> simp [Nat.pow_mod, hh]

/-- An even square is `0` modulo `4`. -/
lemma even_square_mod_four {n : ℕ} (hn : 2 ∣ n) : n^2 % 4 = 0 := by
  obtain ⟨k, rfl⟩ := hn
  apply Nat.mod_eq_zero_of_dvd
  exact ⟨k^2, by ring⟩

/-- The signed differences arising from the two triples have the same sign.
Their squares coincide, and each signed difference is `-1` modulo `4`. -/
theorem same_signed_difference {U V W Z : ℕ}
    (hU : 2 ∣ U) (hV : V % 2 = 1) (hZ : Z % 2 = 1)
    (hsq : ((U : ℤ)^2 - (V : ℤ)^2)^2 =
      (4*(W : ℤ)^2 - (Z : ℤ)^2)^2) :
    (U : ℤ)^2 - (V : ℤ)^2 = 4*(W : ℤ)^2 - (Z : ℤ)^2 := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with heq | hneg
  · exact heq
  · exfalso
    have hint : (U : ℤ)^2 + 4*(W : ℤ)^2 = (V : ℤ)^2 + (Z : ℤ)^2 := by
      linarith
    have hnat : U^2 + 4*W^2 = V^2 + Z^2 := by exact_mod_cast hint
    have hmod := congrArg (fun n : ℕ => n % 4) hnat
    have hU4 := even_square_mod_four hU
    have hV4 := odd_square_mod_four hV
    have hZ4 := odd_square_mod_four hZ
    simp [Nat.add_mod, hU4, hV4, hZ4] at hmod

/-- Once the two primitive triples have been parametrized with the even
parameters first, their cross-factorization yields a strictly smaller pair. -/
theorem descent_of_two_parametrizations {A D U V W Z : ℕ}
    (hD : 0 < D) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hUV : U.Coprime V) (hU2 : 2 ∣ U) (hW2 : 2 ∣ W)
    (hVodd : V % 2 = 1) (hZodd : Z % 2 = 1)
    (hA1 : A = U*V) (hA2 : A = W*Z)
    (hd1 : ((U : ℤ)^2 - (V : ℤ)^2)^2 = (D : ℤ)^2)
    (hd2 : (4*(W : ℤ)^2 - (Z : ℤ)^2)^2 = (D : ℤ)^2) :
    ∃ a d : ℕ, Admissible a d ∧ a*d < A*D := by
  have heq : U*V = W*Z := hA1.symm.trans hA2
  have hs : (U : ℤ)^2 - (V : ℤ)^2 = 4*(W : ℤ)^2 - (Z : ℤ)^2 :=
    same_signed_difference hU2 hVodd hZodd (hd1.trans hd2.symm)
  obtain ⟨a,b,c,d,ha,hb,hc,hd,had,hbc,hdodd,hUf,hVf,hWf,hZf⟩ :=
    cross_factor_even_parameters hU hV hW hUV hU2 hW2 hVodd heq
  have hcrossZ : (b : ℤ)^2*(4*(a : ℤ)^2 + (d : ℤ)^2) =
      (c : ℤ)^2*(16*(a : ℤ)^2 + (d : ℤ)^2) := by
    rw [hUf,hVf,hWf,hZf] at hs
    push_cast at hs
    nlinarith [hs]
  have hcross : b^2*(4*a^2+d^2) = c^2*(16*a^2+d^2) := by exact_mod_cast hcrossZ
  have hAf : A = 2*a*b*c*d := by rw [hA1,hUf,hVf]; ring
  obtain ⟨haeven,hs1,hs2,hsmall⟩ :=
    EulerFourPartial.concordant_descent_of_cross_factor a b c d A D
      ha hb hc hd hD had hbc hdodd hcross hAf
  refine ⟨a,d,⟨ha,hd,had,haeven,hdodd,?_,?_⟩,hsmall⟩
  · exact ⟨c, by simpa [pow_two] using hs1⟩
  · exact ⟨b, by simpa [pow_two] using hs2⟩


/-- A primitive Pythagorean triple with odd leg `D` and positive even leg
`2*L` admits positive, coprime parameters, with the even one listed first.
The square on the signed difference avoids choosing an order for the parameters. -/
theorem parametrize_primitive_triangle {D L H : ℕ}
    (hD : 0 < D) (hL : 0 < L) (hDodd : D % 2 = 1)
    (hcop : D.Coprime (2*L)) (htri : D^2 + (2*L)^2 = H^2) :
    ∃ U V : ℕ, 0 < U ∧ 0 < V ∧ U.Coprime V ∧ 2 ∣ U ∧ V % 2 = 1 ∧
      L = U*V ∧ H = U^2+V^2 ∧ ((U : ℤ)^2-(V : ℤ)^2)^2 = (D : ℤ)^2 := by
  have hH : 0 < H := by nlinarith [htri]
  have htriZ : (D : ℤ)^2 + (2*(L : ℤ))^2 = (H : ℤ)^2 := by
    exact_mod_cast htri
  have htriple : PythagoreanTriple (D : ℤ) (2*(L : ℤ)) (H : ℤ) := by
    dsimp [PythagoreanTriple]
    nlinarith [htriZ]
  have hcopZ : Int.gcd (D : ℤ) (2*(L : ℤ)) = 1 := by
    have hcast : (2 : ℤ) * (L : ℤ) = ((2*L : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, Int.gcd_natCast_natCast]
    exact hcop.gcd_eq_one
  have hDoddZ : (D : ℤ) % 2 = 1 := by exact_mod_cast hDodd
  have hHZ : (0 : ℤ) < H := by exact_mod_cast hH
  obtain ⟨m,n,hdiff,hprod,hHparam,hmn,hpar,hmnonneg⟩ :=
    htriple.coprime_classification' hcopZ hDoddZ hHZ
  have hmnpos : 0 < m*n := by
    have hLZ : (0 : ℤ) < L := by exact_mod_cast hL
    nlinarith [hprod]
  have hmpos : 0 < m := by
    by_contra hm
    have hm0 : m=0 := by omega
    simp [hm0] at hmnpos
  have hnpos : 0 < n := (mul_pos_iff_of_pos_left hmpos).mp hmnpos
  let M : ℕ := m.natAbs
  let N : ℕ := n.natAbs
  have hM : (M : ℤ) = m := Int.natAbs_of_nonneg hmpos.le
  have hN : (N : ℤ) = n := Int.natAbs_of_nonneg hnpos.le
  have hMpos : 0 < M := Int.natAbs_pos.mpr (ne_of_gt hmpos)
  have hNpos : 0 < N := Int.natAbs_pos.mpr (ne_of_gt hnpos)
  have hMN : M.Coprime N := hmn
  have hprodN : L = M*N := by
    have hh : (L : ℤ) = (M : ℤ)*(N : ℤ) := by rw [hM,hN]; nlinarith [hprod]
    exact_mod_cast hh
  have hsumN : H = M^2+N^2 := by
    have hh : (H : ℤ) = (M : ℤ)^2 + (N : ℤ)^2 := by
      simpa only [hM,hN] using hHparam
    exact_mod_cast hh
  have hdiffN : (D : ℤ) = (M : ℤ)^2-(N : ℤ)^2 := by simpa only [hM,hN] using hdiff
  have hparN : M % 2 = 0 ∧ N % 2 = 1 ∨ M % 2 = 1 ∧ N % 2 = 0 := by
    rcases hpar with ⟨hm,hn⟩ | ⟨hm,hn⟩
    · left
      constructor
      · have h : (M : ℤ) % 2 = 0 := by rw [hM]; exact hm
        exact_mod_cast h
      · have h : (N : ℤ) % 2 = 1 := by rw [hN]; exact hn
        exact_mod_cast h
    · right
      constructor
      · have h : (M : ℤ) % 2 = 1 := by rw [hM]; exact hm
        exact_mod_cast h
      · have h : (N : ℤ) % 2 = 0 := by rw [hN]; exact hn
        exact_mod_cast h
  rcases hparN with ⟨hMe,hNo⟩ | ⟨hMo,hNe⟩
  · refine ⟨M,N,hMpos,hNpos,hMN,Nat.dvd_of_mod_eq_zero hMe,hNo,hprodN,hsumN,?_⟩
    rw [← hdiffN]
  · refine ⟨N,M,hNpos,hMpos,hMN.symm,Nat.dvd_of_mod_eq_zero hNe,hMo,?_,?_,?_⟩
    · simpa [Nat.mul_comm] using hprodN
    · simpa [Nat.add_comm] using hsumN
    · have hh : (N : ℤ)^2-(M : ℤ)^2 = -(D : ℤ) := by linarith [hdiffN]
      rw [hh, neg_sq]


/-- The descent step for concordant square forms: every admissible pair
produces an admissible pair whose product is strictly smaller. -/
theorem concordant_descent {A D : ℕ} (h : Admissible A D) :
    ∃ a d : ℕ, Admissible a d ∧ a*d < A*D := by
  obtain ⟨hA,hD,hAD,hAeven,hDodd,⟨C,hC⟩,⟨E,hE⟩⟩ := h
  have hD2 : D.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hDodd)
  have hD2A : D.Coprime (2*A) := hD2.mul_right hAD.symm
  have hD4A : D.Coprime (2*(2*A)) := hD2.mul_right hD2A
  have htri1 : D^2 + (2*A)^2 = C^2 := by nlinarith [hC]
  have htri2 : D^2 + (2*(2*A))^2 = E^2 := by nlinarith [hE]
  obtain ⟨U,V,hU,hV,hUV,hU2,hVodd,hAV,_,hd1⟩ :=
    parametrize_primitive_triangle hD hA hDodd hD2A htri1
  have h2A : 0 < 2*A := by positivity
  obtain ⟨T,Z,hT,hZ,hTZ,hT2,hZodd,hAT,_,hd2⟩ :=
    parametrize_primitive_triangle hD h2A hDodd hD4A htri2
  obtain ⟨W,hTW⟩ := hT2
  have hW : 0 < W := by rw [hTW] at hT; exact Nat.pos_of_mul_pos_left hT
  have hAW : A = W*Z := by
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    calc
      2*A = T*Z := hAT
      _ = 2*(W*Z) := by rw [hTW]; ring
  have hW2 : 2 ∣ W := by
    have hp : 2 ∣ W*Z := by rw [← hAW]; exact hAeven
    rcases Nat.prime_two.dvd_mul.mp hp with hh | hh
    · exact hh
    · have : Z % 2 = 0 := Nat.mod_eq_zero_of_dvd hh
      omega
  have hd2' : (4*(W : ℤ)^2-(Z : ℤ)^2)^2 = (D : ℤ)^2 := by
    rw [hTW] at hd2
    push_cast at hd2
    convert hd2 using 1; ring
  exact descent_of_two_parametrizations hD hU hV hW hUV hU2 hW2 hVodd hZodd
    hAV hAW hd1 hd2'

/-- The same descent step with all hypotheses, square roots, and the strict
inequality displayed explicitly. -/
theorem concordant_descent_explicit (A D : ℕ)
    (hA : 0 < A) (hD : 0 < D) (hcop : A.Coprime D)
    (hAeven : 2 ∣ A) (hDodd : D % 2 = 1)
    (h4 : IsSquare (4*A^2+D^2)) (h16 : IsSquare (16*A^2+D^2)) :
    ∃ a d c b : ℕ, 0 < a ∧ 0 < d ∧ a.Coprime d ∧ 2 ∣ a ∧ d % 2 = 1 ∧
      4*a^2+d^2=c^2 ∧ 16*a^2+d^2=b^2 ∧ a*d<A*D := by
  obtain ⟨a,d,⟨ha,hd,had,haeven,hdodd,⟨c,hc⟩,⟨b,hb⟩⟩,hsmall⟩ :=
    concordant_descent ⟨hA,hD,hcop,hAeven,hDodd,h4,h16⟩
  refine ⟨a,d,c,b,ha,hd,had,haeven,hdodd,?_,?_,hsmall⟩
  · simpa [pow_two] using hc
  · simpa [pow_two] using hb


/-- Infinite descent excludes all admissible concordant pairs. -/
theorem no_admissible (A D : ℕ) : ¬ Admissible A D := by
  have hnone : ∀ n : ℕ, ∀ A D : ℕ, A*D = n → ¬ Admissible A D := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A D hAD h
      obtain ⟨a,d,ha,hs⟩ := concordant_descent h
      apply ih (a*d) (by omega) a d rfl ha
  exact hnone (A*D) A D rfl


/-- If the product of two coprime natural numbers is a square, both factors
are squares.  This is the natural-number form of Mathlib's integer lemma. -/
theorem coprime_factors_of_square {u v t : ℕ}
    (hcop : u.Coprime v) (h : u*v=t^2) :
    ∃ r s : ℕ, u=r^2 ∧ v=s^2 := by
  have hc : Int.gcd (u : ℤ) (v : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hcop.gcd_eq_one
  have hZ : (u : ℤ)*(v : ℤ)=(t : ℤ)^2 := by exact_mod_cast h
  obtain ⟨r,hr⟩ := Int.sq_of_gcd_eq_one hc hZ
  have hc' : Int.gcd (v : ℤ) (u : ℤ) = 1 := by rw [Int.gcd_comm]; exact hc
  have hZ' : (v : ℤ)*(u : ℤ)=(t : ℤ)^2 := by simpa only [mul_comm] using hZ
  obtain ⟨s,hs⟩ := Int.sq_of_gcd_eq_one hc' hZ'
  have hr' : (u : ℤ) = r^2 := by
    rcases hr with hr | hr
    · exact hr
    · have hu : (0 : ℤ) ≤ u := by positivity
      nlinarith [sq_nonneg r]
  have hs' : (v : ℤ) = s^2 := by
    rcases hs with hs | hs
    · exact hs
    · have hv : (0 : ℤ) ≤ v := by positivity
      nlinarith [sq_nonneg s]
  refine ⟨r.natAbs,s.natAbs,?_,?_⟩
  · apply Int.ofNat_inj.mp
    simpa only [Nat.cast_pow, Int.natCast_natAbs, sq_abs] using hr'
  · apply Int.ofNat_inj.mp
    simpa only [Nat.cast_pow, Int.natCast_natAbs, sq_abs] using hs'


/-- The primitive auxiliary triangle in van der Poorten's proof yields a
concordant pair.  The even leg is `16*m²` and the hypotenuse differs from
`x²` by `20*m²`. -/
theorem admissible_of_auxiliary_triangle {m x P z : ℕ}
    (hm : 0 < m) (hmeven : 2 ∣ m) (hPodd : P % 2 = 1)
    (hcop : P.Coprime (16*m^2))
    (htri : P^2 + (16*m^2)^2 = z^2)
    (hx : z + 20*m^2 = x^2) : ∃ A D, Admissible A D ∧ m = A*D := by
  have hL : 0 < 8*m^2 := by positivity
  have hcop' : P.Coprime (2*(8*m^2)) := by convert hcop using 1; ring
  have htri' : P^2 + (2*(8*m^2))^2 = z^2 := by convert htri using 1; ring
  obtain ⟨U,V,hU,hV,hUV,hUeven,hVodd,hprod,hz,_⟩ :=
    parametrize_primitive_triangle (by omega : 0 < P) hL hPodd hcop' htri'
  obtain ⟨T,hUT⟩ := hUeven
  have hTV : T.Coprime V := by
    apply hUV.of_dvd_left
    rw [hUT]
    exact ⟨2, by ring⟩
  have hTVsq : T*V=(2*m)^2 := by
    rw [hUT] at hprod
    nlinarith only [hprod]
  obtain ⟨t,D,hT,hVeq⟩ := coprime_factors_of_square hTV hTVsq
  have hDodd : D % 2 = 1 := by
    rw [hVeq] at hVodd
    rcases Nat.mod_two_eq_zero_or_one D with hh | hh
    · simp [Nat.pow_mod, hh] at hVodd
    · exact hh
  have hsqprod : (t*D)^2 = (2*m)^2 := by
    rw [hT,hVeq] at hTVsq
    nlinarith only [hTVsq]
  have htD : t*D = 2*m := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hsqprod
  have ht2 : 2 ∣ t := by
    have hp : 2 ∣ t*D := by rw [htD]; exact dvd_mul_right 2 m
    rcases Nat.prime_two.dvd_mul.mp hp with hh | hh
    · exact hh
    · have : D % 2 = 0 := Nat.mod_eq_zero_of_dvd hh
      omega
  obtain ⟨A,htA⟩ := ht2
  have hmAD : m=A*D := by
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    calc
      2*m = t*D := htD.symm
      _ = 2*(A*D) := by rw [htA]; ring
  have hA : 0 < A := by rw [hmAD] at hm; exact Nat.pos_of_mul_pos_right hm
  have hD : 0 < D := by rw [hmAD] at hm; exact Nat.pos_of_mul_pos_left hm
  have hAeven : 2 ∣ A := by
    have hp : 2 ∣ A*D := by rw [← hmAD]; exact hmeven
    rcases Nat.prime_two.dvd_mul.mp hp with hh | hh
    · exact hh
    · have : D % 2 = 0 := Nat.mod_eq_zero_of_dvd hh
      omega
  have hAD : A.Coprime D := by
    apply hTV.of_dvd
    · rw [hT,htA]
      exact ⟨4*A, by ring⟩
    · rw [hVeq]
      exact dvd_pow_self D (by decide)
  have hx' : (4*A^2+D^2)*(16*A^2+D^2)=x^2 := by
    rw [hUT,hT,htA,hVeq] at hz
    rw [hmAD] at hx
    calc
      (4*A^2+D^2)*(16*A^2+D^2) =
          (2*(2*A)^2)^2+(D^2)^2+20*(A*D)^2 := by ring
      _ = z+20*(A*D)^2 := by rw [hz]
      _ = x^2 := hx
  obtain ⟨r,s,hr,hs⟩ :=
    coprime_factors_of_square (EulerFourPartial.coprime_concordant_forms A D hAD hDodd) hx'
  refine ⟨A,D,⟨hA,hD,hAD,hAeven,hDodd,?_,?_⟩,hmAD⟩
  · exact ⟨r, by simpa [pow_two] using hr⟩
  · exact ⟨s, by simpa [pow_two] using hs⟩


/-- From a primitive odd four-square progression of common difference `4*m`,
the classical auxiliary right triangle produces an admissible pair. -/
theorem admissible_of_primitive_progression {a b c e m : ℕ}
    (hm : 0 < m) (hmeven : 2 ∣ m) (hab : a.Coprime b)
    (haodd : a % 2 = 1) (hbodd : b % 2 = 1)
    (hcodd : c % 2 = 1) (heodd : e % 2 = 1)
    (hb : b^2 = a^2 + 4*m) (hc : c^2 = a^2 + 8*m)
    (he : e^2 = a^2 + 12*m) : ∃ A D, Admissible A D ∧ m = A*D := by
  have hab2 : (a^2).Coprime (b^2) := hab.pow 2 2
  rw [hb, Nat.coprime_self_add_right] at hab2
  have ha2m : (a^2).Coprime m := hab2.of_dvd_right (dvd_mul_left m 4)
  have ham : a.Coprime m := ha2m.of_dvd_left (dvd_pow_self a (by decide))
  have hb2m : (b^2).Coprime m := by
    rw [hb]
    exact (Nat.coprime_add_mul_right_left (a^2) m 4).mpr ha2m
  have hc2m : (c^2).Coprime m := by
    rw [hc]
    exact (Nat.coprime_add_mul_right_left (a^2) m 8).mpr ha2m
  have he2m : (e^2).Coprime m := by
    rw [he]
    exact (Nat.coprime_add_mul_right_left (a^2) m 12).mpr ha2m
  have hbm : b.Coprime m := hb2m.of_dvd_left (dvd_pow_self b (by decide))
  have hcm : c.Coprime m := hc2m.of_dvd_left (dvd_pow_self c (by decide))
  have hem : e.Coprime m := he2m.of_dvd_left (dvd_pow_self e (by decide))
  let P := a*b*c*e
  have hPm : P.Coprime m := ((ham.mul_left hbm).mul_left hcm).mul_left hem
  have hPodd : P % 2 = 1 := by
    dsimp [P]
    simp [Nat.mul_mod, haodd,hbodd,hcodd,heodd]
  have hP2 : P.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hPodd)
  have hP16 : P.Coprime 16 := by simpa using hP2.pow_right 4
  have hPcop : P.Coprime (16*m^2) := hP16.mul_right (hPm.pow_right 2)
  let x := a^2+6*m
  let z := a^4+12*a^2*m+16*m^2
  have hzx : z+20*m^2 = x^2 := by dsimp [z,x]; ring
  have hPprod : P^2 = a^2*b^2*c^2*e^2 := by dsimp [P]; ring
  have htri : P^2+(16*m^2)^2=z^2 := by
    rw [hPprod,hb,hc,he]
    dsimp [z]
    ring
  exact admissible_of_auxiliary_triangle hm hmeven hPodd hPcop htri hzx


private lemma progression_parity_mod_four : ∀ a b c e : Fin 4,
    (a.1^2+c.1^2)%4=(2*b.1^2)%4 →
    (b.1^2+e.1^2)%4=(2*c.1^2)%4 →
    (a.1%2=0 ∧ b.1%2=0) ∨
      (a.1%2=1 ∧ b.1%2=1 ∧ c.1%2=1 ∧ e.1%2=1) := by decide

/-- A primitive progression of four integer squares has odd square roots. -/
theorem primitive_progression_all_odd {a b c e : ℕ}
    (hab : a.Coprime b) (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) :
    a%2=1 ∧ b%2=1 ∧ c%2=1 ∧ e%2=1 := by
  have hmod1 : ((a%4)^2+(c%4)^2)%4=(2*(b%4)^2)%4 := by
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using
      congrArg (fun n : ℕ => n%4) h1
  have hmod2 : ((b%4)^2+(e%4)^2)%4=(2*(c%4)^2)%4 := by
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using
      congrArg (fun n : ℕ => n%4) h2
  have hp := progression_parity_mod_four
    ⟨a%4,Nat.mod_lt _ (by decide)⟩ ⟨b%4,Nat.mod_lt _ (by decide)⟩
    ⟨c%4,Nat.mod_lt _ (by decide)⟩ ⟨e%4,Nat.mod_lt _ (by decide)⟩ hmod1 hmod2
  have hp' : (a%2=0 ∧ b%2=0) ∨
      (a%2=1 ∧ b%2=1 ∧ c%2=1 ∧ e%2=1) := by
    dsimp at hp
    omega
  rcases hp' with ⟨ha,hb⟩ | hodd
  · have hh : 2 ∣ a.gcd b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb)
    rw [hab.gcd_eq_one] at hh
    norm_num at hh
  · exact hodd

/-- An odd square is `1` modulo `8`. -/
lemma odd_square_mod_eight {n : ℕ} (hn : n%2=1) : n^2%8=1 := by
  have hh : n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by omega
  rcases hh with hh | hh | hh | hh <;> simp [Nat.pow_mod, hh]

/-- A strictly increasing primitive four-square progression yields an
admissible pair; the common difference is divisible by eight. -/
theorem admissible_of_coprime_progression {a b c e : ℕ}
    (hab : a.Coprime b) (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2)
    (hlt : a^2 < b^2) : ∃ A D, Admissible A D := by
  obtain ⟨haodd,hbodd,hcodd,heodd⟩ := primitive_progression_all_odd hab h1 h2
  have ha8 := odd_square_mod_eight haodd
  have hb8 := odd_square_mod_eight hbodd
  let t := b^2-a^2
  have htpos : 0 < t := by dsimp [t]; omega
  have hba : b^2 = a^2+t := by dsimp [t]; omega
  have ht8 : t % 8 = 0 := by
    have hh : 1 = (1+t%8)%8 := by
      simpa [Nat.add_mod, ha8, hb8] using congrArg (fun n : ℕ => n%8) hba
    omega
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero ht8
  have hkpos : 0 < k := by rw [hk] at htpos; exact Nat.pos_of_mul_pos_left htpos
  let m := 2*k
  have hm : 0 < m := by dsimp [m]; positivity
  have hmeven : 2 ∣ m := ⟨k, rfl⟩
  have hb : b^2 = a^2+4*m := by dsimp [m]; rw [hk] at hba; omega
  have hc : c^2 = a^2+8*m := by omega
  have he : e^2 = a^2+12*m := by omega
  obtain ⟨A,D,hAD,_⟩ :=
    admissible_of_primitive_progression hm hmeven hab haodd hbodd hcodd heodd hb hc he
  exact ⟨A,D,hAD⟩


/-- Scaling out the gcd of the first two roots makes an increasing
four-square progression primitive, hence produces an admissible pair. -/
theorem admissible_of_ascending_progression {a b c e : ℕ}
    (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) (hlt : a^2 < b^2) :
    ∃ A D, Admissible A D := by
  let g := a.gcd b
  have hbpos : 0 < b := by nlinarith [hlt]
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hbpos
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hgc2 : g^2 ∣ c^2 := by
    have hca : c^2 = 2*b^2-a^2 := by omega
    rw [hca]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgb 2) 2)
      (pow_dvd_pow_of_dvd hga 2)
  have hgc : g ∣ c := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hgc2
  have hge2 : g^2 ∣ e^2 := by
    have hea : e^2 = 2*c^2-b^2 := by omega
    rw [hea]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgc 2) 2)
      (pow_dvd_pow_of_dvd hgb 2)
  have hge : g ∣ e := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hge2
  obtain ⟨a',b',hcop,ha,hb⟩ := Nat.exists_coprime a b
  change a = a'*g at ha
  change b = b'*g at hb
  obtain ⟨c',hc⟩ := hgc
  obtain ⟨e',he⟩ := hge
  have hg2 : 0 < g^2 := pow_pos hg 2
  have h1' : a'^2+c'^2=2*b'^2 := by
    apply Nat.mul_left_cancel hg2
    calc
      g^2*(a'^2+c'^2) = a^2+c^2 := by rw [ha,hc]; ring
      _ = 2*b^2 := h1
      _ = g^2*(2*b'^2) := by rw [hb]; ring
  have h2' : b'^2+e'^2=2*c'^2 := by
    apply Nat.mul_left_cancel hg2
    calc
      g^2*(b'^2+e'^2) = b^2+e^2 := by rw [hb,he]; ring
      _ = 2*c^2 := h2
      _ = g^2*(2*c'^2) := by rw [hc]; ring
  have hlt' : a'^2 < b'^2 := by
    apply (Nat.mul_lt_mul_left hg2).mp
    calc
      g^2*a'^2 = a^2 := by rw [ha]; ring
      _ < b^2 := hlt
      _ = g^2*b'^2 := by rw [hb]; ring
  exact admissible_of_coprime_progression hcop h1' h2' hlt'

/-- **Fermat's four-square arithmetic progression theorem.** -/
theorem fermat_four_squares (a b c e : ℕ)
    (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) : a^2=b^2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨A,D,hAD⟩ := admissible_of_ascending_progression h1 h2 hlt
    exact no_admissible A D hAD
  · have h1rev : e^2+b^2=2*c^2 := by omega
    have h2rev : c^2+a^2=2*b^2 := by omega
    have hltrev : e^2<c^2 := by omega
    obtain ⟨A,D,hAD⟩ := admissible_of_ascending_progression h1rev h2rev hltrev
    exact no_admissible A D hAD

/-- The four-squares theorem for arbitrary integer roots. -/
theorem fermat_four_squares_int (a b c e : ℤ)
    (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) : a^2=b^2 := by
  have hn1 : a.natAbs^2+c.natAbs^2=2*b.natAbs^2 := by
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Int.natCast_natAbs, sq_abs] using h1
  have hn2 : b.natAbs^2+e.natAbs^2=2*c.natAbs^2 := by
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Int.natCast_natAbs, sq_abs] using h2
  have hn := fermat_four_squares a.natAbs b.natAbs c.natAbs e.natAbs hn1 hn2
  have hz : (a.natAbs : ℤ)^2 = (b.natAbs : ℤ)^2 := by exact_mod_cast hn
  simpa only [Int.natCast_natAbs, sq_abs] using hz


/-- Multiplication by a multiple of a rational denominator produces an integer. -/
lemma rational_mul_denominator (q : ℚ) (k : ℕ) (h : q.den ∣ k) :
    ∃ z : ℤ, (k : ℚ)*q = (z : ℚ) := by
  obtain ⟨j,hj⟩ := h
  refine ⟨(j : ℤ)*q.num, ?_⟩
  rw [hj]
  push_cast
  calc
    ((q.den : ℚ)*(j : ℚ))*q = (j : ℚ)*((q.den : ℚ)*q) := by ring
    _ = (j : ℚ)*(q.num : ℚ) := by rw [Rat.den_mul_eq_num]

/-- Fermat's theorem also holds for rational square roots. -/
theorem fermat_four_squares_rat (a b c e : ℚ)
    (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) : a^2=b^2 := by
  let k : ℕ := a.den*b.den*c.den*e.den
  have hk : 0 < k := by
    dsimp [k]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos) e.den_pos
  have ha : a.den ∣ k := by dsimp [k]; exact ⟨b.den*c.den*e.den, by ring⟩
  have hb : b.den ∣ k := by dsimp [k]; exact ⟨a.den*c.den*e.den, by ring⟩
  have hc : c.den ∣ k := by dsimp [k]; exact ⟨a.den*b.den*e.den, by ring⟩
  have he : e.den ∣ k := by dsimp [k]; exact ⟨a.den*b.den*c.den, by ring⟩
  obtain ⟨ai,hai⟩ := rational_mul_denominator a k ha
  obtain ⟨bi,hbi⟩ := rational_mul_denominator b k hb
  obtain ⟨ci,hci⟩ := rational_mul_denominator c k hc
  obtain ⟨ei,hei⟩ := rational_mul_denominator e k he
  have h1q : (ai : ℚ)^2+(ci : ℚ)^2=2*(bi : ℚ)^2 := by
    rw [←hai,←hci,←hbi]
    calc
      ((k : ℚ)*a)^2+((k : ℚ)*c)^2 = (k : ℚ)^2*(a^2+c^2) := by ring
      _ = (k : ℚ)^2*(2*b^2) := by rw [h1]
      _ = 2*((k : ℚ)*b)^2 := by ring
  have h2q : (bi : ℚ)^2+(ei : ℚ)^2=2*(ci : ℚ)^2 := by
    rw [←hbi,←hei,←hci]
    calc
      ((k : ℚ)*b)^2+((k : ℚ)*e)^2 = (k : ℚ)^2*(b^2+e^2) := by ring
      _ = (k : ℚ)^2*(2*c^2) := by rw [h2]
      _ = 2*((k : ℚ)*c)^2 := by ring
  have h1i : ai^2+ci^2=2*bi^2 := by exact_mod_cast h1q
  have h2i : bi^2+ei^2=2*ci^2 := by exact_mod_cast h2q
  have hi : ai^2=bi^2 := fermat_four_squares_int ai bi ci ei h1i h2i
  have hq : (ai : ℚ)^2=(bi : ℚ)^2 := by exact_mod_cast hi
  rw [←hai,←hbi] at hq
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  apply mul_left_cancel₀ (pow_ne_zero 2 hk0)
  calc
    (k : ℚ)^2*a^2 = ((k : ℚ)*a)^2 := by ring
    _ = ((k : ℚ)*b)^2 := hq
    _ = (k : ℚ)^2*b^2 := by ring


/-- Euler's four-factor theorem, with no coprimality hypothesis. -/
theorem euler_four_square_product (n d q : ℕ) (hn : 0<n) (hd : 0<d) :
    n*(n+d)*(n+2*d)*(n+3*d) ≠ q^2 :=
  EulerFourPartial.euler_iff_four_squares.mpr fermat_four_squares n d q hn hd

/-- The Euler curve has no rational point with x-coordinate greater than `2`. -/
theorem euler_curve_x_le_two (x y : ℚ) (h : y^2 = x*(x+1)*(x+4)) : x ≤ 2 :=
  EulerFourPartial.euler_iff_elliptic_bound.mp euler_four_square_product x y h


/-- The involution on `x` induced by the rational 2-torsion point `(0,0)`. -/
lemma euler_curve_translate_zero (x y : ℚ) (hx : x ≠ 0) (h : y^2=x*(x+1)*(x+4)) :
    (4*y/x^2)^2 = (4/x)*(4/x+1)*(4/x+4) := by
  field_simp
  linear_combination h

/-- The corresponding involution for the 2-torsion point `(-1,0)`. -/
lemma euler_curve_translate_minus_one (x y : ℚ) (hx : x+1 ≠ 0) (h : y^2=x*(x+1)*(x+4)) :
    (3*y/(x+1)^2)^2 = (-1-3/(x+1))*(-1-3/(x+1)+1)*(-1-3/(x+1)+4) := by
  field_simp
  linear_combination 9*h

/-- The corresponding involution for the 2-torsion point `(-4,0)`. -/
lemma euler_curve_translate_minus_four (x y : ℚ) (hx : x+4 ≠ 0) (h : y^2=x*(x+1)*(x+4)) :
    (12*y/(x+4)^2)^2 = (-4+12/(x+4))*(-4+12/(x+4)+1)*(-4+12/(x+4)+4) := by
  field_simp
  linear_combination 144*h

/-- The only rational x-coordinates of points on the Euler curve. -/
theorem euler_curve_rational_x_coordinates (x y : ℚ) (h : y^2=x*(x+1)*(x+4)) :
    x = -4 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 2 := by
  have hupp : x ≤ 2 := euler_curve_x_le_two x y h
  have hlow : -4 ≤ x := by
    by_contra hn
    have hnx : x < 0 := by linarith
    have hnx1 : x+1 < 0 := by linarith
    have hnx4 : x+4 < 0 := by linarith
    have hpositive : 0 < x*(x+1) := mul_pos_of_neg_of_neg hnx hnx1
    have hnegative : x*(x+1)*(x+4) < 0 := mul_neg_of_pos_of_neg hpositive hnx4
    nlinarith [sq_nonneg y]
  by_cases hx0 : x = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl hx0)))
  by_cases hpos : 0 < x
  · have htr := euler_curve_translate_zero x y (ne_of_gt hpos) h
    have hb : 4/x ≤ 2 := euler_curve_x_le_two (4/x) (4*y/x^2) htr
    have hb' : (4 : ℚ) ≤ 2*x := (div_le_iff₀ hpos).mp hb
    right; right; right; right
    linarith
  have hneg : x < 0 := lt_of_le_of_ne' (le_of_not_gt hpos) (Ne.symm hx0)
  by_cases hx1 : x = -1
  · exact Or.inr (Or.inr (Or.inl hx1))
  by_cases hx4 : x = -4
  · exact Or.inl hx4
  have hlo : -4 < x := lt_of_le_of_ne hlow (Ne.symm hx4)
  have hhi : x < -1 := by
    by_contra hn
    have hx1lt : -1 < x := lt_of_le_of_ne (not_lt.mp hn) (Ne.symm hx1)
    have hp1 : 0 < x+1 := by linarith
    have hp4 : 0 < x+4 := by linarith
    have hneg1 : x*(x+1) < 0 := mul_neg_of_neg_of_pos hneg hp1
    have hneg4 : x*(x+1)*(x+4) < 0 := mul_neg_of_neg_of_pos hneg1 hp4
    nlinarith [sq_nonneg y]
  have hden1 : x+1 < 0 := by linarith
  have hden4 : 0 < x+4 := by linarith
  have hn1 : x+1 ≠ 0 := ne_of_lt hden1
  have hn4 : x+4 ≠ 0 := ne_of_gt hden4
  have ht1 := euler_curve_translate_minus_one x y hn1 h
  have ht4 := euler_curve_translate_minus_four x y hn4 h
  have hb1 : -1-3/(x+1) ≤ 2 := euler_curve_x_le_two _ _ ht1
  have hb4 : -4+12/(x+4) ≤ 2 := euler_curve_x_le_two _ _ ht4
  have hb1' : (-3 : ℚ)/(x+1) ≤ 3 := by rw [neg_div]; linarith
  have hb4' : (12 : ℚ)/(x+4) ≤ 6 := by linarith
  have hc1 : 3*(x+1) ≤ -3 := (div_le_iff_of_neg hden1).mp hb1'
  have hc4 : (12 : ℚ) ≤ 6*(x+4) := (div_le_iff₀ hden4).mp hb4'
  right; left
  linarith


/-- Every affine rational point is one of the seven explicitly known points. -/
theorem euler_curve_rational_points (x y : ℚ) (h : y^2=x*(x+1)*(x+4)) :
    (x,y) ∈ ({(0,0), (-1,0), (-4,0), (-2,2), (-2,-2), (2,6), (2,-6)} :
      Finset (ℚ × ℚ)) := by
  rcases euler_curve_rational_x_coordinates x y h with hx | hx | hx | hx | hx
  · have hy : y = 0 := by rw [hx] at h; norm_num at h; nlinarith [sq_nonneg y]
    simp [hx,hy]
  · have hsq : y^2 = (2 : ℚ)^2 := by rw [hx] at h; norm_num at h ⊢; exact h
    rcases eq_or_eq_neg_of_sq_eq_sq y (2 : ℚ) hsq with hy | hy <;> simp [hx,hy]
  · have hy : y = 0 := by rw [hx] at h; norm_num at h; nlinarith [sq_nonneg y]
    simp [hx,hy]
  · have hy : y = 0 := by rw [hx] at h; norm_num at h; nlinarith [sq_nonneg y]
    simp [hx,hy]
  · have hsq : y^2 = (6 : ℚ)^2 := by rw [hx] at h; norm_num at h ⊢; exact h
    rcases eq_or_eq_neg_of_sq_eq_sq y (6 : ℚ) hsq with hy | hy <;> simp [hx,hy]

/-- Complete classification of affine rational points on the Euler curve. -/
theorem euler_curve_rational_points_iff (x y : ℚ) :
    y^2=x*(x+1)*(x+4) ↔
    (x,y) ∈ ({(0,0), (-1,0), (-4,0), (-2,2), (-2,-2), (2,6), (2,-6)} :
      Finset (ℚ × ℚ)) := by
  constructor
  · exact euler_curve_rational_points x y
  · intro hh
    exact EulerFourPartial.euler_curve_known_points (x,y) hh



/-- The `(4,2)` case of the specification, now unconditional. -/
theorem erdos672_four_two : Erdos672.Erdos672With 4 2 :=
  EulerFourPartial.erdos672_four_two_iff_four_squares.mpr fermat_four_squares

/-- All even exponents are excluded for progressions of length four. -/
theorem erdos672_four_even (l : ℕ) (hl : 2 ∣ l) : Erdos672.Erdos672With 4 l :=
  EulerFourPartial.erdos672_four_even_of_four_squares fermat_four_squares l hl

#print axioms fermat_four_squares
#print axioms fermat_four_squares_int
#print axioms fermat_four_squares_rat
#print axioms euler_four_square_product
#print axioms euler_curve_x_le_two
#print axioms euler_curve_rational_points_iff
#print axioms erdos672_four_two
#print axioms erdos672_four_even

#print axioms concordant_descent
#print axioms concordant_descent_explicit
#print axioms no_admissible

end ConcordantDescent
