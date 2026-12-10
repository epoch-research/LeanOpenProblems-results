import Submission.UpperPruning

/-! # Finite regularization for upper bounds

A graph maximizing directed-edge density among its induced subgraphs cannot
have much mass incident to its high-degree set: partition into a fixed number
of small pieces and use density maximality. Deleting the high-degree set and
then maximizing `mass - 2d|S|` gives an almost-regular induced subgraph.

For the extremal upper-bound conversion, no lower bound on the regularized
order as a function of the original order is needed. A sufficiently large
fixed density constant already forces the degree above every fixed cutoff.
The regularity ratio is chosen using only the exponent, before the forbidden
graph's degree-bound constants. All steps are finite and proved here.
-/
open scoped BigOperators
open SimpleGraph Finset Filter Asymptotics
namespace UpperRegularization
open UpperPruning AnchoredUpper
set_option maxHeartbeats 1000000

/-- The generic almost-regular-host conversion, proved without an external
regularization axiom. The ratio `32q` depends only on `p`. -/
theorem conversion.{u} : UpperConversion.{u} := by
  classical
  intro V _ H p hp hbounds
  have hp0 : 0 < p := by linarith
  let r : ℝ := 1+1/p
  have hr : 1 < r := by dsimp [r]; linarith [one_div_pos.mpr hp0]
  obtain ⟨q,hq,hsmall⟩ := exists_scale r hr
  have hqpos : 0 < q := by omega
  have hK : (0 : ℝ) < 32*(q : ℝ) := by positivity
  obtain ⟨A,D,hA,hD,hbound⟩ := hbounds (32*(q : ℝ)) hK
  let C : ℝ := (q : ℝ)+16*((D : ℝ)+1)+32*(A+1)+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hCq : (q : ℝ) ≤ C := by dsimp [C]; nlinarith
  have hCD : 16*((D : ℝ)+1) ≤ C := by dsimp [C]; nlinarith [show (0:ℝ) ≤ q by positivity]
  have hCA : 32*(A+1) ≤ C := by dsimp [C]; nlinarith [show (0:ℝ) ≤ q by positivity,show (0:ℝ) ≤ D by positivity]
  have hgraphs (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hfree : H.Free G) :
      (G.edgeFinset.card : ℝ) ≤ C*(n : ℝ)^r := by
    by_contra hnot
    have hlarge : C*(n : ℝ)^r < G.edgeFinset.card := lt_of_not_ge hnot
    have hn : 0 < n := by
      by_contra h
      have hn0 : n=0 := by omega
      subst n
      have hh := G.card_edgeFinset_le_card_choose_two
      simp only [Fintype.card_fin,Nat.choose_zero_succ] at hh
      have hz : G.edgeFinset.card=0 := by omega
      rw [hz,Nat.cast_zero] at hlarge
      exact (not_lt_of_ge (by positivity)) hlarge
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
    let density (S : Finset (Fin n)) : ℝ := (mass G S : ℝ)/(S.card : ℝ)^r
    obtain ⟨S,_,hmax⟩ := exists_max_image univ density univ_nonempty
    have hfull : C < density univ := by
      apply (lt_div_iff₀ (Real.rpow_pos_of_pos (by simpa using hnr) r)).mpr
      have hmf : mass G univ = 2*G.edgeFinset.card := by
        have hdeg (v : Fin n) : deg G univ v = G.degree v := by
          rw [deg,← G.card_neighborFinset_eq_degree]
          congr 1
          ext w
          simp
        simpa only [mass,hdeg] using G.sum_degrees_eq_twice_card_edges
      dsimp [density]
      rw [hmf]
      simp only [card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
      have hepos : (0 : ℝ) ≤ G.edgeFinset.card := by positivity
      linarith
    have hdensity : C < density S := hfull.trans_le (hmax univ (mem_univ _))
    have hSne : S.Nonempty := by
      by_contra h
      have he : S=∅ := not_nonempty_iff_eq_empty.mp h
      have hz : density S=0 := by simp [density,he,mass]
      rw [hz] at hdensity
      linarith
    let m := S.card
    let M := mass G S
    let d := M/(16*m)
    have hm : 0 < m := card_pos.mpr hSne
    have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
    have hmone : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hm_pow : (m : ℝ) ≤ (m : ℝ)^r := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hmone hr.le
    have hMdense : C*(m : ℝ)^r < M :=
      (lt_div_iff₀ (Real.rpow_pos_of_pos hmr r)).mp hdensity
    have hMbound : (M : ℝ) ≤ (m : ℝ)*(m : ℝ) := by exact_mod_cast mass_le_square G S
    have hCm : C < (m : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hm_pow hC.le
      nlinarith
    have hqm : q ≤ m := by exact_mod_cast hCq.trans hCm.le
    have hdD : D+1 ≤ d := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 16*m)).mpr
      have hh : (((D+1)*(16*m) : ℕ) : ℝ) < M := by
        have hc := mul_le_mul_of_nonneg_right hCD (by positivity : (0:ℝ) ≤ m)
        have hn' := mul_le_mul_of_nonneg_left hm_pow hC.le
        push_cast
        nlinarith
      exact_mod_cast hh.le
    have hd1 : 1 ≤ d := by omega
    have hlocal (T : Finset (Fin n)) (_hT : T ⊆ S) :
        (mass G T : ℝ) ≤ (M : ℝ)*((T.card : ℝ)/m)^r := by
      by_cases ht : T.Nonempty
      · have htpos : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr ht
        have hh := (div_le_iff₀ (Real.rpow_pos_of_pos htpos r)).mp (hmax T (mem_univ _))
        change (mass G T : ℝ) ≤ ((M : ℝ)/(m : ℝ)^r)*(T.card : ℝ)^r at hh
        rw [Real.div_rpow (by positivity) hmr.le]
        convert hh using 1 <;> ring
      · have ht0 : T=∅ := not_nonempty_iff_eq_empty.mp ht
        simp only [ht0,mass,sum_empty,Nat.cast_zero]
        positivity
    obtain ⟨T,hTS,hT,hdeg⟩ := regular_piece G r (by linarith) q hq hsmall S hqm hd1 hlocal
    letI : Nonempty T := hT.to_subtype
    let GT := G.induce (T : Set (Fin n))
    have hfreeT : H.Free GT := by
      rintro ⟨f⟩
      exact hfree ⟨(SimpleGraph.Copy.induce G (T : Set (Fin n))).comp f⟩
    have hmin (v : T) : d ≤ GT.degree v := by
      rw [deg_induce]
      exact (hdeg v.val v.property).1
    have hmaxdeg (v : T) : (GT.degree v : ℝ) ≤ (32*(q : ℝ))*d := by
      rw [deg_induce]
      exact_mod_cast (hdeg v.val v.property).2
    have hdbound : (d : ℝ)^p ≤ A*(m : ℝ) := by
      have hh := hbound T GT d (by omega) hmin hmaxdeg hfreeT
      have hcard : (Fintype.card T : ℝ) ≤ m := by
        exact_mod_cast (show Fintype.card T ≤ m by simpa only [Fintype.card_coe] using card_le_card hTS)
      exact hh.trans (mul_le_mul_of_nonneg_left hcard hA.le)
    have hMd : M < 32*m*d := by
      have hh := Nat.lt_mul_div_succ M (by omega : 0 < 16*m)
      change M < 16*m*(d+1) at hh
      have hmul := Nat.mul_le_mul_left (16*m) (show d+1 ≤ 2*d by omega)
      nlinarith
    have hMdr : (M : ℝ) < 32*(m : ℝ)*d := by exact_mod_cast hMd
    have hpowr : (m : ℝ)^r = (m : ℝ)*(m : ℝ)^(1/p) := by
      dsimp [r]
      rw [Real.rpow_add hmr,Real.rpow_one]
    have hlower : (A+1)*(m : ℝ)^(1/p) < (d : ℝ) := by
      have hh := mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg hmr.le r)
      rw [hpowr] at hh hMdense
      have hineq : (32*(m : ℝ))*((A+1)*(m : ℝ)^(1/p)) < (32*(m : ℝ))*(d : ℝ) := by
        nlinarith
      exact (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < 32*(m : ℝ))).mp hineq
    have hpow := Real.rpow_lt_rpow (by positivity : (0:ℝ) ≤ (A+1)*(m : ℝ)^(1/p)) hlower hp0
    have hpowm : ((m : ℝ)^(1/p))^p = (m : ℝ) := by
      rw [← Real.rpow_mul hmr.le,show (1/p)*p=1 by field_simp,Real.rpow_one]
    rw [Real.mul_rpow (by positivity) (by positivity),hpowm] at hpow
    have hApow : A+1 ≤ (A+1)^p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ A+1) hp.le
    have hh := mul_le_mul_of_nonneg_right hApow hmr.le
    nlinarith
  apply IsBigO.of_bound C
  filter_upwards [] with n
  simp only [Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ extremalNumber n H by positivity),abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1+1/p))]
  change (extremalNumber n H : ℝ) ≤ C*(n : ℝ)^r
  rw [← Fintype.card_fin n,extremalNumber_le_iff_of_nonneg H (by positivity)]
  intro G _ hfree
  simpa only [Fintype.card_fin] using hgraphs n G hfree

end UpperRegularization
