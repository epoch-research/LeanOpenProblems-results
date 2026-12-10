import Submission.PruneRegular
import Submission.RegularPieces

/-! Reduction of extremal graph upper bounds to bipartite graphs of bounded degree ratio. -/

namespace Erdos571.Regular
open SimpleGraph Filter Finset

/-- Choose the number of blocks so that a union of a block with the exceptional set
cannot account for too much of a superlinear edge count. -/
private lemma choose_blocks {β : ℝ} (hb : 0 < β) : ∃ T : ℕ, 8 ≤ T ∧
    (T:ℝ) * (4/(T:ℝ))^(1+β) ≤ 1/2 := by
  obtain ⟨T,hT⟩ := exists_nat_gt (max 8 ((2 * (4:ℝ)^(1+β)) ^ β⁻¹))
  have ht : 8 < (T:ℝ) := (le_max_left ..).trans_lt hT
  have hpos : 0 < (T:ℝ) := by linarith
  have htb : 2 * (4:ℝ)^(1+β) < (T:ℝ)^β := by
    calc _ = ((2 * (4:ℝ)^(1+β)) ^ β⁻¹)^β := by
              rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hb.ne',Real.rpow_one]
         _ < _ := Real.rpow_lt_rpow (by positivity) ((le_max_right ..).trans_lt hT) hb
  refine ⟨T, (by exact_mod_cast ht.le : 8 ≤ T), ?_⟩
  rw [Real.div_rpow (by norm_num) hpos.le,Real.rpow_add hpos,Real.rpow_one]
  have htpow : 0 < (T:ℝ)^β := by positivity
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left htb.le hpos.le]

/-- Abstract conclusion about minimum degrees of almost-regular bipartite `H`-free graphs. -/
def DegreeBound {W : Type*} (H : SimpleGraph W) (β : ℝ) : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, ∃ D₀ : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), D₀ ≤ d →
    (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → G.IsBipartite → H.Free G →
    (d:ℝ) ≤ C * (Fintype.card V : ℝ)^β

private lemma bound_bipartite {W : Type*} (H : SimpleGraph W) {β : ℝ} (hb : 0 < β)
    (hreg : DegreeBound H β) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.IsBipartite → H.Free G →
    (G.edgeFinset.card:ℝ) ≤ C * (Fintype.card V : ℝ)^(1+β) := by
  classical
  obtain ⟨T,hT,hTr⟩ := choose_blocks hb
  let K := 32*T
  obtain ⟨C₀,D₀,hreg⟩ := hreg K
  let M : ℕ := T + 8*(D₀+1)
  let C : ℝ := M + 8*|C₀|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  suffices main : ∀ n : ℕ, ∀ {V : Type} [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.IsBipartite → H.Free G →
        (G.edgeFinset.card:ℝ) ≤ C * (n:ℝ)^(1+β) by
    intro V _ G _ hbi hf
    exact main _ rfl G hbi hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ hv G _ hbi hfr
    let E := G.edgeFinset.card
    have he : E ≤ n^2 := hv ▸ (G.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow _ _))
    by_cases hn : n = 0
    · have hh0 : E = 0 := by simpa [hn] using he
      simpa [hn, show G.edgeFinset.card = 0 from hh0] using
        mul_nonneg hC (Real.rpow_nonneg (le_refl 0) (1+β))
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hrpow : (n:ℝ) ≤ (n:ℝ)^(1+β) := by
      calc _ = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
           _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    by_contra! hbad
    change C * (n:ℝ)^(1+β) < E at hbad
    have hM : (M:ℝ) ≤ C := by dsimp only [C]; linarith [abs_nonneg C₀]
    have hdenseR : (M:ℝ) * n < E := ((mul_le_mul_of_nonneg_right hM hn'.le).trans
      (mul_le_mul_of_nonneg_left hrpow hC)).trans_lt hbad
    have hdense : M*n < E := by exact_mod_cast hdenseR
    have hsize : M < n := by
      rw [pow_two] at he
      exact Nat.lt_of_mul_lt_mul_right (hdense.trans_le he)
    have hnT : T ≤ n := by dsimp only [M] at hsize; omega
    let m := n/T + 1
    let d := E/(4*n)
    let D := K*d
    have hTpos : 0 < T := by omega
    have hmlo : n ≤ m*T := by
      simpa only [m,Nat.mul_comm T] using (Nat.lt_mul_div_succ n hTpos).le
    have hmhi : m*T ≤ 2*n := by
      have := Nat.div_mul_le_self n T
      dsimp [m]; rw [Nat.add_mul,one_mul]; omega
    have hmstrict : 2*m < n := by
      have hm : 0 < m := Nat.succ_pos _
      nlinarith [Nat.mul_le_mul_left m hT]
    have hd4 : d*(4*n) ≤ E := Nat.div_mul_le_self ..
    have hdo : D₀ + 1 ≤ d := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 4*n)).mpr
      dsimp only [M] at hdense
      nlinarith [Nat.mul_le_mul_right n (show 4*(D₀+1) ≤ T+8*(D₀+1) by omega)]
    have hd8 : E ≤ 8*(n*d) := by
      have he' : E < (4*n) * (d+1) := Nat.lt_mul_div_succ E (by omega)
      nlinarith [Nat.mul_le_mul_left n (show 1 ≤ d by omega)]
    let X := univ.filter (fun v => D < G.degree v)
    have hX : X.card ≤ m := by
      have hx := card_high_degree G D
      change X.card * D ≤ 2*E at hx
      have hdpos : 0 < d := by omega
      dsimp only [D,K] at hx
      have hxt : X.card * T ≤ n := by
        have hxt' : (X.card*T)*d ≤ n*d := by nlinarith
        exact Nat.le_of_mul_le_mul_right hxt' hdpos
      exact (Nat.le_div_iff_mul_le hTpos).mpr hxt |>.trans (Nat.le_succ _)
    obtain ⟨A,hAc,hcover⟩ := small_cover G X (hv ▸ hmlo) (show X.card ≤ m from hX)
    have hA (i : Fin T) : (((G.induce (A i : Set V)).edgeFinset.card : ℕ):ℝ) ≤
        C*((2*m : ℕ):ℝ)^(1+β) := by
      let H' := G.induce (A i : Set V)
      have hbi' : H'.IsBipartite := Colorable.of_hom (Copy.induce G _).toHom hbi
      have hfr' : H.Free H' := fun h => hfr (h.trans ⟨Copy.induce G _⟩)
      apply le_trans (ih _ ((hAc i).trans_lt hmstrict) (V := (A i)) (Fintype.card_coe _) H' hbi' hfr')
      gcongr
      exact hAc i
    have hmass : (T:ℝ)*(2*(m:ℝ))^(1+β) ≤ ((n:ℝ)^(1+β))/2 := by
      have hT' : 0 < (T:ℝ) := by exact_mod_cast hTpos
      have hratio : (2*(m:ℝ)) ≤ 4/T * n := by
        have := (by exact_mod_cast hmhi : (m:ℝ)*T ≤ 2*n)
        field_simp; nlinarith
      calc _ ≤ T * (4/T*(n:ℝ))^(1+β) := by gcongr
           _ = (T * (4/T)^(1+β)) * ((n:ℝ)^(1+β)) := by
                 rw [Real.mul_rpow (by positivity) (by positivity)]; ring
           _ ≤ (1/2)*((n:ℝ)^(1+β)) := by gcongr
           _ = _ := by ring
    have hcover' : (E:ℝ) ≤ (G.induce ((Xᶜ:Finset V):Set V)).edgeFinset.card +
        ∑ i, (((G.induce (A i : Set V)).edgeFinset.card : ℕ):ℝ) := by exact_mod_cast hcover
    let S := Xᶜ
    let J := G.induce (S:Set V)
    have hlost : ∑ i, (((G.induce (A i : Set V)).edgeFinset.card : ℕ):ℝ) ≤ C*((n:ℝ)^(1+β))/2 := by
      calc _ ≤ ∑ _i : Fin T, C*((2*m:ℕ):ℝ)^(1+β) := sum_le_sum fun i _ => hA i
           _ = C*((T:ℝ)*(2*(m:ℝ))^(1+β)) := by simp; ring
           _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hmass hC]
    have hcoreE : d*Fintype.card S < J.edgeFinset.card := by
      have hsmall : 4*(d*n) ≤ E := by nlinarith
      have hkeep : E < 2*J.edgeFinset.card := by
        exact_mod_cast (show (E:ℝ) < 2*(J.edgeFinset.card:ℝ) by dsimp [J,S]; linarith)
      have hSc : Fintype.card S ≤ n := by simpa [hv] using S.card_le_univ
      nlinarith [Nat.mul_le_mul_left d hSc]
    obtain ⟨U,hUn,hmin⟩ := exists_core J d hcoreE
    let G' := J.induce (U:Set S)
    have : Nonempty U := hUn.to_subtype
    have cj := Copy.induce G (S:Set V)
    have cg := Copy.induce J (U:Set S)
    have hbi' : G'.IsBipartite := Colorable.of_hom cg.toHom (Colorable.of_hom cj.toHom hbi)
    have hfr' : H.Free G' := fun h => hfr ((h.trans ⟨cg⟩).trans ⟨cj⟩)
    have hmax (v : U) : G'.degree v ≤ K*d := by
      apply (degree_induce_le (G:=J) U v).trans
      apply (degree_induce_le (G:=G) S v.1).trans
      have hmemb := v.1.2
      simpa [S,X] using hmemb
    have hd' := hreg G' d (by omega) (fun v => ⟨hmin v, hmax v⟩) hbi' hfr'
    have hUc : Fintype.card U ≤ n := by
      have hSc : Fintype.card S ≤ n := by simpa [hv] using S.card_le_univ
      exact (Fintype.card_coe U ▸ U.card_le_univ).trans hSc
    have hd'₁ : (d:ℝ) ≤ |C₀| * (n:ℝ)^β := by
      apply hd'.trans
      gcongr
      · exact le_abs_self _
      · exact hUc
    have h₈ : (E:ℝ) ≤ 8*((n:ℝ)*d) := by exact_mod_cast hd8
    have hCa : 8*|C₀| ≤ C := by dsimp only [C]; linarith [show 0 ≤ (M:ℝ) by positivity]
    apply hbad.not_ge
    calc
      _ ≤ 8*((n:ℝ)*d) := h₈
      _ ≤ 8*((n:ℝ)*(|C₀| * (n:ℝ)^β)) := by gcongr
      _ = 8*|C₀| * ((n:ℝ)^(1+β)) := by rw [Real.rpow_add hn', Real.rpow_one]; ring
      _ ≤ C*(n:ℝ)^(1+β) := by gcongr

/-- It suffices to bound degrees in all bounded-ratio bipartite free graphs. -/
theorem isBigO_extremalNumber_of_almost_regular {W : Type*} (H : SimpleGraph W) {β : ℝ}
    (hb : 0 < β) (hreg : DegreeBound H β) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n:ℝ)^(1+β)) := by
  obtain ⟨C,hC,hm⟩ := bound_bipartite H hb hreg
  refine Asymptotics.IsBigO.of_bound (2*C) (Filter.Eventually.of_forall ?_)
  intro n
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg H (by positivity)).mpr
  intro G _ hfr
  obtain ⟨B, hB,hle,hbi,he⟩ := exists_bipartite_sub G
  have hfr' : H.Free B := fun h => hfr (h.trans (IsContained.of_le hle))
  have h1 := hm B hbi hfr'
  have h2 : (G.edgeFinset.card : ℝ) ≤ 2*(B.edgeFinset.card:ℝ) := by exact_mod_cast he
  nlinarith

end Erdos571.Regular
