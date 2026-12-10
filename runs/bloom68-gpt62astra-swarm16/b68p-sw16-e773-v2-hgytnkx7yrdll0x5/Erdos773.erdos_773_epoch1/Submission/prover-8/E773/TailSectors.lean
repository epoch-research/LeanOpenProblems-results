import Submission.E773.SmallGcd5
import Submission.E773.TailOverlap
import Submission.E773.TailPrice
import Submission.E773.TailPairing

/-! Three-sector Cartesian scattering estimate for actual residue spectral tails. -/
noncomputable section
namespace E773.TailSectors
open Finset E773 E773.CycleGaps
open scoped BigOperators ComplexConjugate

abbrev slots (t : Triple) : Fin 4 → ℤ := ![h1 t, h2 t, h3 t, h4 t]

/-- Use the natural `maxPair` cutoff directly, including pairs involving the dependent fourth gap. -/
theorem good (N D : ℕ) (s : ℝ) (hs : 0 < s) (q : ℤ → ℕ) [∀ h, NeZero (q h)]
    (T : (h : ℤ) → ZMod (q h) → ℂ) (β : ℤ → ℝ) (t : Triple)
    (hgood : TailPrice.maxPair q t ≤ D) (hperiod : (∏ i, q (slots t i))^2 ≤ N) :
    ‖complete N β (fun h z => CombLift.tailTable s (T h) (z : ZMod (q h))) t‖ ≤
      (D : ℝ)^6 * s^4 * (3*(N : ℝ)+1) := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := TailPrice.maxPair_le_iff_six.mp hgood
  have hg (i j : Fin 4) (hne : i ≠ j) : ((q (slots t i)).gcd (q (slots t j)) : ℝ) ≤ D := by
    apply Nat.cast_le.mpr
    fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | assumption | (rw [Nat.gcd_comm]; assumption)
  have H := SmallGcd5.icc_cycle_threeN q (fun h => CombLift.tailTable s (T h)) (slots t) (shift t)
    (lo N t) (hi N t) (freq β t) N hg (fun i j => (TailPairing.norm_coeff_tail_lt _ hs j).le)
    (card_interval_le N t) hperiod
  simp only [complete, interval, term, mul_assoc] at H ⊢
  exact H

/-- The overlap price and the four RMS factors used in `TailPairing` on the literal complete cycle. -/
theorem overlap (N : ℕ) (q : ℤ → ℕ) [∀ h, NeZero (q h)] (R : (h : ℤ) → ZMod (q h) → ℂ)
    (β : ℤ → ℝ) (t : Triple)
    (hQ : TailOverlap.lcm4 (q (h1 t)) (q (h2 t)) (q (h3 t)) (q (h4 t)) ≤ 2*N+1) :
    ‖complete N β (fun h z => R h (z : ZMod (q h))) t‖ ≤
      2*((2*N+1 : ℕ) : ℝ) * TailPrice.price q t * CombLift.rms (R (h1 t)) *
        CombLift.rms (R (h2 t)) * CombLift.rms (R (h3 t)) * CombLift.rms (R (h4 t)) := by
  have H := TailOverlap.icc_norm_sum_le (fun r => conj (R (h1 t) r)) (R (h2 t)) (R (h3 t))
    (fun r => conj (R (h4 t) r)) 0 (shift t) 0 (shift t) (lo N t) (hi N t) (2*N+1)
    (card_interval_le N t) hQ (fun z => e (freq β t * (z : ℝ)))
    (fun z _ => (Complex.norm_exp_ofReal_mul_I _).le)
  simpa [complete, interval, term, TailPrice.price, h1, h2, h3, TailOverlap.rms, CombLift.rms, CombLift.meanSq] using H

lemma filled_sub_triples (N : ℕ) (I : Finset ℤ) : filled N I ⊆ TailPrice.triples I :=
  fun _ ht => TailPrice.mem_triples.mpr (mem_filter.mp ht).2

lemma slots_mem {N : ℕ} {I : Finset ℤ} {t : Triple} (ht : t∈filled N I) (i : Fin 4) : slots t i∈I := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_filter.mp ht).2
  fin_cases i <;> assumption

private lemma lcm4_le_prod {a b c d : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    TailOverlap.lcm4 a b c d ≤ a*b*c*d :=
  (Nat.lcm_le_mul (Nat.lcm_pos (Nat.lcm_pos ha hb) hc) hd).trans <| Nat.mul_le_mul_right d <|
    (Nat.lcm_le_mul (Nat.lcm_pos ha hb) hc).trans (Nat.mul_le_mul_right c (Nat.lcm_le_mul ha hb))

/-- The four periods and their joint period fit comfortably inside the scale for
all physically admissible `q≤Y⁴`, even if inactive periods elsewhere are arbitrary. -/
theorem periods {Y : ℕ} (hY : 0<Y) (q : ℤ→ℕ) [∀h, NeZero (q h)] {I : Finset ℤ}
    (hq : ∀h∈I, q h ≤ Y^4) {t : Triple} (ht : t∈filled (rootN Y) I) :
    (∏ i, q (slots t i))^2 ≤ rootN Y ∧
      TailOverlap.lcm4 (q (h1 t)) (q (h2 t)) (q (h3 t)) (q (h4 t)) ≤ 2*rootN Y+1 := by
  have hQ : (∏ i, q (slots t i)) ≤ Y^16 := calc
    _ ≤ ∏ _i : Fin 4, Y^4 := prod_le_prod' fun i _ => hq _ (slots_mem ht i)
    _ = _ := by simp [←pow_mul]
  refine ⟨(pow_le_pow_left' hQ 2).trans ?_,?_⟩
  · rw [←pow_mul]; exact Nat.pow_le_pow_right hY (by decide)
  · have hprod : TailOverlap.lcm4 (q (h1 t)) (q (h2 t)) (q (h3 t)) (q (h4 t)) ≤ ∏ i, q (slots t i) := by
      rw [Fin.prod_univ_four]; exact lcm4_le_prod (NeZero.pos _) (NeZero.pos _) (NeZero.pos _) (NeZero.pos _)
    exact ((hprod.trans hQ).trans (Nat.pow_le_pow_right hY (by decide : 16 ≤ 100))).trans (by unfold rootN; omega)

/-- Trivial bound on a cycle in the rare huge-gcd sector. -/
theorem large (N : ℕ) (R : ℤ→ℤ→ℂ) (β : ℤ→ℝ) (t : Triple) {C : ℝ} (hC : 0≤C)
    (hR : ∀ i : Fin 4, ∀ z, ‖R (slots t i) z‖≤C) :
    ‖complete N β R t‖ ≤ (2*(N:ℝ)+1)*C^4 := by
  calc
    _ ≤ ∑ z∈interval N t, ‖e (freq β t * (z:ℝ)) * term R t z‖ := norm_sum_le ..
    _ ≤ ∑ _z∈interval N t, C^4 := by
      apply sum_le_sum; intro z _
      simp only [term,e,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_conj,one_mul]
      calc _ ≤ C*C*C*C := by gcongr <;> first | exact hR 0 _ | exact hR 1 _ | exact hR 2 _ | exact hR 3 _
           _ = _ := by ring
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact_mod_cast card_interval_le N t

/-- Sum the three pointwise estimates; actual gaps in the mapper need not be
uniformly distributed, just the one-row absolute rarity condition `RareOn`. -/
theorem sector_sum {N Y D G J : ℕ} {I : Finset ℤ} {q : ℤ→ℕ} {C : ℝ}
    (hr : TailPrice.RareOn I q C J Y) (hC : 1≤C) (hI : I.card≤J) (hq : ∀h∈I, 0<q h)
    (hD : 0<D) (hDG : D≤G) (hGY : G^2≤Y) (F : Triple→ℝ) {U V W : ℝ}
    (hU : 0≤U) (hV : 0≤V) (hW : 0≤W)
    (hg : ∀t∈filled N I, TailPrice.maxPair q t ≤ D → F t ≤ U)
    (hm : ∀t∈filled N I, F t ≤ V * TailPrice.price q t)
    (hh : ∀t∈filled N I, F t ≤ W) :
    ∑ t∈filled N I, F t ≤ U*(J:ℝ)^3 +
      V*(4*C^2*(J:ℝ)^3*(3+Real.log Y)/Real.sqrt D) + W*(6*C*(J:ℝ)^3*(1/(G:ℝ)+1/(Y:ℝ))) := by
  classical
  let S := TailPrice.triples I
  let P (t : Triple) := D < TailPrice.maxPair q t ∧ TailPrice.maxPair q t ≤ G
  let Q (t : Triple) := G < TailPrice.maxPair q t
  let cap (t : Triple) := U + (if P t then V*TailPrice.price q t else 0) + (if Q t then W else 0)
  have hc₀ t : 0≤cap t := by dsimp only [cap]; positivity [TailPrice.price_nonneg q t]
  have hc t (ht:t∈filled N I) : F t ≤ cap t := by
    dsimp only [cap,P,Q]
    have h₀ := mul_nonneg hV (TailPrice.price_nonneg q t)
    by_cases h : TailPrice.maxPair q t ≤ D
    · simp [not_lt_of_ge h,not_lt_of_ge (h.trans hDG),hg t ht h]
    · by_cases h' : TailPrice.maxPair q t ≤ G
      · simp [lt_of_not_ge h,h',not_lt_of_ge h']; linarith only [hm t ht,hU]
      · simp [h',lt_of_not_ge h']; linarith only [hh t ht,hU]
  have heval : (∑ t∈S, cap t) = (S.card:ℝ)*U + V*(∑ t∈TailPrice.middle I q D G, TailPrice.price q t) +
      (TailPrice.huge I q G).card*W := by
    simp only [cap,P,Q,S,sum_add_distrib,←sum_filter,←mul_sum,sum_const,nsmul_eq_mul,TailPrice.middle,TailPrice.huge]
  have hdS : S.card ≤ J^3 := calc
    _ ≤ (TailPrice.cube I).card := card_filter_le ..
    _ ≤ _ := by simp only [TailPrice.cube,card_product]; simpa [pow_succ,mul_assoc] using Nat.mul_le_mul hI (Nat.mul_le_mul hI hI)
  have hl : 0 ≤ Real.log (Y:ℝ) := Real.log_nonneg (by exact_mod_cast (by nlinarith only [hD,hDG,hGY] : 1 ≤ Y))
  have hCr := (zero_le_one.trans hC)
  have hM := TailPrice.middle_sum_le_budget hr hC hI hq hD hDG hGY
  have hH := TailPrice.huge_card_le_budget hr (hD.trans_le hDG)
  calc
    _ ≤ ∑ t∈filled N I, cap t := sum_le_sum hc
    _ ≤ ∑ t∈S, cap t := sum_le_sum_of_subset_of_nonneg (filled_sub_triples ..) fun t _ _ => hc₀ t
    _ = _ := heval
    _ ≤ _ := by
      have hI' : (I.card:ℝ) ≤ J := by exact_mod_cast hI
      calc _ ≤ J^3*U + V*(4*C^2*(J:ℝ)*(J:ℝ)^2*(3+Real.log Y)/Real.sqrt D) +
            6*C*(J:ℝ)^2*(J:ℝ)*(1/(G:ℝ)+1/(Y:ℝ))*W := by
             gcongr
             · exact_mod_cast hdS
             · exact hM.trans (by gcongr)
             · exact hH.trans (by gcongr)
           _ = _ := by ring

/-- Three-sector bound before choosing density budgets. `J` may be an absolute
ambient budget; no relative lower density of the active gap set `I` is needed. -/
def raw (N Y J D G : ℕ) (C s : ℝ) : ℝ :=
  81 * ((3*(N:ℝ)+1)*(D:ℝ)^6*s^4*(J:ℝ)^3 +
    2*(2*(N:ℝ)+1)*3^4*(4*C^2*(J:ℝ)^3*(3+Real.log Y)/Real.sqrt D) +
    (2*(N:ℝ)+1)*(3+9/s)^4*(6*C*(J:ℝ)^3*(1/(G:ℝ)+1/(Y:ℝ))))

/-- Physical scattering: estimated sum of residual comb energies after choosing
one representative per gap, for arbitrary independently signed offsets. -/
theorem scatter {Y J D G : ℕ} (I : Finset ℤ) (q : ℤ→ℕ) [∀h, NeZero (q h)]
    {C s : ℝ} (hr : TailPrice.RareOn I q C J Y) (hC : 1≤C) (hI : I.card≤J)
    (hq : ∀h∈I, q h≤Y^4) (hD : 0<D) (hDG : D≤G) (hGY : G^2≤Y) (hs : 0<s)
    (u v : Wave) (flip : ℤ→Bool) (θ : ℤ→ℝ)
    (hsu : Supported Y u) (hsv : Supported Y v) (hu : UnitBound u) (hv : UnitBound v) :
    (∑ h∈I, CombLift.meanSq (CombLift.tailTable s (CombLift.offsetTable (q h) (flip h) (rootN Y)
      (rootBox Y) (TailPairing.increment u v h) (θ h))))^4 ≤ raw (rootN Y) Y J D G C s := by
  let N := rootN Y
  let T (h : ℤ) := CombLift.offsetTable (q h) (flip h) N (rootBox Y) (TailPairing.increment u v h) (θ h)
  let R (h : ℤ) := CombLift.tailTable s (T h)
  let β := fun h => CombLift.frequency (q h) (flip h) (θ h)
  let F := fun t => ‖complete N β (fun h z => R h (z : ZMod (q h))) t‖
  have hY : 0 < Y := by nlinarith only [hD,hDG,hGY]
  have hN : 0 < rootN Y := pow_pos hY _
  have hc h (hh:h∈I) := TailPairing.offset_caps Y ((hq h hh).trans (Nat.pow_le_pow_right hY (by decide: 4≤100)))
    u v hu hv h (flip h) (θ h) hs
  have hA := TailPairing.offset_energy_fourth Y hN I q u v flip θ s hsu hsv hu hv
  have hV t : 0 ≤ TailPrice.price q t := TailPrice.price_nonneg q t
  change (∑ h∈I, CombLift.meanSq (R h))^4 ≤ 81*∑t∈filled N I,F t at hA
  apply hA.trans
  unfold raw
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤81)
  refine sector_sum hr hC hI (fun h _ => NeZero.pos (q h)) hD hDG hGY F (by positivity) (by positivity) (by positivity) ?_ ?_ ?_
  · intro t ht hgood
    convert good N D s hs q T β t hgood (periods hY q hq ht).1 using 1; ring
  · intro t ht
    have hov := overlap N q R β t (periods hY q hq ht).2
    have H (i : Fin 4) : CombLift.rms (R (slots t i)) ≤ 3 := (hc (slots t i) (slots_mem ht i)).2.2.1
    calc F t ≤ _ := hov
         _ ≤ 2*((2*N+1:ℕ):ℝ)*TailPrice.price q t*3*3*3*3 := by gcongr <;> first | exact H 0 | exact H 1 | exact H 2 | exact H 3 | positivity [hV t]
         _ = _ := by push_cast; ring
  · intro t ht
    exact large N _ β t (by positivity) fun i z => (hc (slots t i) (slots_mem ht i)).2.2.2 _

end E773.TailSectors
#print axioms E773.TailSectors.scatter
#print axioms E773.TailSectors.sector_sum
