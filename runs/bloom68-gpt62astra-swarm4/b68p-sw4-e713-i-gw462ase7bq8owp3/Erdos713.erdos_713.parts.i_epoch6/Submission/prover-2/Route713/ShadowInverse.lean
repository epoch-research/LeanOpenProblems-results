import Submission.Route713.ShadowCover
import Submission.Route713.ShadowGeometry
import Submission.Route713.ShadowChart

/-! # The unit-shadow inverse for an ordinary split-Fano-free graph

Small aggregate ordered codegree excess suffices. On square vertex orders
`q²` with `q = 3 * 2^j`, it forbids approach to the unit-shadow leading edge
coefficient. No pointwise bound on codegrees or global linearity is assumed.
-/

namespace Route713.Robust
open Finset SimpleGraph BoolChart713
open scoped Classical

/-- Quantitative transfer through strong flats to one partial Latin chart. -/
theorem unit_chart_count {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q D : ℕ) (hn : Fintype.card V = q^2) (hD : D ≤ 2*q) (hd : ∀ v, G.degree v ≤ D)
    (hf : NonFano.B.Free G) : ∃ L : PartialLatin (Fin D),
    q^8 ≤ q^2*D^3*L.properCount + 1000000*(badMass G*q^4 + q^7) := by
  obtain ⟨s,hs,hsCard⟩ := safe_cover_sq G q D hn hD hd
  let good : Finset (Corner V) := univ.filter (StrongFlat G)
  have hu : (univ : Finset (Corner V)) ⊆ good ∪ s := by
    intro u _
    by_cases hx : u ∈ s
    · exact mem_union_right _ hx
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,strongFlat_of_safe hf (hs u hx)⟩)
  obtain ⟨L,hL⟩ := exists_chart_strongCount_le G D hd
  rw [hn] at hL
  refine ⟨L,?_⟩
  calc
    q^8 = #(univ : Finset (Corner V)) := by simp only [card_univ,Corner,Fintype.card_fun,Fintype.card_fin,hn]; ring
    _ ≤ #(good ∪ s) := card_le_card hu
    _ ≤ #good + #s := card_union_le ..
    _ ≤ _ := Nat.add_le_add hL hsCard

private noncomputable def tau : ℝ := 1 / 10^18

private lemma chart_comparison {q D C B : ℝ} (hq : 1 ≤ q) (hD : q ≤ D) (hD' : D ≤ (1+tau)*q)
    (hb : B ≤ tau*q^4) (hlarge : 1 ≤ tau*q) (hh : q^8 ≤ q^2*D^3*C + 1000000*(B*q^4+q^7)) :
    (1-(1/1000:ℝ)^3)*D^3 ≤ C := by
  have hp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hpD := hp.trans_le hD
  have herr : 1000000*(B*q^4+q^7) ≤ (2000000*tau)*q^8 := by
    nlinarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ q^4 by positivity),
      mul_le_mul_of_nonneg_right hlarge (show 0 ≤ q^7 by positivity)]
  have hpow : D^6 ≤ (1+tau)^6 * q^6 := (pow_le_pow_left₀ hpD.le hD' 6).trans_eq (mul_pow ..)
  have hstrong : (1-(1/1000:ℝ)^3) * (1+tau)^6 + 2000000*tau < 1 := by norm_num [tau]
  by_contra! hn
  have hbad := mul_lt_mul_of_pos_left hn (show 0 < q^2*D^3 by positivity)
  let k : ℝ := 1-(1/1000:ℝ)^3
  have hkn : 0 ≤ k := by norm_num [k]
  apply (lt_irrefl (q^8))
  calc
    q^8 ≤ q^2*D^3*C + 1000000*(B*q^4+q^7) := hh
    _ < q^2*D^3*(k*D^3) + 2000000*tau*q^8 := add_lt_add_of_lt_of_le hbad herr
    _ = (q^2*k)*D^6 + 2000000*tau*q^8 := by ring
    _ ≤ (q^2*k)*((1+tau)^6*q^6) + 2000000*tau*q^8 := by gcongr
    _ = (k*(1+tau)^6 + 2000000*tau)*q^8 := by ring
    _ < 1*q^8 := mul_lt_mul_of_pos_right hstrong (pow_pos hp 8)
    _ = q^8 := one_mul _

private lemma arithmetic_gap {q D : ℕ} (hq : 0 < q) (hD : q ≤ D) (hD' : (D:ℝ) ≤ (1+tau)*q)
    (j r : ℕ) (he : q = 3*2^j) : ¬ |(2:ℝ)^r/D-1| ≤ 14*(1/1000:ℝ) := by
  intro ha
  have hp : 0 < (D:ℝ) := Nat.cast_pos.mpr (hq.trans_le hD)
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  have hl' := (le_div_iff₀ hp).mp (show 1-14*(1/1000:ℝ) ≤ 2^r/D by linarith)
  have hu' := (div_le_iff₀ hp).mp (show (2:ℝ)^r/D ≤ 1+14*(1/1000:ℝ) by linarith)
  have hD'' : (q:ℝ) ≤ D := Nat.cast_le.mpr hD
  have hq' : (q:ℝ) = 3*(2:ℝ)^j := by exact_mod_cast he
  have hp' : 0 < (2:ℝ)^j := by positivity
  rcases le_or_gt r (j+1) with small|big
  · have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) small
    rw [pow_succ] at h
    linarith only [h,hp',hl',hq',hD'']
  · have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show j+2 ≤ r by omega)
    rw [pow_succ, pow_succ] at h
    norm_num [tau] at hD'
    linarith only [h,hp',hu',hq',hD']

/-- **Robust binary-order gap.** At each sufficiently large square order with
`sqrt(n)=3*2^j` the two small-error tests are inconsistent in every ordinary
`B`-free graph. The error and the threshold are independent of `j` and of the
graph. `excess` sums `(λ−1)₊` on ordered pairs of distinct labels. -/
theorem unitShadow_gap : ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ q ≥ N,
    (∃ j : ℕ, q = 3*2^j) → ∀ G : SimpleGraph (Fin (q^2)), NonFano.B.Free G →
      (excess G : ℝ) ≤ ε*(q:ℝ)^4 → (1-ε)*(q:ℝ)^3 ≤ 2*(G.edgeFinset.card:ℝ) → False := by
  obtain ⟨ε,hε,N,hN⟩ := exists_trim (show 0 < tau by norm_num [tau])
  refine ⟨ε,hε,max N (10^18),?_⟩
  intro q hq hj G hfree he hdens
  obtain ⟨j,hj⟩ := hj
  obtain ⟨H,hle,D,hD,hd,hd',hm⟩ := hN q ((le_max_left ..).trans hq) G he hdens
  have hf : NonFano.B.Free H := fun hc ↦ hfree (hc.trans (show H ⊑ G from ⟨Copy.ofLE _ _ hle⟩))
  have hqh : (10:ℝ)^18 ≤ q := by exact_mod_cast ((le_max_right N (10^18)).trans hq)
  have hq₀ : 0 < q := Nat.cast_pos.mp (by linarith : (0:ℝ) < q)
  have hlarge : 1 ≤ tau*(q:ℝ) := by dsimp [tau]; linarith
  have hq' : (1:ℝ) ≤ q := by linarith
  have hD₂ : D ≤ 2*q := by
    have hr := mul_le_mul_of_nonneg_right (show 1+tau ≤ 2 by norm_num [tau]) (Nat.cast_nonneg q : (0:ℝ) ≤ q)
    exact_mod_cast hd.trans hr
  obtain ⟨L,hL⟩ := unit_chart_count H q D (Fintype.card_fin _) hD₂ hd' hf
  have hh : (q:ℝ)^8 ≤ (q:ℝ)^2*(D:ℝ)^3*(L.properCount:ℝ)+1000000*((badMass H:ℝ)*(q:ℝ)^4+(q:ℝ)^7) := by
    exact_mod_cast hL
  have hl := chart_comparison hq' (Nat.cast_le.mpr hD) hd hm hlarge hh
  let : Nonempty (Fin D) := ⟨⟨0,hq₀.trans_le hD⟩⟩
  obtain ⟨r,hr⟩ := order_of_properCount_cube L (show (0:ℝ) ≤ 1/1000 by norm_num) le_rfl (by simpa only [Fintype.card_fin] using hl)
  exact arithmetic_gap hq₀ hD hd j r hj (by simpa only [Fintype.card_fin] using hr)

#print axioms unitShadow_gap
end Route713.Robust
