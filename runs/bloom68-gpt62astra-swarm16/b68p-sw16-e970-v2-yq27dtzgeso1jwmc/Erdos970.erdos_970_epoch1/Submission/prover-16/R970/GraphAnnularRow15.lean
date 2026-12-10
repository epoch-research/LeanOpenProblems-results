import Submission.R970.GraphAnnular15

/-! # f185 consumer adapters

The integer index `j` maps to the actual site `u + t*(x+P*j)` of a fitted
parent. Separately, the all-prime estimate is stated at `Q/log Q` when the
row uses `N = ⌊Q⌋₊-2`. No density estimate for any prime band is made here.
-/
noncomputable section
namespace Erdos970.GraphAnnular
open Finset Filter GraphSlope
open scoped GraphSlope

/-- Transform the fixed physical labels to the local progression coordinate. -/
def localLabels (u t : ℤ) (r : Labels) : Labels := fun p => (r p - (u : ZMod (p:ℕ))) / (t : ZMod (p:ℕ))

theorem hits_local_iff (u t x : ℤ) (r : Labels) {p : ℕ} (ht : ¬ (p : ℤ) ∣ t) :
    Hits (localLabels u t r) x p ↔ Hits r (u+t*x) p := by
  apply exists_congr; intro hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : (t : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp ht
  change (x : ZMod p) = (r ⟨p,hp⟩ - (u : ZMod p)) / (t : ZMod p) ↔ _
  rw [eq_div_iff hn, Int.cast_add, Int.cast_mul]
  constructor <;> intro h <;> linear_combination h

theorem marked_local_iff (F E : Finset ℕ) (u t x : ℤ) (r : Labels)
    (ht : ∀ p ∈ F ∪ E, ¬ (p : ℤ) ∣ t) :
    MarkedAt F E (localLabels u t r) x ↔ MarkedAt F E r (u+t*x) := by
  have hf {p} (hp : p ∈ F) := hits_local_iff u t x r (ht _ (mem_union_left E hp))
  have he {p} (hp : p ∈ E) := hits_local_iff u t x r (ht _ (mem_union_right F hp))
  constructor
  · rintro ⟨m,p,hp,h⟩; exact ⟨fun q hq h' => m q hq ((hf hq).mpr h'),p,hp,(he hp).mp h⟩
  · rintro ⟨m,p,hp,h⟩; exact ⟨fun q hq h' => m q hq ((hf hq).mp h'),p,hp,(he hp).mpr h⟩

open scoped Classical in
/-- Unweighted sites of the fitted class inside the *global* window. -/
def markedLane (H base modulus : ℤ) (F E : Finset ℕ) (r : Labels) : Finset ℤ :=
  (Icc 1 H).filter fun n => n ≡ base [ZMOD modulus] ∧ MarkedAt F E r n

/-- On a fit, the artificial count is a subcount of the actual marked parent
lane. The congruence `hfit` is only needed on that column. The `+2` in `hH`
accounts for the two offsets `u` and `graphX`, with no endpoint loss in `j`. -/
theorem markCount_le_fitted_lane (N : ℕ) (F E : Finset ℕ) (a b u t base H : ℤ)
    (P : ℕ) (r : Labels) (hP : P.Prime) (hbP : IsCoprime b (P : ℤ))
    (hu : 0 ≤ u) (hut : u < t) (hunit : ∀ p ∈ F ∪ E, ¬ (p : ℤ) ∣ t)
    (hfit : u+t*graphX a b P ≡ base [ZMOD t*(P:ℤ)]) (hH : t*(P:ℤ)*((N:ℤ)+2) ≤ H) :
    markCount N F E a b (localLabels u t r) P ≤ (markedLane H base (t*P) F E r).card := by
  classical
  have ht := hu.trans_lt hut
  have hp : (0:ℤ) < P := by exact_mod_cast hP.pos
  obtain ⟨hx,hxp,_⟩ := (graphX_unique (a:=a) (b:=b) hp hbP).mpr rfl
  apply card_le_card_of_injOn (fun j : ℕ => u+t*site a b P j)
  · intro j hj
    obtain ⟨⟨h1,hN⟩,hm⟩ := mem_markedIndices.mp hj
    have hj' : (0:ℤ) < j := by exact_mod_cast h1
    have hN' : (j:ℤ) ≤ N := by exact_mod_cast hN
    have hpos : 0 < t*site a b P j := mul_pos ht (add_pos_of_nonneg_of_pos hx (mul_pos hp hj'))
    have hhi : u+t*site a b P j ≤ H := calc
      _ ≤ t+t*((P:ℤ) + P*N) := add_le_add hut.le (mul_le_mul_of_nonneg_left
        (add_le_add hxp.le (mul_le_mul_of_nonneg_left hN' hp.le)) ht.le)
      _ ≤ t*(P:ℤ)*((N:ℤ)+2) := by
        nlinarith only [mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ P by omega) ht.le]
      _ ≤ _ := hH
    have hres : u+t*site a b P j ≡ u+t*graphX a b P [ZMOD t*(P:ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-(j:ℤ), by unfold site; ring⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by change 1 ≤ u+t*site a b P j; omega, hhi⟩,hres.trans hfit,
      (marked_local_iff F E u t _ r hunit).mp hm⟩
  · intro i _ j _ hij
    have e := mul_left_cancel₀ ht.ne' (add_left_cancel hij)
    exact_mod_cast (mul_left_cancel₀ hp.ne' (add_left_cancel e) : (i:ℤ) = j)

/-- The precise number of indices in the f185 artificial row. -/
def lengthQ (Q : ℝ) : ℕ := ⌊Q⌋₊ - 2

/-- Only floor and logarithm comparisons; this does not use Mertens. -/
theorem lengthQ_scales {Q : ℝ} (hQ : 6 ≤ Q) :
    2 ≤ lengthQ Q ∧ Real.log Q ≤ 1 + Real.log (lengthQ Q) ∧
    (Q / Real.log Q)/4 ≤ rowScale (lengthQ Q) := by
  have hpos : 0 < Q := by linarith
  have hf : 2 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_num; linarith : (↑(2:ℕ) : ℝ) ≤ Q)
  have hcast : (lengthQ Q : ℝ) = (⌊Q⌋₊ : ℝ) - 2 := by simp [lengthQ, Nat.cast_sub hf]
  have hhalf : Q/2 ≤ (lengthQ Q : ℝ) := by rw [hcast]; linarith only [Nat.lt_floor_add_one Q,hQ]
  have hNQ : (lengthQ Q : ℝ) ≤ Q := by rw [hcast]; linarith only [Nat.floor_le hpos.le]
  have hNpos : 0 < (lengthQ Q : ℝ) := lt_of_lt_of_le (by positivity) hhalf
  have hlogQ : 1 ≤ Real.log Q := (Real.le_log_iff_exp_le hpos).mpr (by linarith only [Real.exp_one_lt_three,hQ])
  have hlogN := Real.log_natCast_nonneg (lengthQ Q)
  have hs : Real.log Q ≤ 1 + Real.log (lengthQ Q) := calc
    _ ≤ Real.log (2*(lengthQ Q:ℝ)) := Real.log_le_log hpos (by linarith only [hhalf])
    _ = Real.log 2 + Real.log (lengthQ Q) := Real.log_mul (by norm_num) hNpos.ne'
    _ ≤ _ := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨by exact_mod_cast (show (2:ℝ) ≤ lengthQ Q by linarith only [hQ,hhalf]),hs,?_⟩
  apply (le_div_iff₀ (show 0 < 1+Real.log (lengthQ Q) by linarith)).mpr
  have hlogpos := zero_lt_one.trans_le hlogQ
  calc
    _ ≤ (Q/Real.log Q/4)*(2*Real.log Q) := mul_le_mul_of_nonneg_left
      (by linarith only [Real.log_le_log hNpos hNQ,hlogQ]) (by positivity)
    _ = Q/2 := by field_simp; ring
    _ ≤ _ := hhalf

/-- f185 normalization, for any core/annulus prime sets supplied by the
client. `κ / log Q ≤ gap` is the only Euler-mass input. In particular the
positive coefficient in front of `(Q/log Q) * #Ps` is independent of `J`. -/
theorem fundamental_f185_largeK (eps : ℝ) (heps : 0 < eps) :
    ∃ J : ℕ, ∀ κ η c : ℝ, 0 < κ → 0 < η → 0 < c →
    ∀ᶠ R : ℝ in atTop, ∀ Q : ℝ, 6 ≤ Q →
    let N := lengthQ Q
    (Real.log R)^2 ≤ (N : ℝ) → ∀ F E : Finset ℕ, (∀ p ∈ F ∪ E, p.Prime ∧ p ≤ N) →
    κ/Real.log Q ≤ gap eps F E →
    ∀ a b : ℤ, 0 < b → IsCoprime a b → (N : ℝ)^(2*J+2) ≤ height R a b → (height R a b)^2 ≤ R →
    ∀ (r : Labels) (Ps : Finset ℕ), PrimeBand R (F ∪ E) Ps →
    let n := markCount N F E a b r
    ((below Ps n ((κ/8)*(Q/Real.log Q))).card : ℝ) ≤ η*R/Real.log R ∧
    (c*R/Real.log R ≤ (Ps.card:ℝ) →
      (κ/16)*(Q/Real.log Q)*Ps.card ≤ ((∑ P ∈ Ps, n P : ℕ) : ℝ) ∧ 0 < ∑ P ∈ Ps, n P) := by
  let J := sieveExponent eps heps
  refine ⟨J,?_⟩; intro κ η c hκ hη hc
  filter_upwards [eventually_marked_largeK eps heps J κ η c hκ hη hc] with R main
  intro Q hQ N hN F E hT hgap a b hb hab hmin hmax r Ps band
  obtain ⟨h2,hlog,hscale⟩ := lengthQ_scales hQ
  have hg := (div_le_div_of_nonneg_left hκ.le (Real.log_pos (by linarith only [hQ])) hlog).trans hgap
  obtain ⟨hbnd,hm⟩ := main N N hN h2 le_rfl F E hT hg a b hb hab hmin hmax r Ps band
  have ht : (κ/8)*(Q/Real.log Q) ≤ (κ/2)*rowScale N := by
    linarith only [mul_le_mul_of_nonneg_left hscale hκ.le]
  refine ⟨le_trans (b := ((below Ps (markCount N F E a b r) ((κ/2)*rowScale N)).card : ℝ)) ?_ hbnd,?_⟩
  · exact_mod_cast card_le_card (fun P h => mem_filter.mpr ⟨(mem_filter.mp h).1,((mem_filter.mp h).2).trans_le ht⟩ :
      below Ps (markCount N F E a b r) ((κ/8)*(Q/Real.log Q)) ⊆ below Ps _ ((κ/2)*rowScale N))
  · intro hdense
    obtain ⟨hlo,hpos⟩ := hm hdense
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [ht] : (κ/16)*(Q/Real.log Q) ≤ (κ/4)*rowScale N)
      (Nat.cast_nonneg Ps.card)).trans hlo,hpos⟩

end Erdos970.GraphAnnular
