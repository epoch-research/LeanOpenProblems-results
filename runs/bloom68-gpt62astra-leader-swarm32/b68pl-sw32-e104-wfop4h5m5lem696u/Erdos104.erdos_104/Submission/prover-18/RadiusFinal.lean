import Submission.RadiusChart
import Submission.RadiusRegular
import Submission.RadiusExceptional

/-! # A rich unit circle hitting an arbitrary reference circle twice

This gives a uniform `o(n²)` bound for this subfamily of Erdős problem 104.  Neither the
center nor the radius of the reference circle is fixed as `n` varies. -/
noncomputable section
open Finset Filter Asymptotics EuclideanGeometry
open scoped EuclideanGeometry
namespace Erdos104.RadiusGeometry

theorem triples_isLittleO (A B : ℕ → Finset ℂ) (r:ℕ→ℝ) (hr:∀n,0<r n)
    (hA : ∀n, (A n).card ≤ n) (hB : ∀n, (B n).card ≤ n)
    (hOn : ∀n a, a∈A n→‖a‖=r n) (hOff : ∀n p, p∈B n→p≠0 ∧ ‖p‖≠r n) :
    (fun n => ((triples ((r n:ℂ)^2) (A n) (B n)).card:ℝ)) =o[atTop] (fun n:ℕ => (n:ℝ)^2) := by
  classical
  let J n (p:ℂ) := p*star p+(r n:ℂ)^2=2
  let U n := (B n).filter (J n)
  let V n := (B n).filter (fun p => ¬J n p)
  have hU := RadiusExceptional.triples_isLittleO A U r hr hA (fun n => (card_filter_le ..).trans (hB n)) hOn
    (fun n p hp => ⟨(hOff n p (mem_filter.mp hp).1).1,(hOff n p (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
  have hV := RadiusRegular.triples_isLittleO A V r hr hA (fun n => (card_filter_le ..).trans (hB n))
    (fun n => RadiusPair.chart_of_norm (r n) (hr n) (A n) (hOn n)) hOn
    (fun n p hp => ⟨(hOff n p (mem_filter.mp hp).1).1,(hOff n p (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
  change (fun n => ((triples ((r n:ℂ)^2) (A n) (U n)).card:ℝ)) =o[atTop] _ at hU
  apply IsBigO.trans_isLittleO _ (hU.add hV)
  apply isBigO_of_le; intro n; change ‖(_ : ℝ)‖ ≤ ‖((triples _ _ _).card:ℝ)+(triples _ _ _).card‖; rw [Real.norm_natCast,Real.norm_of_nonneg (by positivity)]
  exact_mod_cast (show (triples ((r n:ℂ)^2) (A n) (B n)).card≤(triples ((r n:ℂ)^2) (A n) (U n)).card+(triples ((r n:ℂ)^2) (A n) (V n)).card from by
    apply le_trans ?_ (card_union_le ..); apply card_le_card
    rintro ⟨x,p,y⟩ hv; obtain ⟨hx,hp,hy,h⟩ := mem_triples.mp hv
    by_cases he:J n p
    · exact mem_union_left _ (mem_triples.mpr ⟨hx,mem_filter.mpr ⟨hp,he⟩,hy,h⟩)
    · exact mem_union_right _ (mem_triples.mpr ⟨hx,mem_filter.mpr ⟨hp,he⟩,hy,h⟩))

/-- Uniform double-hit bound for circles of *any* reference radius. -/
theorem doubleHit_isLittleO (P : ℕ → Finset ℝ²) (u : ℕ → Sphere ℝ²) (hP : ∀n,(P n).card≤n) :
    (fun n => ((DoubleHit.doubleHitCircles (P n) (u n)).ncard:ℝ)) =o[atTop] (fun n:ℕ => (n:ℝ)^2) := by
  obtain ⟨r,A,B,hr,hA,hB,hOn,hOff,hC⟩ := exists_pos_sequence P u hP
  have h := triples_isLittleO A B r hr hA hB hOn hOff
  have hn : (fun n:ℕ => (2:ℝ)*n) =o[atTop] (fun n:ℕ => (n:ℝ)^2) := by
    simpa only [pow_one] using (isLittleO_pow_pow_atTop_of_lt (𝕜:=ℝ) (by decide : 1<2)).natCast_atTop.const_mul_left 2
  have h1 : (fun _n:ℕ => (1:ℝ)) =o[atTop] (fun n:ℕ => (n:ℝ)^2) := by
    simpa only [pow_zero] using (isLittleO_pow_pow_atTop_of_lt (𝕜:=ℝ) (by decide : 0<2)).natCast_atTop
  apply IsBigO.trans_isLittleO _ ((h.add hn).add h1)
  apply isBigO_of_le; intro n
  change ‖(_ : ℝ)‖ ≤ ‖((triples _ _ _).card:ℝ)+2*(n:ℝ)+1‖
  rw [Real.norm_natCast,Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hC n

/-- Finitary quantifier order: one `N(ε)` works for all source positions and radii. -/
theorem uniform_doubleHit {ε : ℝ} (hε:0<ε) : ∀ᶠ n : ℕ in atTop, ∀ (P:Finset ℝ²), P.card≤n → ∀ (u:Sphere ℝ²),
    ((DoubleHit.doubleHitCircles P u).ncard:ℝ) ≤ ε*(n:ℝ)^2 := by
  classical
  let bad n (v:Finset ℝ² × Sphere ℝ²) := v.1.card≤n ∧ ε*(n:ℝ)^2 < ((DoubleHit.doubleHitCircles v.1 v.2).ncard:ℝ)
  let f (n) : Finset ℝ² × Sphere ℝ² := if H:∃v,bad n v then H.choose else (∅,⟨0,1⟩)
  have hf n : (f n).1.card≤n := by unfold f; split_ifs with h; exacts [h.choose_spec.1,by simp]
  have h := doubleHit_isLittleO (fun n => (f n).1) (fun n => (f n).2) hf
  filter_upwards [isLittleO_iff.mp h hε] with n hn
  intro P hp u; by_contra! h0
  have H : ∃v,bad n v := ⟨(P,u),hp,h0⟩
  have h1 : bad n (f n) := by simp only [f,dif_pos H]; exact H.choose_spec
  exact h1.2.not_ge (by simpa only [Real.norm_natCast,norm_pow] using hn)

end Erdos104.RadiusGeometry
