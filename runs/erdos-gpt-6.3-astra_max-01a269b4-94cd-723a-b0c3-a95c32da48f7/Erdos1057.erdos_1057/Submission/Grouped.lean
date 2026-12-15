import Submission.SecondBound
import Submission.GapFiber

/-! # Bounding the outer coefficient norm

The discarded factorization of `e` has at most `τ(e)` choices. The label
`q` is a divisor of the difference of the original columns. Thus even if
the interval for q is omitted one gets an `N²R` estimate up to logarithms.
-/

namespace Erdos1057.Dispersion
open Finset
noncomputable section

structure Limits (D : Finset Outer) (N R : ℕ) : Prop where
  pos : ∀ u ∈ D, 0 < u.2 ∧ 0 < u.1.1.1 ∧ 0 < u.1.1.2 ∧ 0 < u.1.2
  size : ∀ u ∈ D, u.1.1.1 ≤ N ∧ u.1.1.2 ≤ N ∧ u.1.2 ≤ R

namespace Limits
variable {D : Finset Outer} {N R : ℕ} (h : Limits D N R)

def slice (D : Finset Outer) (s : Key) := D.filter fun u => off u.1 u.2 ∧ key u = s

def validPart (D : Finset Outer) := D.filter fun u => off u.1 u.2

def columns (u : Outer) : NPair := pair u.1.1.1 u.1.1.2

def subPart (D : Finset Outer) (r : ℕ) := (validPart D).filter fun u => u.1.2.natAbs = r

include h

lemma same (s : Key) (u : Outer) (hu : u ∈ slice D s) :
    0 < u.1.2 ∧ u.1.1.1 = s.1.1 ∧ u.1.1.2 * u.1.2 = s.1.2 ∧
    0 < s.1.2 ∧ s.2.1 ≠ 0 ∧ u.2 * s.2.1 = u.1.1.2 - u.1.1.1 := by
  obtain ⟨hd,ho,rfl⟩ := mem_filter.mp hu
  obtain ⟨_,_,hn,hr⟩ := h.pos u hd
  exact ⟨hr,rfl,rfl,mul_pos hn hr,firstLag_ne_zero ho,Int.mul_ediv_cancel' ho.2⟩

lemma slice_le (s : Key) : ((slice D s).card : ℝ) ≤ τ s.1.2.natAbs := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun u => u.1.2.natAbs)
  · intro u hu
    obtain ⟨_,_,he,hp,_⟩ := h.same s u hu
    refine Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr ?_,by omega⟩
    rw [← he]; exact dvd_mul_left ..
  · intro u hu v hv he
    dsimp only at he
    obtain ⟨hr,hd,hc,_,hf,hq⟩ := h.same s u hu
    obtain ⟨hr',hd',hc',_,_,hq'⟩ := h.same s v hv
    have er : u.1.2 = v.1.2 := by omega
    rw [er] at hc
    have ec := mul_right_cancel₀ hr'.ne' (hc.trans hc'.symm)
    have ed := hd.trans hd'.symm
    rw [ec,ed] at hq
    exact Prod.ext (Prod.ext (Prod.ext ed ec) er) (mul_right_cancel₀ hf (hq.trans hq'.symm))

lemma first_le {Z : Finset Pair} (V : Frame Z) (b : Outer → ℝ) :
    V.first D b ≤ ∑ u ∈ validPart D, τ (u.1.1.2*u.1.2).natAbs * b u ^ 2 := by
  let f (u : Outer) := τ (u.1.1.2*u.1.2).natAbs * b u ^ 2
  have he : ∑ s ∈ V.S, ∑ u ∈ slice D s, f u =
      ∑ u ∈ validPart D with key u ∈ V.S, f u := by
    simpa only [validPart,slice,filter_filter] using
      sum_fiberwise_eq_sum_filter (validPart D) V.S key f
  have hl : (∑ u ∈ validPart D with key u ∈ V.S, f u) ≤ ∑ u ∈ validPart D, f u :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
      mul_nonneg (tau_nonneg _) (sq_nonneg _)
  rw [← he] at hl
  refine le_trans ?_ hl
  refine sum_le_sum fun s _ => ?_
  have h₀ : 0 ≤ ∑ u ∈ slice D s, b u^2 := sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans sq_sum_le_card_mul_sum_sq
    ((mul_le_mul_of_nonneg_right (h.slice_le s) h₀).trans (le_of_eq ?_))
  rw [mul_sum]
  exact sum_congr rfl fun u hu => by unfold f; rw [(h.same s u hu).2.2.1]

lemma nearby (r : ℕ) (u : Outer) (hu : u ∈ subPart D r) : close N N (columns u) := by
  obtain ⟨hd,ho⟩ := mem_filter.mp (mem_filter.mp hu).1
  obtain ⟨_,hx,hy,_⟩ := h.pos u hd
  obtain ⟨ha,hb,_⟩ := h.size u hd
  exact close_of_bounds hx hy ha hb (sub_ne_zero.mpr ho.1) (abs_le.mpr (by constructor <;> omega))

lemma count (r : ℕ) {p : NPair} (hp : close N N p) :
    ((fiber (subPart D r) columns p).card : ℝ) ≤ 1 * (p.1.gcd p.2 * height p^1) := by
  have hc : (fiber (subPart D r) columns p).card ≤ (gap p).divisors.card := by
    apply card_le_card_of_injOn (fun u => u.2.natAbs)
    · intro u hu
      obtain ⟨hu',rfl⟩ := mem_fiber.mp hu
      obtain ⟨hd,ho⟩ := mem_filter.mp (mem_filter.mp hu').1
      obtain ⟨_,hx,hy,_⟩ := h.pos u hd
      refine Nat.mem_divisors.mpr ⟨?_,(mem_Ioc.mp hp.2.2).1.ne'⟩
      rw [columns,pair_gap hx hy,Int.natAbs_dvd_natAbs]
      exact (dvd_neg.mp (by rw [neg_sub];exact ho.2))
    · intro u hu v hv he
      dsimp only at he
      obtain ⟨hu',h₁⟩ := mem_fiber.mp hu
      obtain ⟨hv',h₂⟩ := mem_fiber.mp hv
      obtain ⟨hq,hx,hy,hr⟩ := h.pos _ (mem_filter.mp (mem_filter.mp hu').1).1
      obtain ⟨hq',hx',hy',hr'⟩ := h.pos _ (mem_filter.mp (mem_filter.mp hv').1).1
      have e₁ := (mem_filter.mp hu').2
      have e₂ := (mem_filter.mp hv').2
      obtain ⟨hx₁,hy₁⟩ := pair_eq hx hy h₁
      obtain ⟨hx₂,hy₂⟩ := pair_eq hx' hy' h₂
      exact Prod.ext (Prod.ext (Prod.ext (hx₁.trans hx₂.symm) (hy₁.trans hy₂.symm))
        (by omega)) (by omega)
  have hg : 1 ≤ (p.1.gcd p.2:ℝ) := by
    exact_mod_cast (show 1 ≤ p.1.gcd p.2 from Nat.gcd_pos_of_pos_left p.2 (mem_Ioc.mp hp.1).1)
  rw [one_mul,pow_one]
  exact le_trans (show _ ≤ τ (gap p) from Nat.cast_le.mpr hc)
    ((height_gap p).trans (le_mul_of_one_le_left (zero_le_one.trans hp.height_one) hg))

lemma inner {k r : ℕ} {C : ℝ} (hc : 0 ≤ C) (b : Outer → ℝ)
    (hb : ∀ u ∈ D, |b u| ≤ C * (τ u.1.1.1.natAbs * τ u.1.1.2.natAbs * τ u.1.2.natAbs)^k)
    (u : Outer) (hu : u ∈ subPart D r) :
    τ (u.1.1.2*u.1.2).natAbs * b u^2 ≤ (C^2 * τ r^(k*2+1)) * height (columns u)^(2*k*2+1) := by
  obtain ⟨hu',hr⟩ := mem_filter.mp hu
  have hd := (mem_filter.mp hu').1
  let w := height (columns u)
  have hw : 0 ≤ w := zero_le_one.trans (h.nearby _ _ hu).height_one
  have hr0 := tau_nonneg r
  have ha : τ u.1.1.1.natAbs ≤ w := height_fst (columns u)
  have ha' : τ u.1.1.2.natAbs ≤ w := height_snd (columns u)
  have he : τ (u.1.1.2*u.1.2).natAbs ≤ w * τ r := by
    rw [Int.natAbs_mul,hr]
    exact (tau_mul ..).trans (mul_le_mul_of_nonneg_right ha' hr0)
  have hl : |b u| ≤ C * (w^2 * τ r)^k := by
    refine (hb u hd).trans ?_
    rw [hr,sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold τ; positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul ha ha' (tau_nonneg _) hw) hr0) _) hc
  rw [← sq_abs]
  refine (mul_le_mul he (pow_le_pow_left₀ (abs_nonneg _) hl 2) (sq_nonneg _)
    (mul_nonneg hw hr0)).trans (le_of_eq ?_)
  change w*τ r * (C * (w^2 * τ r)^k)^2 = (C^2 * τ r^(k*2+1)) * w^(2*k*2+1)
  rw [pow_succ (τ r) (k*2),pow_succ w (2*k*2),pow_mul,pow_mul,pow_mul w 2 k]
  ring

/-- With inputs supported up to `N` and split factors up to `R`,
the coefficient norm is `O(C² N² R log^J(NR))` independently of the
first lag range and of the q range. -/
theorem estimate {Z : Finset Pair} (V : Frame Z) {k : ℕ} {C : ℝ}
    (hc : 0 ≤ C) (b : Outer → ℝ)
    (hb : ∀ u ∈ D, |b u| ≤ C * (τ u.1.1.1.natAbs * τ u.1.1.2.natAbs * τ u.1.2.natAbs)^k) :
    V.first D b ≤ (C^2 * ((R:ℝ) * (1+Real.log R)^(2^(k*2+1)))) *
      pairCost N N (1+(2*k*2+1)) := by
  have hr : ∀ u ∈ validPart D, u.1.2.natAbs ∈ Ioc 0 R := by
    intro u hu
    have hd := (mem_filter.mp hu).1
    have h₁ := (h.pos u hd).2.2.2
    have h₂ := (h.size u hd).2.2
    rw [mem_Ioc]; omega
  have ht : 0 ≤ pairCost N N (1+(2*k*2+1)) := by
    have := Real.log_natCast_nonneg N
    unfold pairCost; positivity
  refine (h.first_le V b).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (tau_moment R (k*2+1)) (sq_nonneg C)) ht))
  rw [← sum_fiberwise_of_maps_to (s := validPart D) (t := Ioc 0 R)
    (g := fun u => u.1.2.natAbs) hr,mul_sum,sum_mul]
  refine sum_le_sum fun r _ => ?_
  rw [← one_mul (C^2 * _)]
  have hh := tau_nonneg r
  refine fiber_bound (by positivity) zero_le_one le_rfl (subPart D r) columns _ (h.nearby r) ?_
    (h.inner hc b hb)
  intro p hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  exact h.count r (h.nearby _ _ hu)

end Limits
end
end Erdos1057.Dispersion
