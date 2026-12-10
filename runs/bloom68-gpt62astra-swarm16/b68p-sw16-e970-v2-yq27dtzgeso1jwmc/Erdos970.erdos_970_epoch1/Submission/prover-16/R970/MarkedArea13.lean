import Submission.R970.MarkedCofactor13
import Submission.R970.MarkedScale13
import Submission.R970.MarkedSum13

/-!
# Abundance of admissible signed area on economical rational graphs

The saving `areaGain J t > 0` depends only on the **structural** height exponent
and a lower bound for the harmonic mass of the admissible marks. It precedes every
choice of outer log exponent. The area includes both real half-open window endpoints
and the true `1/|m|` Jacobian.
-/

namespace Erdos970.MarkedSmall
open Finset Filter
open MeasureTheory

/-- Maximum simultaneous mark multiplicity, valid also for the neutral mark `1`. -/
noncomputable def areaCap (J : ℝ) : ℝ := ((max 1 ⌊8*(J+2)/3⌋₊ : ℕ) : ℝ)

theorem areaCap_pos (J : ℝ) : 0 < areaCap J := by
  unfold areaCap
  exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))

/-- Coefficient of the number of eligible magnitudes, before changing variables. -/
noncomputable def areaCountConst (J t : ℝ) : ℝ := (smallScaleEta J / 80) * t / (2 * areaCap J)

/-- The absolute proportional-area coefficient for fixed mark mass and height exponent. -/
noncomputable def areaGain (J t : ℝ) : ℝ := (11/10) * (5/9) * (3/32) * areaCountConst J t

theorem areaGain_pos {J t : ℝ} (hJ : 1 ≤ J) (ht : 0 < t) : 0 < areaGain J t := by
  have he := (smallScaleEta_mem_Ioo hJ).1
  have hcap := areaCap_pos J
  unfold areaGain areaCountConst
  positivity

/-- Admissible mark supply: choose the neutral mark if unaligned marks will be counted
on the prime side, or prime divisors in the specified annulus. -/
abbrev areaMarkSet (S : Finset ℕ) (Q : ℝ) : Prop :=
  S = {1} ∨ ∀ s ∈ S, s.Prime ∧ Q ^ (3/8 : ℝ) < s ∧ (s : ℝ) ≤ Q ^ (2/5 : ℝ)

/-- Uniform count of admissible magnitudes near each allowed product `z`. -/
theorem eventually_eligibleAbs (J : ℝ) (hJ : 1 ≤ J) (t : ℝ) :
    ∀ᶠ Q : ℝ in atTop, ∀ {b e : ℕ} {S F : Finset ℕ} {a R z : ℝ},
      0 < b → 0 < R → (b : ℝ) + |a|/R ≤ Q^J →
      z ∈ Set.Ioc ((b : ℝ)*R*Q/4-a) ((b:ℝ)*R*Q/2-a) → (b:ℝ)*R*Q/32 ≤ |z| →
      (e = 1 ∨ e = 2) → (∀ p ∈ F, p.Prime ∧ (p ≤ b ∨ (p : ℝ) ≤ (2 * Q)^(1/3 : ℝ))) →
      (∀ p ∈ F, ¬p ∣ e) → areaMarkSet S Q → (∀ s ∈ S, ∀ p ∈ F, ¬ p ∣ s) →
      t ≤ ∑ s ∈ S, 1 / (s : ℝ) →
      (areaCountConst J t * (5/9) * eulerV F) * |z| / R ≤
        ((eligibleAbs (alignedIoc F e S 0 (Q^(J+2))) (11/10*R) (9/5*R) z).card : ℝ) := by
  classical
  let η := smallScaleEta J
  have hη := smallScaleEta_mem_Ioo hJ
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp (eventually_roughIoc_lower η hη.1 hη.2.le)
  filter_upwards [eventually_small_graph_scale T₀, eventually_gt_atTop (1:ℝ)] with Q hscale hQ
  intro b e S F a R z hb hR hK hz hcut he hF heF hS hSF ht
  let X := |z|/((9/5)*R)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hfp := fun p hp => (hF p hp).1
  have hmarks : S = {1} ∨ ∀ s ∈ S, s.Prime ∧ Q ^ (3/8 : ℝ) < s :=
    hS.imp_right fun h s hs => ⟨(h s hs).1,(h s hs).2.1⟩
  have h1Q : (1:ℝ) ≤ Q^(2/5:ℝ) := Real.one_le_rpow hQ.le (by norm_num)
  have hbound {s} (hs : s ∈ S) : 1 ≤ s ∧ (s : ℝ) ≤ Q^(2/5:ℝ) := by
    rcases hS with rfl | h
    · simp only [mem_singleton] at hs
      simpa only [hs, Nat.cast_one, le_refl, true_and] using h1Q
    · exact ⟨(h s hs).1.one_le,(h s hs).2.2⟩
  have hscale' := hscale (e := 1) (s := 1) hJ hb hK hz hcut (Or.inl rfl) le_rfl
    (by simpa only [Nat.cast_one] using h1Q)
  have hY : 18/11 * X ≤ Q^(J+2) := hscale'.1
  have hlocal (s : ℕ) (hs : s ∈ S) : let T := X/((e:ℝ)*s); (η/80)*T*eulerV F ≤
      ((roughIoc F T ((18/11)*T)).card : ℝ) := by
    obtain ⟨_, hT, hsave⟩ := hscale hJ hb hK hz hcut he (hbound hs).1 (hbound hs).2
    exact hT₀ _ hT _ hfp (fun p hp => hsave p (hF p hp).2)
  have hepos : 0 < e := by rcases he with rfl | rfl <;> decide
  have hcount := aligned_mass_18_11_prime_or_one (c := η / 80) hfp hepos heF
    hQ hY hmarks hSF hlocal
  let A := alignedIoc F e S X ((18/11)*X)
  let A' := eligibleAbs (alignedIoc F e S 0 (Q^(J+2))) (11/10*R) (9/5*R) z
  have hAX : A ⊆ A' := by
    intro n hn
    obtain ⟨hR',he',hS'⟩ := mem_alignedIoc.mp hn
    obtain ⟨hn0,hnl,hnh,hF'⟩ := mem_roughIoc.mp hR'
    have hn0' : 0 < (n:ℝ) := by exact_mod_cast hn0
    apply mem_eligibleAbs.mpr
    refine ⟨mem_alignedIoc.mpr ⟨mem_roughIoc.mpr ⟨hn0,hn0',hnh.trans hY,hF'⟩,he',hS'⟩, hnl.le, ?_⟩
    calc
      _ ≤ (18/11)*X := hnh
      _ = _ := by dsimp [X]; ring
  have hAcard : (A.card : ℝ) ≤ A'.card := by exact_mod_cast card_le_card hAX
  have hV := (eulerV_pos hfp).le
  have hes : (0 : ℝ) < e := by exact_mod_cast hepos
  have hes' : (e:ℝ) ≤ 2 := by rcases he with rfl | rfl <;> norm_num
  have hη0 : 0 ≤ η := hη.1.le
  have hsum0 : 0 ≤ ∑ s ∈ S, 1/(s:ℝ) := sum_nonneg fun _ _ => by positivity
  have hscale1 : (η/80)*X/2 * eulerV F * t ≤
      (η/80)*X/(e:ℝ) * eulerV F * ∑ s ∈ S, 1/(s:ℝ) := by
    calc
      _ ≤ (η/80)*X/2 * eulerV F * ∑ s ∈ S, 1/(s:ℝ) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hes hes') hV) hsum0
  have hcap := areaCap_pos J
  calc
    _ = ((η/80)*X/2 * eulerV F * t) / areaCap J := by dsimp [areaCountConst, X, η]; ring
    _ ≤ _ := (div_le_iff₀ hcap).mpr (by rw [mul_comm _ (areaCap J)]; exact hscale1.trans (hcount.trans
      (mul_le_mul_of_nonneg_left hAcard hcap.le)))

/-- Completed unconditional signed length bound: the leading constant is fixed before
`Q` or any exterior log-power exponent. -/
theorem eventually_smallGraph_area (J : ℝ) (hJ : 1 ≤ J) (t : ℝ) :
    ∀ᶠ Q : ℝ in atTop, ∀ {b e : ℕ} {S F : Finset ℕ} {a : ℤ} {R : ℝ},
      0 < b → 0 < R → (b:ℝ)+|(a:ℝ)|/R ≤ Q^J → (e=1 ∨ e=2) →
      (∀ p ∈ F, p.Prime ∧ (p ≤ b ∨ (p:ℝ) ≤ (2*Q)^(1/3:ℝ))) → (∀ p ∈ F, ¬p ∣ e) →
      areaMarkSet S Q → (∀ s ∈ S, ∀ p ∈ F, ¬p ∣ s) → t ≤ ∑ s ∈ S, 1/(s:ℝ) →
      areaGain J t * b * R * Q * eulerV F ≤
        ∑ m ∈ smallGraphM F e S Q J, smallGraphLen a b R Q m := by
  filter_upwards [eventually_eligibleAbs J hJ t,eventually_gt_atTop (0:ℝ)] with Q h hQ
  intro b e S F a R hb hR hK he hF heF hS hSF ht
  let A := alignedIoc F e S 0 (Q^(J+2))
  have hA : ∀ m ∈ A, 0 < m := fun m hm => (mem_roughIoc.mp (mem_alignedIoc.mp hm).1).1
  have hlen := small_graph_length_lower (a := (a:ℝ)) (Q := Q) A hA hR
    (show 0 < (b:ℝ)*R*Q by positivity) (fun z hz hcut => h hb hR hK hz hcut he hF heF hS hSF ht)
  rw [smallGraphLen_reindex]
  apply le_trans _ hlen
  unfold areaGain
  exact le_of_eq (by ring)

end Erdos970.MarkedSmall
