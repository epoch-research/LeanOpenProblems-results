import Submission.R970.EulerRosserStep

/-! Euler-scale transport of normalized finite lower-sieve losses. -/
namespace Erdos970.EulerLoss
open MeasureTheory Set LossRosser

noncomputable section

def v : List ℕ → ℝ
  | [] => 1
  | p :: ps => (1 - 1/(p:ℝ)) * v ps

def a (ps : List ℕ) : ℝ := 1 / v ps

def W : List ℕ → Bool → ℝ → ℝ
  | [], _, _ => 0
  | p :: ps, false, S => W ps false S + (1/(p:ℝ)) * W ps true (S - a ps)
  | p :: ps, true, S => W ps true S + (1/(p:ℝ)) *
      (if 3 * a ps ≤ S then min (v ps) (W ps false (S - a ps)) else v ps)

private theorem v_pos {ps : List ℕ} (h : ∀ p∈ps, 1 < p) : 0 < v ps := by
  induction ps with
  | nil => simp [v]
  | cons p ps ih =>
    have hp : (1:ℝ)<p := by exact_mod_cast h p (.head _)
    exact mul_pos (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp))
      (ih fun q hq => h q (.tail _ hq))

private theorem a_pos {ps : List ℕ} (h : ∀ p∈ps, 1 < p) : 0 < a ps := one_div_pos.mpr (v_pos h)

private theorem W_nonneg {ps : List ℕ} (h : ∀ p∈ps, 1 < p) (b : Bool) (S : ℝ) : 0 ≤ W ps b S := by
  induction ps generalizing S b with
  | nil => simp [W]
  | cons p ps ih =>
    have htail : ∀ q∈ps,1<q := fun q hq => h q (.tail _ hq)
    cases b <;> simp only [W]
    · exact add_nonneg (ih htail ..) (mul_nonneg (by positivity) (ih htail ..))
    · split_ifs
      · exact add_nonneg (ih htail ..) (mul_nonneg (by positivity) (le_min (v_pos htail).le (ih htail ..)))
      · exact add_nonneg (ih htail ..) (mul_nonneg (by positivity) (v_pos htail).le)

theorem W_antitone {ps : List ℕ} (h : ∀ p∈ps, 1 < p) (b : Bool) : Antitone (W ps b) := by
  induction ps generalizing b with
  | nil => intro s t _; rfl
  | cons p ps ih =>
    have htail : ∀ q∈ps,1<q := fun q hq => h q (.tail _ hq)
    intro s t hst
    cases b <;> simp only [W] <;> apply add_le_add (ih htail _ hst)
    · gcongr; exact ih htail _ (sub_le_sub_right hst _)
    · gcongr
      split_ifs with h₁ h₂ h₂
      · exact min_le_min_left _ (ih htail _ (sub_le_sub_right hst _))
      · exact min_le_left ..
      · exact False.elim (h₁ (h₂.trans hst))
      · rfl

private theorem splitInt {x b : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioc 0 b)) :
    (∫ u in Ioc 0 x, f u)+(∫ u in Ioc x b, f u) = ∫ u in Ioc 0 b, f u := by
  symm
  nth_rw 1 [← Ioc_union_Ioc_eq_Ioc hx hxb]
  exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hi.mono_set fun _ h => ⟨h.1,h.2.trans hxb⟩)
    (hi.mono_set fun _ h => ⟨hx.trans_lt h.1,h.2⟩)

private theorem atom {x b p c : ℝ} (hx : 0 < x) (hp : 1 < p) (hb : b = x/(1-1/p))
    {f : ℝ→ℝ} (hint : IntegrableOn (fun u => f u/u^2) (Ioc x b))
    (hcp : ∀ u∈Ioc x b, x*c ≤ f u) :
    (1/p)*c ≤ ∫ u in Ioc x b, f u/u^2 := by
  have hp' : 0 < p := zero_lt_one.trans hp
  have hg : 0 < 1-1/p := sub_pos.mpr ((div_lt_one hp').mpr hp)
  have hxb : x ≤ b := by
    rw [hb, le_div_iff₀ hg]; nlinarith [mul_nonneg hx.le (by positivity : 0 ≤ 1 / p)]
  calc
    (1/p)*c = ∫ u in Ioc x b, x*c/u^2 := by
      rw [integral_const_div_sq_Ioc _ hx hxb, hb]
      field_simp [hp'.ne', hx.ne', hg.ne']; ring
    _ ≤ _ := setIntegral_mono_on (integrableOn_const_div_sq_Ioc _ hx) hint measurableSet_Ioc
      fun u hu => div_le_div_of_nonneg_right (hcp u hu) (sq_nonneg u)

private abbrev fLo (n : ℕ) (S u : ℝ) := B (n+1) (S/u-1)
private abbrev fHi (n : ℕ) (S u : ℝ) := extend (L n) (S/u-1)

theorem W_kernel {ps : List ℕ} (h : ∀ p∈ps,1<p) (n : ℕ) (hn : ps.length ≤ n) (S : ℝ) :
    (2*a ps ≤ S → W ps false S ≤ ∫ u in Ioc 0 (a ps), fLo n S u/u^2) ∧
    (a ps ≤ S → W ps true S ≤ ∫ u in Ioc 0 (a ps), fHi n S u/u^2) := by
  induction ps generalizing S n with
  | nil =>
    constructor <;> intro _ <;> simp only [W] <;> apply integral_nonneg <;> intro u
    · exact div_nonneg ((B_kernel _).nonneg _) (sq_nonneg u)
    · exact div_nonneg ((extend_L_kernel _).nonneg _) (sq_nonneg u)
  | cons p ps ih =>
    have ht : ∀ q∈ps,1<q := fun q hq => h q (.tail _ hq)
    have hp : 1 < (p:ℝ) := by exact_mod_cast h p (.head _)
    let x := a ps
    let b := a (p::ps)
    have hx : 0 < x := a_pos ht
    have hb : 0 < b := a_pos h
    have hbx : b = x / (1-1/(p:ℝ)) := by simp only [b,x,a,v,div_eq_mul_inv,mul_inv_rev,one_mul]
    have hp' : 0 < (p:ℝ) := zero_lt_one.trans hp
    have hxb : x ≤ b := by
      rw [hbx, le_div_iff₀ (sub_pos.mpr ((div_lt_one hp').2 hp))]
      nlinarith [mul_nonneg hx.le (by positivity : 0 ≤ 1/(p:ℝ))]
    have hn' : ps.length+1 ≤ n := hn
    cases n with
    | zero => omega
    | succ n =>
      have hn'' : ps.length ≤ n := by omega
      have hs0 : Ioc x b ⊆ Ioc 0 b := fun u hu => ⟨hx.trans hu.1, hu.2⟩
      constructor
      · intro hS
        change 2*b ≤ S at hS
        have hS' : 0 < S := by linarith
        have hskip := (ih ht (n+1) (by omega) S).1 (by change 2*x ≤ S; linarith)
        have hI := integrableOn_B_pullback (n+1+1) hb hS'
        rw [W, ← splitInt hx.le hxb hI]
        apply add_le_add hskip
        apply atom hx hp hbx (hI.mono_set hs0)
        intro u hu
        have hxu : x ≤ u := hu.1.le
        have hu' : 0 < u := hx.trans_le hxu
        have hub := hu.2
        have hSu : u ≤ S-u := by linarith
        have htmp := (ih ht (n+1) (by omega) (S-u)).2 (hxu.trans hSu)
        have hbnd : W ps true (S-x) ≤ B (n+1+1) ((S-u)/u) / u := by
          refine (W_antitone ht _ (sub_le_sub_left hxu S)).trans (htmp.trans ?_)
          have hI' := integrableOn_extend_L_pullback (n+1) hu' (hu'.trans_le hSu)
          exact integral_le_B_succ_of_le_extend_L (n+1) hu' hSu measurableSet_Ioc
            (fun t hh => ⟨hh.1,hh.2.trans hxu⟩) (hI'.mono_set (fun t hh => ⟨hh.1,hh.2.trans hxu⟩)) (fun _ _ => le_rfl)
        have hmul := (le_div_iff₀ hu').1 hbnd
        change x * W ps true (S-x) ≤ fLo (n+1) S u
        calc
          _ ≤ W ps true (S-x)*u := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hxu (W_nonneg ht _ _)
          _ ≤ _ := by simpa [fLo,sub_div, div_self hu'.ne'] using hmul
      · intro hS
        change b ≤ S at hS
        have hS' : 0 < S := hb.trans_le hS
        have hskip := (ih ht (n+1) (by omega) S).2 (hxb.trans hS)
        have hI := integrableOn_extend_L_pullback (n+1) hb hS'
        rw [W, ← splitInt hx.le hxb hI]
        apply add_le_add hskip
        apply atom hx hp hbx (hI.mono_set hs0)
        intro u hu
        have hxu : x ≤ u := hu.1.le
        have hu' : 0 < u := hx.trans_le hxu
        have hub := hu.2
        have h0 : 0 ≤ S/u - 1 := sub_nonneg.mpr ((one_le_div hu').2 (hub.trans hS))
        by_cases hSu : 3*u ≤ S
        · have h2 : 2*u ≤ S-u := by linarith
          have h3 : 3*a ps ≤ S := by change 3*x ≤ S; linarith
          rw [if_pos h3]
          have htmp := (ih ht n hn'' (S-u)).1 (by change 2*x ≤ _;linarith)
          have hbnd : W ps false (S-x) ≤ L (n+1) ((S-u)/u)/u := by
            refine (W_antitone ht _ (sub_le_sub_left hxu S)).trans (htmp.trans ?_)
            have hI' := integrableOn_B_pullback (n+1) hu' (by linarith : 0<S-u)
            exact integral_le_L_succ_of_le_B n hu' h2 measurableSet_Ioc
              (fun t hh => ⟨hh.1,hh.2.trans hxu⟩) (hI'.mono_set (fun t hh => ⟨hh.1,hh.2.trans hxu⟩)) (fun _ _ => le_rfl)
          have hmul := (le_div_iff₀ hu').1 hbnd
          have hext : 2 ≤ S/u-1 := by linarith [(le_div_iff₀ hu').2 (by linarith : 3*u≤S)]
          calc
            _ ≤ x * W ps false (S-x) := mul_le_mul_of_nonneg_left (min_le_right ..) hx.le
            _ ≤ W ps false (S-x)*u := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hxu (W_nonneg ht _ _)
            _ ≤ _ := by simpa [fHi,extend_of_ge hext,sub_div,div_self hu'.ne'] using hmul
        · have hn2 : S/u-1 < 2 := by linarith [(div_lt_iff₀ hu').2 (show S < 3*u by linarith)]
          have hone : extend (L (n+1)) (S/u - 1) = 1 := extend_of_mem_Ico ⟨h0,hn2⟩
          rw [hone]
          have htake : (if 3 * a ps ≤ S then min (v ps) (W ps false (S-a ps)) else v ps) ≤ v ps := by
            split_ifs <;> first | exact min_le_left .. | rfl
          calc
            _ ≤ x * v ps := mul_le_mul_of_nonneg_left htake hx.le
            _ = 1 := by simp [x,a,(v_pos ht).ne']

theorem W_le_two_div {ps : List ℕ} (h : ∀ p∈ps, 1 < p) {S : ℝ} (hS : 2 * a ps ≤ S) :
    W ps false S ≤ 2/S :=
  ((W_kernel h ps.length le_rfl S).1 hS).trans
    (integral_B_succ_pullback_le_two_div ps.length (a_pos h) hS)

end
end Erdos970.EulerLoss
