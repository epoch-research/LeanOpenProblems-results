import Submission.EG.ColorBounds

/-! A threshold fingerprint for a directed list system. For a prescribed `S`
the auxiliary random coloring is on `S` itself, independently of the eventual
use of the fingerprint in a palette cut test. -/
namespace EG.Palette
noncomputable section
open Finset Color

def shadow (V : Vs) (P : ℕ → Vs) (q : ℕ) (I : Vs) : Vs :=
  V.filter fun x => 3*q ≤ (P x ∩ I).card

/-- The seed separates high and low internal list degrees. Only a single
specified color needs to pass the two degree tests, and Markov suffices for
its size. -/
theorem exists_seed (V S : Vs) (P : ℕ → Vs) {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hS : 0 < S.card) (hbudget : 2*(V.card : ℝ)*Real.exp (-(q : ℝ)/8) ≤ 1/2) :
    ∃ I ⊆ S, m * I.card ≤ 4*S.card ∧
      (∀ x ∈ V, 8*(m*q) ≤ (P x ∩ S).card → x ∈ shadow V P q I) ∧
      (∀ x ∈ V, (P x ∩ S).card ≤ m*q → x ∉ shadow V P q I) := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let I (c : S → Fin m) := fiber S c 0
  let T (x : ℕ) := (P x ∩ S).subtype (· ∈ S)
  have ht (x) : (T x).card = (P x ∩ S).card := by
    simp [T,filter_eq_self.mpr (inter_subset_right (s₁ := P x) (s₂ := S))]
  have hcount (x) (c : S → Fin m) : colorCount (T x) 0 c = (P x ∩ I c).card := by
    dsimp only [T,I]
    rw [colorCount_subtype,inter_assoc,inter_eq_right.mpr (fiber_subset ..)]
  let miss (x : ℕ) (c : S → Fin m) := 8*(m*q) ≤ (P x ∩ S).card ∧ (P x ∩ I c).card < 3*q
  let excess (x : ℕ) (c : S → Fin m) := (P x ∩ S).card ≤ m*q ∧ 3*q ≤ (P x ∩ I c).card
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hp (x : ℕ) : prob (fun c => miss x c ∨ excess x c) ≤ 2*Real.exp (-(q : ℝ)/8) := by
    have hc := chernoff_color (T x) (0 : Fin m)
    simp only [Fintype.card_fin, ht] at hc
    let u : ℝ := (P x ∩ S).card / (m : ℝ)
    have missb : prob (miss x) ≤ Real.exp (-(q : ℝ)/8) := by
      by_cases h : 8*(m*q) ≤ (P x ∩ S).card
      · have hμ : 8*(q : ℝ) ≤ u := (le_div_iff₀ hm').mpr (by
          have h' : (8 : ℝ)*(m*q) ≤ (P x ∩ S).card := by exact_mod_cast h
          linarith only [h'])
        refine (prob_mono (Q := fun c => (colorCount (T x) 0 c : ℝ) ≤ u/2) (fun c hbad => ?_)).trans
          (hc.lower_half.trans (Real.exp_le_exp.mpr (by change -u/8 ≤ _; linarith)))
        rw [hcount]; have h' : ((P x ∩ I c).card : ℝ) < 3*q := by exact_mod_cast hbad.2
        linarith
      · simpa [prob,miss,h] using (Real.exp_pos (-(q : ℝ)/8)).le
    have overb : prob (excess x) ≤ Real.exp (-(q : ℝ)/8) := by
      by_cases h : (P x ∩ S).card ≤ m*q
      · have hμ : u ≤ q := (div_le_iff₀ hm').mpr (by simpa [mul_comm] using
            (show ((P x ∩ S).card : ℝ) ≤ m*q by exact_mod_cast h))
        refine (prob_mono (Q := fun c => 2*(q : ℝ) ≤ colorCount (T x) 0 c) (fun c hbad => ?_)).trans
          (hc.upper_double_of_le hμ)
        rw [hcount]; have h' : 3*(q : ℝ) ≤ (P x ∩ I c).card := by exact_mod_cast hbad.2
        linarith
      · simpa [prob,excess,h] using (Real.exp_pos (-(q : ℝ)/8)).le
    exact (prob_or_le ..).trans (by linarith only [missb,overb])
  have his (c : S → Fin m) : (I c).card = colorCount univ 0 c := by
    have hu : (S.subtype (· ∈ S)) = univ := by ext; simp
    rw [← hu,colorCount_subtype,inter_eq_right.mpr (fiber_subset ..)]
  have hb : prob (fun c => 4*S.card < m*(I c).card) ≤ 1/4 := by
    have hs : 0 < (S.card : ℝ) := by exact_mod_cast hS
    have h := prob_le_expect_div (P := fun c => 4*S.card < m*(I c).card)
      (fun c => (colorCount univ (0 : Fin m) c : ℝ)) (fun _ => by positivity)
      (t := 4*S.card/(m : ℝ)) (by positivity) (fun c hc => (div_le_iff₀ hm').mpr (by
        rw [← his]; have h' : 4*(S.card : ℝ) < m*(I c).card := by exact_mod_cast hc
        linarith only [h']))
    rw [expect_colorCount] at h
    simp only [card_univ,Fintype.card_coe,Fintype.card_fin] at h
    refine h.trans_eq ?_; field_simp
  have hall := prob_exists_le_card_mul V _ (fun x _ => hp x)
  have hbad := (prob_or_le _ _).trans (add_le_add hall hb)
  obtain ⟨c,hc⟩ := exists_not_of_prob_lt_one (hbad.trans_lt (by linarith only [hbudget]))
  refine ⟨I c,fiber_subset ..,le_of_not_gt (fun h => hc (.inr h)),?_,?_⟩
  · intro x hx hh
    exact mem_filter.mpr ⟨hx,le_of_not_gt fun h => hc (.inl ⟨x,hx,.inl ⟨hh,h⟩⟩)⟩
  · intro x hx hh hm'
    exact hc (.inl ⟨x,hx,.inr ⟨hh,(mem_filter.mp hm').2⟩⟩)

end
end EG.Palette
