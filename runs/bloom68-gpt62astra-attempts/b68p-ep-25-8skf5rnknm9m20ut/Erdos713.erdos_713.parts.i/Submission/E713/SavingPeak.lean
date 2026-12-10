import Submission.E713.SavingLog
import Submission.E713.SavingCut

/-! # Maximal attainable first-mass exponent over all disjoint cuts

The set of attainable lower exponents is defined using arbitrary mass/exponent
tolerances; its supremum is itself attainable. A scale strictly above the
supremum has an eventual mass gap uniform over cuts in either orientation.
-/
namespace E713.SavingProof
open Finset Filter SimpleGraph MildProof
open scoped Classical
noncomputable section

/-- A layer in an actual cut of the graph at order `n`. -/
def Hit (G : Hosts) (n : ℕ) (a t : ℝ) : Prop :=
  ∃ (s u : Finset (Fin n)) (k : ℕ), Disjoint s u ∧ 0 < k ∧ k ≤ n ∧
    a ≤ lg n k ∧ t ≤ lg n (mass (cutRel (G n) s u) k)

def Attains (G : Hosts) (a : ℝ) : Prop := ∀ e : ℝ, 0 < e →
  ∃ᶠ n : ℕ in atTop, Hit G n (a-e) (2-e)

lemma attained_of_unsaved {G : Hosts} (h : ¬Saved G) : ∃ a, 0 < a ∧ Attains G a := by
  unfold Saved at h; push Not at h
  obtain ⟨l,hl,h⟩ := h
  refine ⟨l,hl,?_⟩; intro e he
  have he' : 0 < e/4 := by positivity
  have bad := h (e/4) he'
  have both := bad.and_eventually ((eventually_scale he').and (eventually_ge_atTop 3))
  apply both.mono; rintro n ⟨hT,sc,hn⟩
  have h1 : (1:ℝ) < n := by exact_mod_cast sc.hn
  have hp : 0 < tail (G n) ((n : ℝ)^l) := by exact_mod_cast ((Real.rpow_pos_of_pos (by positivity : (0:ℝ)<n) _).trans hT)
  obtain ⟨s,t,k,hd,hk,hkn,ht,hm⟩ := cut_layer (G n) hn hp
  refine ⟨s,t,k,hd,hk,hkn,?_,?_⟩
  · have hlo := (Real.le_logb_iff_rpow_le h1 (by positivity : 0 < 32*(k:ℝ))).mpr ht
    rw [Real.logb_mul (by norm_num) (Nat.cast_pos.mpr hk : (0:ℝ)<k).ne'] at hlo
    have hc := sc.small 32 (by decide); change Real.logb n 32 ≤ e/4 at hc
    change l-e ≤ Real.logb n k; linarith
  · have hlo := (Real.lt_logb_iff_rpow_lt h1 (Nat.cast_pos.mpr hp : (0:ℝ)<_)).mpr hT
    logged hhi := sc; hm
    change 2-e/4 < lg n (tail (G n) ((n:ℝ)^l)) at hlo
    linarith only [hlo,hhi,he]

/-- Uniform upper-scale cap; the deficit can depend on the requested excess.
The two uses of this statement need not use the same deficit. -/
def Capped (G : Hosts) (n : ℕ) (a gap : ℝ) : Prop :=
  ∀ (s t : Finset (Fin n)), Disjoint s t → ∀ k : ℕ, 0 < k → k ≤ n →
    2-gap ≤ lg n (mass (cutRel (G n) s t) k) → lg n k ≤ a

theorem peak {G : Hosts} (h : ¬Saved G) : ∃ a, 0 < a ∧ Attains G a ∧
    ∀ u : ℝ, 0 < u → ∃ gap : ℝ, 0 < gap ∧ ∀ᶠ n : ℕ in atTop, Capped G n (a+u) gap := by
  obtain ⟨l,hl,hatt⟩ := attained_of_unsaved h
  let A := {b : ℝ | Attains G b}
  have hne : A.Nonempty := ⟨l,hatt⟩
  have hbb : BddAbove A := by
    refine ⟨2,?_⟩; intro b hb
    have f := ((hb : Attains G b) 1 (by norm_num)).and_eventually (eventually_scale (by norm_num : (0:ℝ)<1))
    obtain ⟨n,⟨s,t,k,hd,hk,hkn,hkl,hm⟩,sc⟩ := f.exists
    linarith only [hkl,(lg_mono sc.hn hkn).trans sc.logN]
  let a := sSup A
  refine ⟨a,hl.trans_le (le_csSup hbb hatt),?_,?_⟩
  · intro e he
    obtain ⟨b,hb,hb'⟩ := exists_lt_of_lt_csSup hne (by dsimp [a]; linarith : a-e/2 < sSup A)
    apply ((hb : Attains G b) (e/2) (by positivity)).mono
    rintro n ⟨s,t,k,hst,hk,hkn,hkl,hm⟩
    exact ⟨s,t,k,hst,hk,hkn,by linarith,by linarith⟩
  · intro u hu
    have hnot : ¬ Attains G (a+u) := fun hh ↦ (not_le.mpr (by linarith : a < a+u)) (le_csSup hbb hh)
    simp only [Attains,not_forall,not_frequently] at hnot
    obtain ⟨g,hg,hg'⟩ := hnot
    refine ⟨g,hg,?_⟩; filter_upwards [hg'] with n hn
    intro s t hst k hk hkn hm; by_contra! hlarge
    exact hn ⟨s,t,k,hst,hk,hkn,by linarith,hm⟩

end
end E713.SavingProof
