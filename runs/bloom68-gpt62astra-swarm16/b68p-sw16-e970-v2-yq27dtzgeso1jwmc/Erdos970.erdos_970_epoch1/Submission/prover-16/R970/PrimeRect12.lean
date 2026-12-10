import Submission.R970.ForcedAxes12
import Submission.R970.FlowInst6
import Submission.R970.FlowPairs12

/-! # Cartesian products of actual, labeled prime pairs

The products here are finsets of chronological words (one ordered pair per
step). No sum over cell representatives, and no multiplicity from reordering.
-/
namespace Forced12
open Finset Real Flow6 LowerFlow12
open scoped Classical
noncomputable section

abbrev Pair := ℕ × ℕ

def rect (F : ℕ → Finset ℕ) : ℕ → ℕ → Finset (List Pair)
  | 0, _ => {[]}
  | n+1, i => consUnion (F i ×ˢ F (i+1)) fun _ => rect F n (i+2)

def rectMass (F : ℕ → Finset ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, i => (mass (F i) * mass (F (i+1))) * rectMass F n (i+2)

def steps (s : ℕ) := (s+3)/2
def pattern (s : ℕ) (η Y : ℝ) := rect (axis s η Y) (steps s) 0

def rawFloor (s : ℕ) := (width s/2)^(s+3)
def successFloor (s : ℕ) := rawFloor s/(2*2^steps s)
lemma rawFloor_pos (s) : 0 < rawFloor s := by dsimp [rawFloor]; have := width_pos s; positivity
lemma successFloor_pos (s) : 0 < successFloor s := by dsimp [successFloor]; have := rawFloor_pos s; positivity
lemma twice_steps {s : ℕ} (hs : Odd s) : 2*steps s = s+3 := by obtain ⟨k,hk⟩ := hs; unfold steps; omega

/-- Read the rectangle at ANY coordinate (both directions). -/
theorem mem_rect (F : ℕ → Finset ℕ) (n i : ℕ) (w : List Pair) : w ∈ rect F n i ↔
    w.length = n ∧ ∀ j (hj : j < w.length), w[j].1 ∈ F (i+2*j) ∧ w[j].2 ∈ F (i+2*j+1) := by
  induction n generalizing i w with
  | zero => cases w <;> simp [rect]
  | succ n ih =>
    cases w with
    | nil => simp [rect]
    | cons e w =>
      rw [rect,cons_mem_consUnion,mem_product,ih]
      constructor
      · rintro ⟨he,hw,ha⟩
        refine ⟨by simp [hw],?_⟩
        intro j hj; cases j with
        | zero => simpa using he
        | succ j =>
          have hh := ha j (by simpa using hj)
          simpa only [List.getElem_cons_succ,show i+2*(j+1) = (i+2)+2*j by omega] using hh
      · rintro ⟨hl,ha⟩
        have he := ha 0 (by simp)
        change e.1 ∈ F (i+2*0) ∧ e.2 ∈ F (i+2*0+1) at he
        refine ⟨by simpa using he,by simpa using hl,?_⟩
        intro j hj; have hh := ha (j+1) (by simpa using hj)
        simpa only [List.getElem_cons_succ,show i+2*(j+1) = (i+2)+2*j by omega] using hh

/-- The literal prime identifications with the independently checked product decoder. -/
theorem primeLabels {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) : Pairs.Labels (primeFlow hC hM) := by
  constructor
  · intro e; dsimp [primeFlow,cost,wt,Pairs.wt]; simp [one_div,mul_comm]
  · intro x p q hpq
    have h : (p,q) ∈ choices x.Y x.t := hpq
    obtain ⟨h1,h2⟩ := mem_choices.mp h
    obtain ⟨hp,hpL,_⟩ := mem_band.mp h1
    obtain ⟨hq,hpq',_⟩ := mem_band.mp h2
    exact ⟨hp,hq,hpL,hpq',next_t h⟩

/-- Exact factorization of the UNNORMALIZED reciprocal word sum on a rectangle. -/
theorem rect_mass_eq {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) (F : ℕ → Finset ℕ) (n i : ℕ) :
    (∑ w ∈ rect F n i, (primeFlow hC hM).raw w) = rectMass F n i := by
  induction n generalizing i with
  | zero => simp [rect,Flow.raw,rectMass]
  | succ n ih =>
    simp only [rect,sum_consUnion,Flow.raw,← mul_sum,ih,← sum_mul,rectMass]
    congr 1
    change (∑ e ∈ F i ×ˢ F (i+1), cost e) = _
    simp only [sum_product,cost,mass,← mul_sum,← sum_mul]

theorem rect_mass_lower {F : ℕ → Finset ℕ} {v : ℝ} (hv : 0 ≤ v) (n i : ℕ)
    (hF : ∀ j, i ≤ j → j < i+2*n → v ≤ mass (F j)) : v^(2*n) ≤ rectMass F n i := by
  induction n generalizing i with
  | zero => simp [rectMass]
  | succ n ih =>
    have ht := ih (i+2) (fun j hj hk => hF j (by omega) (by omega))
    have hh := mul_le_mul (hF i le_rfl (by omega)) (hF (i+1) (by omega) (by omega)) hv (mass_nn _)
    have h := mul_le_mul hh ht (pow_nonneg hv _) (mul_nonneg (mass_nn _) (mass_nn _))
    rw [show 2*(n+1) = 2+2*n by omega,pow_add,pow_two]; exact h

theorem pattern_raw {C η Y : ℝ} (hC : 0 ≤ C) (hM : MassError C) {s : ℕ} (hs : Odd s)
    (h : Ready C (width s) η Y) : rawFloor s ≤ ∑ w ∈ pattern s η Y, (primeFlow hC hM).raw w := by
  rw [pattern,rect_mass_eq,rawFloor,← twice_steps hs]
  exact rect_mass_lower (by have := width_pos s; positivity) _ _ (fun j _ hj =>
    axis_mass hM h (by linarith only [hj,twice_steps hs]))

end
end Forced12
