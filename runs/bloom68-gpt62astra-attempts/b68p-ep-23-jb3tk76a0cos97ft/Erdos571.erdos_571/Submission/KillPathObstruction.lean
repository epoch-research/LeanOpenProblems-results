import Submission.Signals

/-! # The common orientation and the world-independent obstruction schedule -/
namespace E571.KillPath
open Filter Finset PathCap

/-- In the opposite-candidate case the limb length and the avoidance budget
belong to the *chosen candidate*. Name one observed side before quantifying
both parameters; two applications of `unoriented_cap` need not name the same side. -/
theorem unoriented_caps {n d K j k L A M : ℕ} {H : Host n} (hn : 0 < n) (hd : 0 < d)
    (reg : H.Regular d K) (hj : 3 ≤ j) (hjk : j ≤ k) (F : Finset (Path H j))
    (dense : n*d^j ≤ L*#F) (pin : OnePin F A) (heavy : Heavy F M) :
    ∃ obs : Bool, ∀ ℓ budget, (ℓ = k ∨ ℓ = k+1) → threshold K (2*L) j ℓ budget A ≤ M →
      ∀ core : Bool, (k%2=0 → j%2=0 → core=obs) → ∀ E : Finset (Fin n),
        scale K (2*L) j * E.card ≤ n → Nonempty (Port H ℓ budget d (scale K (2*L) j) core E) := by
  classical
  obtain ⟨obs,hobs⟩ := orient_half F
  have mass : n*d^j ≤ (2*L)*#(onSide F obs) := dense.trans (by
    simpa only [Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_left L hobs)
  refine ⟨obs,fun ℓ budget len large core align E small => ?_⟩
  obtain ⟨marks⟩ := Chain.choose_marks hj hjk len obs core align
  exact cap_of_marks hn hd reg hj (onSide F obs) marks (fun p hp => (mem_filter.mp hp).2)
    mass (pin.mono (filter_subset ..)) (heavy.onSide obs) large E small

/-- Prefix sums let the bound at `i` use precisely the earlier pin thresholds. -/
private def prefixSum (need : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => let s := prefixSum need i; s + need i ((1+s)^2)

def schedule (need : ℕ → ℕ → ℕ) (i : ℕ) := need i ((1+prefixSum need i)^2)

lemma schedule_eq (need : ℕ → ℕ → ℕ) (i : ℕ) :
    schedule need i = need i (pinBudget (schedule need) i) := by
  have pref (j : ℕ) : ∑ a ∈ range j, schedule need a = prefixSum need j := by
    induction j with
    | zero => simp [prefixSum]
    | succ j ih => rw [sum_range_succ,ih]; rfl
  rw [pinBudget,pref]; rfl

/-- One density loss for descent from any allowed raw length. It does not
use the pin schedule, amplitudes, or choices in a world. -/
def densityLoss (K L k : ℕ) := (Icc 2 k).sup (descentScale K L)

/-- Finite, fixed-length task after descent. -/
def Clears {K : ℕ} (out : Goal) (w : World K) (i D A m : ℕ) : Prop :=
  ∀ F : Finset (Path w.H i), w.n*w.d^i ≤ D*F.card → OnePin F A → Heavy F m → out w.H

/-- Dispatch the descended obstruction to the length-two or the longer-path
argument. Only finitely many eventual tests, all at parameters fixed before
seeing the world, are used. -/
theorem eliminate {P B K : ℕ} {out : Goal} (k L twoFloor : ℕ) (longFloor : ℕ → ℕ → ℕ)
    (two : ∀ (w : World K) (m : ℕ), 0 < w.d →
      (∃ s, TwoPath.Abundant w.H s m w.d (2*densityLoss K L k)) → twoFloor ≤ m → out w.H)
    (long : ∀ i, 3 ≤ i → i ≤ k → ∀ A m, longFloor i A ≤ m →
      ∀ᶠ w : World K in World.large P B K, ¬out w.H → 0 < w.d → Clears out w i (densityLoss K L k) A m) :
    ∃ M : ℕ, ∀ᶠ w : World K in World.large P B K, ¬out w.H →
      ∀ j, 2 ≤ j → j ≤ k → ¬PathSignal w.H w.d j M L := by
  classical
  let need i A := if i = 2 then twoFloor else longFloor i A
  let T := schedule need
  have eqT (i : ℕ) : T i = need i (pinBudget T i) := schedule_eq need i
  have tests : ∀ᶠ w : World K in World.large P B K, ∀ i ∈ Icc 2 k, ¬out w.H → 0 < w.d →
      Clears out w i (densityLoss K L k) (pinBudget T i) (T i) := by
    apply (eventually_all_finset _).mpr
    intro i hi; obtain ⟨h₂,hk⟩ := mem_Icc.mp hi
    by_cases he : i = 2
    · subst i
      have floor : twoFloor ≤ T 2 := by simpa only [need,if_pos rfl] using (eqT 2).ge
      exact Eventually.of_forall fun w _ hd F dense _ heavy => two w _ hd (some_abundant_of_heavy_two F heavy dense) floor
    · exact long i (by omega) hk _ _ (by simpa only [need,if_neg he] using (eqT i).ge)
  refine ⟨2*((Icc 2 k).sup T),?_⟩
  filter_upwards [World.eventually_degree P B K 1,tests] with w hd clear
  rintro no j hj hjk ⟨O,dense,raw⟩
  have mem : j ∈ Icc 2 k := mem_Icc.mpr ⟨hj,hjk⟩
  obtain ⟨i,hi,hij,mass⟩ := dense_obstruction hd w.reg hj T O dense (Nat.mul_le_mul_left 2 (le_sup mem)) raw
  apply no (clear i (mem_Icc.mpr ⟨hi,hij.trans hjk⟩) no hd _
    (mass.trans (Nat.mul_le_mul_right _ (le_sup (f := descentScale K L) mem)))
    (obstructions_onePin w.H T i) (obstructions_heavy w.H T i))

end E571.KillPath
