import Submission.Proof.WeakCore

/-! Honest fixed-constant cutoffs for fresh physical locks at EVERY core edge.
The order is the cardinality of the entire original carrier. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open Finset
open scoped Classical
namespace WeakSector
attribute [local instance 2000] graphDecidable

lemma lock_floor_guard (C w q : ℕ) (D d s : ℝ) (hd : 0 < d) (hs : 0 < s)
    (hq : (q : ℝ) ≤ D*s)
    (hsize : 2 * ((w*(C+1)+C*C+1 : ℕ)+1 : ℝ) / d < s)
    (hwide : 4 * D * (2*C+1 : ℕ) / d^2 < s) :
    q * (2*C+1) < (⌊d*s⌋₊ - w*(C+1)) * (⌊d*s⌋₊ - (w*(C+1)+C*C+1)) := by
  let m := ⌊d*s⌋₊
  let A := w*(C+1)
  let H := w*(C+1)+C*C+1
  have hAH : A ≤ H := by dsimp [A,H]; omega
  have hf : d*s < (m : ℝ)+1 := Nat.lt_floor_add_one (d*s)
  have hx : 2*((H : ℝ)+1) < s*d := (div_lt_iff₀ hd).1 hsize
  have hH : (H : ℝ) ≤ m := by nlinarith
  have hHm : H ≤ m := by exact_mod_cast hH
  have hAm : A ≤ m := hAH.trans hHm
  have hlH : d*s/2 ≤ (m-H : ℕ) := by
    rw [Nat.cast_sub hHm]
    nlinarith
  have hlA : d*s/2 ≤ (m-A : ℕ) := by
    rw [Nat.cast_sub hAm]
    have hA : (A : ℝ) ≤ H := by exact_mod_cast hAH
    nlinarith
  have hmul := mul_le_mul hlA hlH (by positivity : (0 : ℝ) ≤ d*s/2)
    (by positivity : (0 : ℝ) ≤ (m-A : ℕ))
  have hy : 4*D*(2*C+1 : ℕ) < s*d^2 := (div_lt_iff₀ (sq_pos_of_pos hd)).1 hwide
  have hys := mul_lt_mul_of_pos_right hy hs
  have hqb := mul_le_mul_of_nonneg_right hq (show (0 : ℝ) ≤ (2*C+1 : ℕ) by positivity)
  have hfinal : (q : ℝ) * (2*C+1 : ℕ) < (m-A : ℕ) * (m-H : ℕ) := by nlinarith
  exact_mod_cast hfinal

universe u
/-- No finite extension guard remains after N is chosen. The premises are
actual core-cell counts and a physical degree cap, not a lock-existence oracle.
Either shore may serve as X by invoking this theorem with the shores swapped. -/
theorem rooted_locks_eventually (D η : ℝ) (_hD : 0 < D) (hη : 0 < η)
    (C w : ℕ) (hC : 0 < C) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type u) [Fintype V] (G K : SimpleGraph V),
      K ≤ G → ∀ X Y : Set V, K.IsBipartiteWith X Y → N ≤ Fintype.card V →
      (∀ v, (K.degree v : ℝ) ≤ D * Real.sqrt (Fintype.card V)) →
      (∀ b a, K.Adj b a → η * Real.sqrt (Fintype.card V) ≤ (edgeCellCount G K C b a : ℝ)) →
      ∀ a b, b ∈ X → K.Adj b a → ∀ W : Finset V,
        a ∈ W → b ∈ W → W.card ≤ w → Nonempty (FreshLock K W a b) := by
  let d := η/(C : ℝ)
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hd : 0 < d := div_pos hη hCr
  obtain ⟨N,hN0,hN⟩ := Subdivision.exists_order_sqrt_gt
    (max (2 * ((w*(C+1)+C*C+1 : ℕ)+1 : ℝ) / d) (4 * D * (2*C+1 : ℕ) / d^2))
  refine ⟨N,hN0,?_⟩
  intro V _ G K hKG X Y hXY hn hdegree hcore a b hb hba W haW hbW hW
  let s := Real.sqrt (Fintype.card V)
  have hn0 : 0 < Fintype.card V := lt_of_lt_of_le (by omega : 0 < N) hn
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  let m := ⌊d*s⌋₊
  have hfloor : ∀ v, K.Adj b v → m*C ≤ edgeCellCount G K C b v := by
    intro v hv
    have hf := Nat.floor_le (show 0 ≤ d*s by positivity)
    have he : d * (C : ℝ) = η := div_mul_cancel₀ _ (ne_of_gt hCr)
    have hm : (m : ℝ)*(C : ℝ) ≤ η*s := by
      calc
        _ ≤ (d*s)*C := mul_le_mul_of_nonneg_right hf hCr.le
        _ = η*s := by nlinarith [he]
    exact_mod_cast hm.trans (hcore b v hv)
  apply fresh_lock_of_thin_core G K hKG X Y hXY C m w hC a b hb hba W haW hbW hW hfloor
  apply lock_floor_guard C w (K.neighborFinset b).card D d s hd hs
  · simpa only [K.card_neighborFinset_eq_degree] using hdegree b
  · exact (le_max_left _ _).trans_lt (hN _ hn)
  · exact (le_max_right _ _).trans_lt (hN _ hn)

end WeakSector
