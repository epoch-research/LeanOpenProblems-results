import Submission.Proof.SingleWeakSquares

/-! Fixed constants for BLACK-centered fresh locks with mesoscopic color width. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open Finset WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable

lemma meso_lock_guard (C H w q : ℕ) (D d u s : ℝ) (hD : 0 < D) (hd : 0 < d)
    (hu : 0 ≤ u) (hs : 0 < s) (hq : (q : ℝ) ≤ D*s) (hH : (H : ℝ) ≤ u*s)
    (hu₁ : 4*((w+C : ℕ) : ℝ)*u ≤ d) (hu₂ : 16*D*u ≤ d^2)
    (hsize : 4*((w : ℝ)+2) < d*s) (hwide : 16*D < d^2*s) :
    q*(2*H+1) < (⌊d*s⌋₊-w*(H+1)) * (⌊d*s⌋₊-(w*(H+1)+C*H+1)) := by
  let m := ⌊d*s⌋₊
  let A := w*(H+1)
  let L := w*(H+1)+C*H+1
  have hAL : A ≤ L := by dsimp [A,L]; omega
  have hf : d*s < (m : ℝ)+1 := Nat.lt_floor_add_one (d*s)
  have hprod := mul_le_mul_of_nonneg_left hH (show (0:ℝ) ≤ (w+C : ℕ) by positivity)
  have hu₁s := mul_le_mul_of_nonneg_right hu₁ hs.le
  have hL : (L : ℝ) < d*s/2-1 := by
    dsimp [L]
    push_cast at *
    nlinarith
  have hLm : L ≤ m := by exact_mod_cast (show (L : ℝ) ≤ m by nlinarith)
  have hAm : A ≤ m := hAL.trans hLm
  have hlL : d*s/2 ≤ (m-L : ℕ) := by rw [Nat.cast_sub hLm]; nlinarith
  have hlA : d*s/2 ≤ (m-A : ℕ) := by
    rw [Nat.cast_sub hAm]
    have hh : (A : ℝ) ≤ L := by exact_mod_cast hAL
    nlinarith
  have hmul := mul_le_mul hlA hlL (by positivity : (0 : ℝ) ≤ d*s/2)
    (by positivity : (0 : ℝ) ≤ (m-A : ℕ))
  have hqH := mul_le_mul hq (show (2*H+1 : ℕ) ≤ 2*u*s+1 by push_cast; nlinarith)
    (show (0 : ℝ) ≤ (2*H+1 : ℕ) by positivity) (by positivity : (0 : ℝ) ≤ D*s)
  have hu₂s := mul_le_mul_of_nonneg_right hu₂ (sq_nonneg s)
  have hwides := mul_lt_mul_of_pos_right hwide hs
  have hfinal : (q : ℝ)*(2*H+1 : ℕ) < (m-A : ℕ)*(m-L : ℕ) := by nlinarith
  exact_mod_cast hfinal

noncomputable def lockWidth (D d : ℝ) (C w : ℕ) : ℝ :=
  min (d / (4*((w+C+1 : ℕ) : ℝ))) (d^2/(16*D))

lemma lockWidth_pos {D d : ℝ} (hD : 0 < D) (hd : 0 < d) (C w : ℕ) :
    0 < lockWidth D d C w := by unfold lockWidth; apply lt_min <;> positivity

universe u
/-- Only active black vertices have a degree floor. Other-shore vertices
are never asserted to have one. u may be decreased after this theorem. -/
theorem black_rooted_locks (D η : ℝ) (hD : 0 < D) (hη : 0 < η) (C w : ℕ) (hC : 0 < C) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type u) [Fintype V] (G K : SimpleGraph V),
      K ≤ G → ∀ χ : V → Bool,
      K.IsBipartiteWith {v | χ v = false} {v | χ v = true} → N ≤ Fintype.card V →
      (∀ v, (K.degree v : ℝ) ≤ D * Real.sqrt (Fintype.card V)) →
      ∀ H : ℕ, (H : ℝ) ≤ lockWidth D (η/C) C w * Real.sqrt (Fintype.card V) →
      (∀ b a, χ b = false → K.Adj b a → η * Real.sqrt (Fintype.card V) ≤ (edgeCellCount G K C H b a : ℝ)) →
      ∀ a b, χ b = false → K.Adj b a → ∀ W : Finset V,
        a ∈ W → b ∈ W → W.card ≤ w → Nonempty (FreshLock K W a b) := by
  let d := η/(C : ℝ)
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hd : 0 < d := div_pos hη hCr
  let u₀ := lockWidth D d C w
  have hu : 0 < u₀ := lockWidth_pos hD hd C w
  have hu₁ : 4*((w+C : ℕ) : ℝ)*u₀ ≤ d := by
    have hu' := (min_le_left (d / (4*((w+C+1 : ℕ) : ℝ))) (d^2/(16*D)))
    have hh : 0 < (4*((w+C+1 : ℕ) : ℝ)) := by positivity
    have h := (le_div_iff₀ hh).1 hu'
    change u₀ * (4*((w+C+1 : ℕ) : ℝ)) ≤ d at h
    push_cast at *
    nlinarith
  have hu₂ : 16*D*u₀ ≤ d^2 := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 16*D by positivity)).1 (min_le_right
      (d / (4*((w+C+1 : ℕ) : ℝ))) (d^2/(16*D)))
    change u₀*(16*D) ≤ d^2 at h
    nlinarith
  obtain ⟨N,hN0,hN⟩ := Subdivision.exists_order_sqrt_gt
    (max (4*((w : ℝ)+2)/d) (16*D/d^2))
  refine ⟨N,hN0,?_⟩
  intro V _ G K hKG χ hχ hn hdegree H hH hcore a b hb hba W haW hbW hW
  let s := Real.sqrt (Fintype.card V)
  have hn0 : 0 < Fintype.card V := lt_of_lt_of_le (by omega : 0 < N) hn
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  let m := ⌊d*s⌋₊
  have hfloor : ∀ v, K.Adj b v → m*C ≤ edgeCellCount G K C H b v := by
    intro v hv
    have hf := Nat.floor_le (show 0 ≤ d*s by positivity)
    have he : d * (C : ℝ) = η := div_mul_cancel₀ _ (ne_of_gt hCr)
    have hm : (m : ℝ)*(C : ℝ) ≤ η*s := by
      calc
        _ ≤ (d*s)*C := mul_le_mul_of_nonneg_right hf hCr.le
        _ = η*s := by nlinarith [he]
    exact_mod_cast hm.trans (hcore b v hb hv)
  apply fresh_lock_of_meso_core G K hKG _ _ hχ C H m w hC a b hb hba W haW hbW hW hfloor
  apply meso_lock_guard C H w _ D d u₀ s hD hd hu.le hs
  · simpa only [K.card_neighborFinset_eq_degree] using hdegree b
  · exact hH
  · exact hu₁
  · exact hu₂
  · have h := (div_lt_iff₀ hd).1 ((le_max_left _ _).trans_lt (hN _ hn)); nlinarith
  · have h := (div_lt_iff₀ (sq_pos_of_pos hd)).1 ((le_max_right _ _).trans_lt (hN _ hn)); nlinarith

end SingleWeak
