import Submission.Proof.HeightCalibratePass
import Submission.Proof.HeightCalibrateLost

/-! Zero-erasure calibration of a new measured projection on the SAME reading. -/
namespace HeightCalibrate
open Finset Slots Reading MixedMinor
noncomputable section
open scoped Classical
variable {I E F : Type*} [Field F] {T : Slots I E}
def secondDen (B : ℕ) := 8*quantDen B
def factor (B : ℕ) := 4*passCost (secondDen B)+1
def wallMult (B : ℕ) := 2*rangeDen B*(seedDen (rangeDen B))^2

theorem clean_empty (T : Slots I E) (A : Finset E) : T.clean A ∅ = A := by simp [clean]

/-- Cheap measurements on a dense list price every intrinsic pin-pair of a
nonempty active sublist, without its containing the old fixed reference bar. -/
theorem cheap_list {B : ℕ} (hb : 0 < B) (hn : largeAt B ≤ T.pins.card) (U : Finset E)
    (den : T.pins.card^2 ≤ B*U.card) (G : Reading I E F) (good : G.Good T U) (H : HeightLaw F)
    (m price : ℕ) (cheap : ∀ e ∈ U, primaryHeight G H T e ≤ m)
    (wall : WallPrice (Conic G.pos) T.q T.r U price) (sparse : wallMult B*price ≤ T.pins.card^2) :
    ∃ e ∈ U, ∀ i ∈ used T {e}, ∀ j ∈ used T {e}, H.H (D (G.pin i) (G.pin j)) ≤ 4*passCost B*m := by
  obtain ⟨sc⟩ := scale_exists hb hn; obtain ⟨P⟩ := select_parent sc den hb
  have eq : P.C ∅ = P.A := clean_empty ..
  have sub : P.C ∅ ⊆ U := eq ▸ P.sub
  obtain ⟨M⟩ := pass sc P ∅ ∅ (by simp) (by simp) G (good.mono sub) H m price (by simpa [eq] using fun e he => cheap e (P.sub he))
    (wall.mono (sdiff_subset.trans sub)) sparse
  have pos : (P.C ∅).Nonempty := by
    rw [eq,← card_pos]; have h := P.mass; have dp : 0 < sc.d := by have := sc.pos; have := sc.initial; omega
    have := Nat.mul_pos dp dp; omega
  obtain ⟨e,he⟩ := pos; refine ⟨e,sub he,?_⟩
  have sub' : used T {e} ⊆ used T (P.C ∅) := by
    have h := singleton_subset_iff.mpr he
    exact union_subset_union (union_subset_union (image_mono _ h) (image_mono _ h)) (image_mono _ h)
  intro i hi j hj; rw [← chart_D M.apart]; simpa only [mul_assoc] using norm_price H (M.pins i (sub' hi)) (M.pins j (sub' hj))

/-- True two-pass lower bound. No minimum-side nomination is used in the
first pass. The contradiction uses absolute, not gauge-dependent, AB norm. -/
theorem second_pass {B : ℕ} (G : Reading I E F) (H : HeightLaw F) (C Z : Finset E) (sub : Z ⊆ C)
    (good : G.Good T C) (j price : ℕ) (high : ∀ e ∈ Z, j ≤ primaryHeight G H T e)
    (mass : T.pins.card^2 ≤ 2*quantDen B*Z.card) (hn : largeAt (secondDen B) ≤ T.pins.card)
    (wac : WallPrice (Conic G.pos) T.ac.q T.ac.r C price) (wbc : WallPrice (Conic G.pos) T.bc.q T.bc.r C price)
    (sparse : wallMult (secondDen B)*price ≤ T.pins.card^2) :
    ∃ U ⊆ Z, Z.card ≤ 2*U.card ∧ ∀ e ∈ U, j ≤ factor B*primaryHeight G H T e ∧
      j ≤ factor B*primaryHeight G H T.ac e ∧ j ≤ factor B*primaryHeight G H T.bc e := by
  apply lost Z _ _ _ j (factor B) (by simp [factor]) high
  intro side hs Y subY _ den m cheap
  have sub' := subY.trans sub
  have sz : T.pins.card^2 ≤ secondDen B*Y.card := by unfold secondDen; nlinarith only [mass,Nat.mul_le_mul_left (2*quantDen B) den]
  have pos : 0 < secondDen B := by
    by_contra! h; rw [Nat.le_zero.mp h,zero_mul] at sz
    have np : 0 < T.pins.card := by unfold largeAt at hn; omega
    exact (Nat.pow_pos np).not_ge sz
  have inflate : 4*passCost (secondDen B)*m ≤ factor B*m := Nat.mul_le_mul_right _ (Nat.le_succ _)
  rcases mem_insert.mp hs with rfl|hs
  · obtain ⟨e,he,pair⟩ := cheap_list (T := T.ac) pos (by simpa using hn) Y (by simpa using sz) G (good.ac.mono sub') H m price cheap (wac.mono sub') (by simpa using sparse)
    have hm := members (T := T.ac) (mem_singleton_self e)
    exact ⟨e,he,(pair _ hm.2.1 _ hm.1).trans inflate⟩
  · obtain rfl := mem_singleton.mp hs
    obtain ⟨e,he,pair⟩ := cheap_list (T := T.bc) pos (by simpa using hn) Y (by simpa using sz) G (good.bc.mono sub') H m price cheap (wbc.mono sub') (by simpa using sparse)
    have hm := members (T := T.bc) (mem_singleton_self e)
    exact ⟨e,he,(pair _ hm.1 _ hm.2.1).trans inflate⟩
end
end HeightCalibrate
