import Submission.Proof66.Work66.Calibrated
import Submission.Proof66.Work66.RootLink

/-! Reduction of the normalized field calculation to the common active slots only. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Radix.WordQuery
open Erdos66.SlotGuard Finset
open scoped Classical
variable (q : E66.Radix.WordQuery) (L : Layout)

/-- Slot ranks in which both summand templates have a graph rather than a free digit pair. -/
def shared := univ.filter (fun k : Fin q.depth => q.leftOn (q.base+k.val) ∧ q.rightOn (q.base+k.val))

def sx (k : ℕ) (e : Bit) := Slot.shift (q.slotAt L k).p e.val ((q.slotAt L k).x (L.dig (q.base+k) q.t))
def sy (k : ℕ) (e : Bit) := Slot.shift (q.slotAt L k).p e.val ((q.slotAt L k).y (L.dig (q.base+k) q.t))

def countCell (k : ℕ) (j : Fin q.J) (e v : Bit) := ((q.slotAt L k).roots
  (q.leftLabel j) (q.rightLabel j) (q.sx L k e) (q.sy L k v)).card

lemma rootRatio_eq (k : ℕ) (j : Fin q.J) (c v : Bit) : q.rootRatio L k j c v =
    if q.leftOn (q.base+k) ∧ q.rightOn (q.base+k) then (q.countCell L k j c v:ℝ) else 1 := by
  have h := (q.slotAt L k).root_card_normalize (q.leftOn (q.base+k)) (q.rightOn (q.base+k))
        (q.leftLabel j) (q.rightLabel j) (q.W L k).1 (q.W L k).2.2.1 c v
  have hn : q.raw L k j c v = q.free L k * (if q.leftOn (q.base+k) ∧ q.rightOn (q.base+k) then q.countCell L k j c v else 1) := by
    simpa only [raw,free,countCell,sx,sy,Slot.val_shiftTarget,Slot.wordPack_symm_x,Slot.wordPack_symm_y,place,W,←Nat.card_eq_fintype_card] using h
  unfold rootRatio; rw [hn]; push_cast
  have hf : (q.free L k:ℝ) ≠ 0 := by exact_mod_cast (q.free_pos L k).ne'
  split <;> simp_all

lemma rankAverage_eq (cx cy : Fin q.depth → Bit) : q.rankAverage L cx cy =
    (∑ j : q.keep, ∏ k ∈ q.shared, (q.countCell L k.val j.val (cx k) (cy k):ℝ)) / q.J := by
  unfold rankAverage shared
  apply congrArg (· / (q.J:ℝ)); apply sum_congr rfl; intro j _
  simp [rootRatio_eq, Finset.prod_filter]

lemma rankAverage_nonneg (cx cy : Fin q.depth → Bit) : 0 ≤ q.rankAverage L cx cy := by rw [rankAverage_eq]; positivity

lemma rankAverage_le_bad (cx cy : Fin q.depth → Bit) (h2 : ∀ j : q.keep, ∀ k ∈ q.shared, q.countCell L k j (cx k) (cy k) ≤ 2) :
    q.rankAverage L cx cy ≤ (q.keep.card:ℝ)*2^q.shared.card / q.J := by
  rw [rankAverage_eq]; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _j : q.keep, ∏ _k ∈ q.shared, (2:ℝ) := by
      exact sum_le_sum fun j _ => prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun k hk => by exact_mod_cast h2 j k hk
    _ = _ := by simp

lemma value_bad_upper (hJ : 0 < q.J) (h2 : ∀ j : q.keep, ∀ k ∈ q.shared, ∀ ex ey, q.countCell L k j ex ey ≤ 2) :
    q.value L ≤ (1+2*q.J/L.M q.base)*q.guardHigh L^2*((q.keep.card:ℝ)*2^q.shared.card/q.J) :=
  (q.value_bounds L hJ (le_refl 0) (q.rankAverage_nonneg L) fun cx cy => q.rankAverage_le_bad L cx cy fun j k hk => h2 j k hk ..).2

/-- It suffices to check all possible targets in the actual modular field palettes; the
    archive and the two guards have already contributed their displayed deterministic errors. -/
lemma value_all_bounds (hJ : 0 < q.J) {ε : ℝ} (hε : ε ≤ 1)
    (hflat : ∀ ex ey : Fin q.depth → Bit, |(∑ j : q.keep, ∏ k ∈ q.shared, (q.countCell L k.val j.val (ex k) (ey k):ℝ)) - q.J| ≤ ε*q.J) :
    (1-2*q.J/L.M q.base)*q.guardLow L^2*(1-ε) ≤ q.value L ∧
    q.value L ≤ (1+2*q.J/L.M q.base)*q.guardHigh L^2*(1+ε) := by
  have hJ' : 0 < (q.J:ℝ) := by exact_mod_cast hJ
  apply q.value_bounds L hJ (sub_nonneg.mpr hε)
  · intro x y; rw [rankAverage_eq,le_div_iff₀ hJ']; linarith [(abs_le.mp (hflat x y)).1]
  · intro x y; rw [rankAverage_eq,div_le_iff₀ hJ']; linarith [(abs_le.mp (hflat x y)).2]

end E66.Radix.WordQuery
