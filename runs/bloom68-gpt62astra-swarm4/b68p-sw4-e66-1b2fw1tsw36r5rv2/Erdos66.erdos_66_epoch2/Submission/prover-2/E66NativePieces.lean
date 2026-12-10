import Submission.E66NativeFiber

/-! The *actual* wider-label domain `[0,M)` in `Fin M` is split by two bits:
which half of `2*m`, and the low reflected borrow. This works even at equal
precisions: the upper half is then empty, not another copy of the tag. -/
set_option autoImplicit false
noncomputable section
namespace E66NativeMean
open E66Cohort E66DynamicSigns SignBalance Finset
abbrev Pose := Bool × Bool
namespace Pose
variable {m M : ℕ} [NeZero m]

def off (m : ℕ) (h : Bool) := if h then m else 0
def low (j : ZMod m) (v : Pose) := off m v.1 + if v.2 then j.val+1 else 0
def high (M : ℕ) (j : ZMod m) (v : Pose) := min M (off m v.1 + if v.2 then m else j.val+1)
def ofVal (j : ZMod m) (k : ℕ) : Pose :=
  let h := decide (m ≤ k)
  (h,decide (j.val < k-off m h))

theorem interval_iff (j : ZMod m) (v : Pose) (k : Fin M) (hM : M ≤ 2*m) :
    ofVal j k.val = v ↔ low j v ≤ k.val ∧ k.val < high M j v := by
  have hk := k.isLt; have hj := j.val_lt
  rcases v with ⟨h,w⟩; cases h <;> cases w <;> by_cases H : m ≤ k.val <;>
    simp [ofVal,low,high,off,H,Prod.ext_iff] <;> omega

/-- The projected partner uses the narrower pitch in both physical orientations. -/
def cell (j : ZMod m) (v : Pose) : Cell m := ⟨false,v.1,v.2,j,true,false⟩

theorem read {K : ℕ} (k : Fin M) (hM : M ≤ 2*m) {v : Pose} (hv : ofVal (K : ZMod m) k.val = v) :
    ∃ t ∈ (cell (K : ZMod m) v).clip univ,
      liftTag v.1 t = (k.val : ZMod (2*m)) ∧
      (cell (K : ZMod m) v).left t = k.val ∧
      (cell (K : ZMod m) v).right t = E66Slot.reflectDigit m K k.val := by
  let j := (K : ZMod m); let t := ((k.val-off m v.1 : ℕ) : ZMod m)
  have hk := k.isLt; have hj := j.val_lt
  have h₁ : (decide (m ≤ k.val)) = v.1 := congrArg Prod.fst hv
  have h₂ : decide (j.val < k.val-off m v.1) = v.2 := by simpa only [ofVal,← h₁,j] using congrArg Prod.snd hv
  have hlt : k.val-off m v.1 < m := by cases H : v.1 <;> simp [H,off] at h₁ ⊢ <;> omega
  have hle : off m v.1 ≤ k.val := by cases H : v.1 <;> simp [H,off] at h₁ ⊢ ; omega
  have ht : t.val = k.val-off m v.1 := ZMod.val_natCast_of_lt hlt
  have hwide : liftTag v.1 t = (k.val : ZMod (2*m)) := by
    unfold liftTag; rw [ht]; exact congrArg Nat.cast (Nat.add_sub_of_le hle)
  refine ⟨t,mem_filter.mpr ⟨mem_univ _,?_⟩,hwide,?_,?_⟩
  · change baseWrap j t = v.2; simpa only [baseWrap,ht] using h₂
  · change tagArg true (liftTag v.1 t) = _; rw [hwide]; exact ZMod.val_natCast_of_lt (hk.trans_le hM)
  · change (reduceTag 2 m (liftTag false j - liftTag v.1 t)).val = _
    rw [hwide,map_sub,reduce_liftTag,map_natCast,← cast_reflect (NeZero.pos m),ZMod.val_natCast_of_lt (E66Slot.reflectDigit_lt (NeZero.pos m) ..)]

/-- Reindex a physical piece in the tape's interval. No padding, rotation, or
summation over an assumed independent partner label. -/
theorem sum_eq (j : ZMod m) (v : Pose) (hM : M ≤ 2*m) (f : Fin M → ℝ) (g : ZMod (2*m) → ℝ)
    (hg : ∀ k, ofVal j k.val = v → f k = g k.val) :
    ∑ k : Fin M with ofVal j k.val = v, f k = ∑ t ∈ tagInterval (2*m) (low j v) (high M j v), g t := by
  have hf {t : ZMod (2*m)} (ht : t ∈ tagInterval (2*m) (low j v) (high M j v)) : t.val < M :=
    (mem_tagInterval.mp ht).2.trans_le (min_le_left ..)
  refine sum_bij' (fun k _ => (k.val : ZMod (2*m))) (fun t ht => ⟨t.val,hf ht⟩) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_tagInterval,ZMod.val_natCast_of_lt (k.isLt.trans_le hM)]; exact (interval_iff j v k hM).mp (mem_filter.mp hk).2
  · intro t ht; exact mem_filter.mpr ⟨mem_univ _,(interval_iff j v _ hM).mpr (mem_tagInterval.mp ht)⟩
  · intro k _; exact Fin.ext (ZMod.val_natCast_of_lt (k.isLt.trans_le hM))
  · intro t _; exact ZMod.natCast_zmod_val _
  · intro k hk; exact hg k (mem_filter.mp hk).2
end Pose
end E66NativeMean
