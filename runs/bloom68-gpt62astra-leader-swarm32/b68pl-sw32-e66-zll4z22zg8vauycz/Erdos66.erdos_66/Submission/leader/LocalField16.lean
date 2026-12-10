import Submission.Local
import Submission.CRVParabola19
/-! Concrete chart API for natural roots inside rolling buffered field charts. -/

namespace Erdos66.Roll
open Finset
variable (M : Model)

local instance (M : Model) (c : ℕ) : Fact (M.p c).Prime := ⟨M.prime_p c⟩

/-- The natural complementary coordinate in a digit of modulus `p` is field subtraction,
provided the subtracted digit is in its canonical range. -/
theorem complement_cast {p X x : ℕ} (hx : x < p) :
    (complement p X x : ZMod p) = (X : ZMod p) - (x : ZMod p) := by
  unfold complement
  have h : x ≤ X + p := by omega
  rw [ZMod.natCast_mod, Nat.cast_sub h, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- The decoded ordinate of the parabola as a field element. -/
theorem Model.cast_decCoord (c i x : ℕ) :
    (M.decCoord c i x : ZMod (M.p c)) = (x : ZMod (M.p c))^2 / (M.slope c i : ZMod (M.p c)) := by
  simp only [Model.decCoord, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val,
    div_eq_mul_inv]

theorem Model.decCoord_lt (c i x : ℕ) : M.decCoord c i x < M.p c :=
  Nat.mod_lt _ (M.prime_p c).pos

/-- The original raw chart congruence, with canonical ordinate, is decoding at the stated abscissa. -/
theorem Model.eq_decCoord_iff (c i x y : ℕ) (hy : y < M.p c)
    (hs : (M.slope c i : ZMod (M.p c)) ≠ 0) :
    y = M.decCoord c i x ↔ (y * M.slope c i) % M.p c = x^2 % M.p c := by
  have heq : y = M.decCoord c i x ↔ (y : ZMod (M.p c)) = (M.decCoord c i x : ZMod (M.p c)) := by
    constructor
    · exact fun h => congrArg (Nat.cast : ℕ → ZMod (M.p c)) h
    · intro h
      simpa only [ZMod.val_natCast_of_lt hy, ZMod.val_natCast_of_lt (M.decCoord_lt c i x)] using
        congrArg ZMod.val h
  rw [heq, M.cast_decCoord, eq_div_iff hs]
  change _ ↔ y * M.slope c i ≡ x^2 [MOD M.p c]
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_pow]

/-- Field predicate attached to a natural slope-label pair and arbitrary field target. -/
def Model.fieldRoot (c i j : ℕ) (X Y x : ZMod (M.p c)) : Prop :=
  x^2 / (M.slope c i : ZMod (M.p c)) + (X-x)^2 / (M.slope c j : ZMod (M.p c)) = Y

/-- Transfer a concrete pair root to the field. Only the right hand ordinate needs to be canonical. -/
theorem Model.root_iff_fieldRoot (c i j X Y x : ℕ) (hY : Y < M.p c) :
    M.root c i j X Y x ↔ x < M.p c ∧ M.fieldRoot c i j X Y x := by
  unfold Model.root Model.fieldRoot
  apply and_congr_right
  intro hx
  have key : ((M.decCoord c i x + M.decCoord c j (complement (M.p c) X x) : ℕ) : ZMod (M.p c)) =
      (Y : ZMod (M.p c)) ↔ _ :=
    ZMod.natCast_eq_natCast_iff _ _ _
  change _ ↔ _ ≡ _ [MOD _] at key
  change _ ↔ _ % M.p c = Y % M.p c at key
  rw [Nat.mod_eq_of_lt hY, Nat.cast_add, M.cast_decCoord, M.cast_decCoord, complement_cast hx] at key
  exact key.symm

theorem Model.root_val_iff (c i j : ℕ) (X Y x : ZMod (M.p c)) :
    M.root c i j X.val Y.val x.val ↔ M.fieldRoot c i j X Y x := by
  rw [M.root_iff_fieldRoot c i j _ _ _ (ZMod.val_lt _)]
  simp only [ZMod.val_lt, true_and, ZMod.natCast_zmod_val]

/-- Natural first coordinates of all chart pairs realizing the given target. -/
noncomputable def Model.rootFinset (c i j X Y : ℕ) : Finset ℕ := by
  classical exact (range (M.p c)).filter (M.root c i j X Y)

@[simp] theorem Model.mem_rootFinset {c i j X Y x : ℕ} :
    x ∈ M.rootFinset c i j X Y ↔ M.root c i j X Y x := by
  classical
  simp only [Model.rootFinset, mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨h.1,h⟩⟩

/-- First-coordinate count is unchanged on converting every bounded natural digit into `ZMod`. -/
theorem Model.card_rootFinset_eq_field (c i j X Y : ℕ) (hY : Y < M.p c) :
    (M.rootFinset c i j X Y).card = (univ.filter (fun z : ZMod (M.p c) =>
      z^2/(M.slope c i : ZMod (M.p c)) + (X-z)^2/(M.slope c j : ZMod (M.p c)) = Y)).card := by
  classical
  apply card_nbij' (Nat.cast : ℕ → ZMod (M.p c)) ZMod.val
  · intro x hx
    simpa only [mem_coe, mem_filter_univ, Model.fieldRoot] using
      ((M.root_iff_fieldRoot c i j X Y x hY).1 (M.mem_rootFinset.1 hx)).2
  · intro z hz
    apply M.mem_rootFinset.2
    rw [M.root_iff_fieldRoot _ _ _ _ _ _ hY, ZMod.natCast_zmod_val]
    refine ⟨ZMod.val_lt _, ?_⟩
    simpa only [Model.fieldRoot, mem_coe, mem_filter_univ] using hz
  · intro x hx
    exact ZMod.val_natCast_of_lt (M.mem_rootFinset.1 hx).1
  · intro z _
    exact ZMod.natCast_zmod_val _

/-- The ordered curved-chart count at this concrete digit is exactly the CRV character count. -/
theorem Model.card_rootFinset_eq (c i j X Y : ℕ) (hp : M.p c ≠ 2) (hY : Y < M.p c)
    (hu : (M.slope c i : ZMod (M.p c)) ≠ 0) (hv : (M.slope c j : ZMod (M.p c)) ≠ 0)
    (hs : (M.slope c i : ZMod (M.p c)) + M.slope c j ≠ 0) :
    ((M.rootFinset c i j X Y).card : ℤ) =
      1 + quadraticChar (ZMod (M.p c)) (M.slope c i : ZMod (M.p c)) *
        quadraticChar (ZMod (M.p c)) (M.slope c j : ZMod (M.p c)) *
        quadraticChar (ZMod (M.p c)) (((M.slope c i : ZMod (M.p c)) + M.slope c j)*Y - X^2) := by
  rw [M.card_rootFinset_eq_field c i j X Y hY]
  apply Erdos66.CRV.card_sum_two_parabolas _ _ _ _ _ hu hv hs
  simpa only [ZMod.ringChar_zmod_n] using hp

/-- Uniform bound for one pair of allowable slopes. Holds for arbitrary (even noncanonical)
natural targets, including the small prime 2. -/
theorem Model.card_rootFinset_le_two (c i j X Y : ℕ)
    (hu : (M.slope c i : ZMod (M.p c)) ≠ 0) (hv : (M.slope c j : ZMod (M.p c)) ≠ 0)
    (hs : (M.slope c i : ZMod (M.p c)) + M.slope c j ≠ 0) :
    (M.rootFinset c i j X Y).card ≤ 2 := by
  classical
  by_cases hp : M.p c = 2
  · calc (M.rootFinset c i j X Y).card ≤ (range (M.p c)).card := card_le_card (filter_subset _ _)
         _ = 2 := by simp only [card_range,hp]
  by_cases hY : Y < M.p c
  · have he := M.card_rootFinset_eq c i j X Y hp hY hu hv hs
    have hchar (z : ZMod (M.p c)) : quadraticChar (ZMod (M.p c)) z = 0 ∨
        quadraticChar (ZMod (M.p c)) z = -1 ∨ quadraticChar (ZMod (M.p c)) z = 1 := by
      by_cases hz : z = 0
      · exact Or.inl (quadraticChar_eq_zero_iff.2 hz)
      · rcases quadraticChar_dichotomy hz with h | h <;> tauto
    rcases quadraticChar_dichotomy hu with h | h <;>
      rcases quadraticChar_dichotomy hv with h' | h' <;>
      rcases hchar (((M.slope c i : ZMod (M.p c)) + M.slope c j)*Y - X^2) with hh|hh|hh <;>
      simp only [h,h',hh] at he <;> omega
  · have hnil : M.rootFinset c i j X Y = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro x hx
      obtain ⟨_,he⟩ := M.mem_rootFinset.1 hx
      exact hY (he ▸ Nat.mod_lt _ (M.prime_p c).pos)
    simp only [hnil,card_empty,zero_le]

/-- Natural Hue collision is exactly failure of distinct field roots to have distinct
natural colors after canonical representatives are selected. -/
theorem Model.collision_iff_field (c i j X Y : ℕ) (hY : Y < M.p c) :
    M.collision c i j X Y ↔ ∃ z z' : ZMod (M.p c), M.fieldRoot c i j X Y z ∧
      M.fieldRoot c i j X Y z' ∧ z ≠ z' ∧ M.hue c i z.val = M.hue c i z'.val := by
  constructor
  · rintro ⟨x,x',hx,hx',hn,hh⟩
    rw [M.root_iff_fieldRoot c i j X Y _ hY] at hx hx'
    refine ⟨x,x',hx.2,hx'.2,fun he => hn ?_,?_⟩
    · simpa only [ZMod.val_natCast_of_lt hx.1, ZMod.val_natCast_of_lt hx'.1] using congrArg ZMod.val he
    · simpa only [ZMod.val_natCast_of_lt hx.1, ZMod.val_natCast_of_lt hx'.1] using hh
  · rintro ⟨z,z',hz,hz',hn,hh⟩
    refine ⟨z.val,z'.val,?_,?_,fun h => hn (ZMod.val_injective _ h),hh⟩
    · rw [M.root_iff_fieldRoot c i j X Y _ hY,ZMod.natCast_zmod_val]
      exact ⟨ZMod.val_lt _,hz⟩
    · rw [M.root_iff_fieldRoot c i j X Y _ hY,ZMod.natCast_zmod_val]
      exact ⟨ZMod.val_lt _,hz'⟩

/-- On a target with no color collision, a first-coordinate color identifies a unique root. -/
theorem Model.eq_of_root_of_hue_eq {c i j X Y x x' : ℕ} (hgood : ¬ M.collision c i j X Y)
    (hx : M.root c i j X Y x) (hx' : M.root c i j X Y x')
    (hh : M.hue c i x = M.hue c i x') : x = x' := by
  by_contra h
  exact hgood ⟨x,x',hx,hx',h,hh⟩

end Erdos66.Roll
