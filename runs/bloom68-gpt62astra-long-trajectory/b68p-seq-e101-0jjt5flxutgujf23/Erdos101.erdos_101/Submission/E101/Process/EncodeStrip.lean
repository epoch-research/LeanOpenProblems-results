import Submission.E101.Process.EncodeWindow

/-! # Global distinct-name strip bill before taking a limit

`stripWires S g M` counts **names**, including a wire just once no matter how
many sites use it. Conversely every wire counted here does occur at a live
flag. At fixed time coordinate a single wire can cost at most `2*M+2` height
origins: no extra factor of `L` or number of flags occurs in this bill.
-/
namespace E101.Process
open Finset
open scoped Classical
noncomputable section

variable {gap c B : ℝ} (S : Restart.Sample gap c B)

/-- The original name read in the new lab. -/
def rootWire (g : Cell) (i : Flag) : Option S.W := wireAt S (Code.moveFlag g i)

theorem rootWire_eq_some_iff (g : Cell) (i : Flag) (w : S.W) : rootWire S g i = some w ↔
    ∃ r, siteCell S r = g+i.1 ∧ S.D.slot r i.2 = w := wireAt_eq_some_iff S _ _

theorem root_live_iff_wire (g : Cell) (i : Flag) : (rootCode S g).live i.1 = true ↔
    ∃ w, rootWire S g i = some w := by
  rw [root_live_iff]; simp only [rootWire_eq_some_iff]
  exact ⟨fun ⟨r,hr⟩ => ⟨_,r,hr,rfl⟩, fun ⟨_,r,hr,_⟩ => ⟨r,hr⟩⟩

theorem root_same_iff_wire (g : Cell) (i j : Flag) : (rootCode S g).same i j = true ↔
    ∃ w, rootWire S g i = some w ∧ rootWire S g j = some w := by
  change decide _ = true ↔ _
  rw [decide_eq_true_eq]; rfl

theorem root_off_of_wire (g : Cell) (i : Flag) {w : S.W} (h : rootWire S g i = some w) :
    (rootCode S g).off i = rootOff S g w := by
  obtain ⟨r,hr,rfl⟩ := (rootWire_eq_some_iff S g i w).1 h
  exact root_off_of_cell S g i hr

/-- The set of names in the open intercept strip in the translated lab. -/
def stripWires (g : Cell) (M : ℝ) : Finset S.W := univ.filter fun w => |rootOff S g w| < M

@[simp] theorem mem_stripWires (g : Cell) (M : ℝ) (w : S.W) :
    w ∈ stripWires S g M ↔ |rootOff S g w| < M := by simp [stripWires]

/-- There are no unobserved or dummy names in the global strip bill. -/
theorem mem_stripWires_iff_used (g : Cell) (M : ℝ) (w : S.W) : w ∈ stripWires S g M ↔
    ∃ i : Flag, rootWire S g i = some w ∧ |(rootCode S g).off i| < M := by
  rw [mem_stripWires]
  constructor
  · intro h
    obtain ⟨r,_,k,hk⟩ := S.good.shield.used w (mem_univ _)
    let i : Flag := (siteCell S r - g, k)
    have hr : siteCell S r = g+i.1 := by dsimp [i]; abel
    have hw := (rootWire_eq_some_iff S g i w).2 ⟨r,hr,hk⟩
    exact ⟨i,hw,by rwa [root_off_of_wire S g i hw]⟩
  · rintro ⟨i,hw,h⟩; rwa [root_off_of_wire S g i hw] at h

/-- Integer height origins for a single affine wire at a fixed time. The
ambient finite axis can be arbitrary, and `M` need not be integral. -/
theorem strip_axis_card_le (A : Finset ℤ) (u : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ((A.filter (fun y : ℤ => |u-(y:ℝ)| < M)).card : ℝ) ≤ 2*M+2 := by
  let lo := ⌊u-M⌋
  let hi := ⌊u+M⌋
  have ord : lo ≤ hi := Int.floor_mono (by linarith)
  have sub : A.filter (fun y : ℤ => |u-(y:ℝ)| < M) ⊆ Icc lo hi := by
    intro y hy
    obtain ⟨a,b⟩ := abs_lt.1 (mem_filter.1 hy).2
    refine mem_Icc.2 ⟨?_,Int.le_floor.2 (by linarith)⟩
    simpa only [Int.floor_intCast] using (Int.floor_mono (by linarith : u-M ≤ (y:ℝ)))
  have len : (((Icc lo hi).card : ℕ) : ℤ) = hi+1-lo := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
  calc
    _ ≤ ((Icc lo hi).card : ℝ) := by exact_mod_cast card_le_card sub
    _ = (hi : ℝ)+1-lo := by exact_mod_cast len
    _ ≤ _ := by dsimp only [hi, lo]; linarith [Int.floor_le (u+M), Int.lt_floor_add_one (u-M)]

/-- Fubini on finite sets: first charge a name, then choose the time origin,
then count admissible integer heights. -/
theorem sum_stripWires_eq (M : ℝ) :
    ∑ g ∈ rootWindow S.L, ((stripWires S g M).card : ℝ) =
      ∑ w : S.W, ∑ t ∈ rootAxis S.L, (((rootAxis S.L).filter (fun y : ℤ =>
        |S.D.off w + S.D.vel w * (t : ℝ) - (y : ℝ)| < M)).card : ℝ) := by
  calc
    _ = ∑ g ∈ rootWindow S.L, ∑ w : S.W, if |rootOff S g w| < M then (1:ℝ) else 0 := by
      simp only [sum_boole, stripWires]
    _ = ∑ w : S.W, ∑ g ∈ rootWindow S.L, if |rootOff S g w| < M then (1:ℝ) else 0 := sum_comm
    _ = _ := by
      simp only [rootWindow, sum_product, rootOff]
      apply sum_congr rfl; intro w _
      apply sum_congr rfl; intro t _
      exact sum_boole (fun y : ℤ => |S.D.off w + S.D.vel w * (t : ℝ) - (y : ℝ)| < M) _

theorem sum_stripWires_le {M : ℝ} (hM : 0 ≤ M) :
    ∑ g ∈ rootWindow S.L, ((stripWires S g M).card : ℝ) ≤
      (Fintype.card S.W : ℝ) * (rootAxis S.L).card * (2*M+2) := by
  rw [sum_stripWires_eq]
  calc
    _ ≤ ∑ _w : S.W, ∑ _t ∈ rootAxis S.L, (2*M+2) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => strip_axis_card_le _ _ hM
    _ = _ := by simp only [sum_const, nsmul_eq_mul, card_univ, mul_assoc]

/-- The normalized global bill, uniform in the sample, with absolute
constant **one**. Only `card W ≤ B*L` is used here; no regularity of the
positions or distribution of the slopes is needed for the estimate. -/
theorem rootMean_stripWires_le {M : ℝ} (hM : 0 ≤ M) :
    rootMean S.L (fun g => ((stripWires S g M).card : ℝ)) ≤ B*(M+1) := by
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt S.good.one_le)
  have hB := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans S.good.wires) hL
  have axis : 2*(S.L : ℝ) ≤ (rootAxis S.L).card := by rw [rootAxis_card]; push_cast; linarith
  have wireArea : (Fintype.card S.W : ℝ)*2 ≤ B*(rootAxis S.L).card := calc
    _ ≤ B*S.L*2 := mul_le_mul_of_nonneg_right S.good.wires (by norm_num)
    _ = B*(2*S.L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left axis hB
  rw [rootMean, div_le_iff₀ (by exact_mod_cast (rootWindow_nonempty S.L).card_pos)]
  calc
    _ ≤ _ := sum_stripWires_le S hM
    _ = ((Fintype.card S.W : ℝ)*2)*(rootAxis S.L).card*(M+1) := by ring
    _ ≤ (B*(rootAxis S.L).card)*(rootAxis S.L).card*(M+1) := by gcongr
    _ = _ := by rw [rootWindow, card_product, Nat.cast_mul]; ring

end
end E101.Process
