import Submission.E101.Weld.TileComplete
import Submission.E101.Weld.TileMass
import Submission.E101.Process.Record

/-! # The actual, translated physical tile and its entire intercept strip

The canonical representatives need not lie anywhere near the tile. Cell
locations can equal 1; floor-address the physical point, not its cell. -/
namespace E101.Bridge.Local
open Process Weld MeasureTheory Finset Stationary
open scoped Classical
noncomputable section

def corner (s : ℕ) (u : Weld.Tile) : Cell := (u.1*s,u.2*s)

/-- `∅` is used only to totalize an infinite list. All actual-list lemmas
below identify the set on the simultaneous locally finite locus. -/
def collect {I : Type*} (S : Set I) : Finset I := if h : S.Finite then h.toFinset else ∅

theorem mem_collect {I : Type*} {S : Set I} (h : S.Finite) (i : I) : i ∈ collect S ↔ i ∈ S := by simp [collect,h]
theorem of_mem_collect {I : Type*} {S : Set I} {i : I} (h : i ∈ collect S) : i ∈ S := by
  by_cases hf : S.Finite; exact (mem_collect hf _).1 h; simp [collect,hf] at h

theorem measurable_collect {Ω I : Type*} [MeasurableSpace Ω] [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {S : Ω → Set I} (h : ∀ i, Measurable fun z => i ∈ S z) : Measurable fun z => collect (S z) := by
  have mf : Measurable fun z => (S z).Finite := by
    have e (z) : (S z).Finite ↔ ∃ T : Finset I, ∀ i, i ∈ S z ↔ i ∈ T :=
      ⟨fun f => ⟨f.toFinset,fun _ => f.mem_toFinset.symm⟩,fun ⟨T,hT⟩ => T.finite_toSet.subset fun i hi => (hT i).mp hi⟩
    simp only [e]; exact Measurable.exists fun T => Measurable.forall fun i => (h i).iff measurable_const
  apply measurable_finset_iff.mpr; intro i
  have e (z) : i ∈ collect (S z) ↔ (S z).Finite ∧ i ∈ S z := by by_cases hf : (S z).Finite <;> simp [collect,hf]
  simp only [e]; exact mf.and (h i)

abbrev LocallyFinite (x : Code) := ∀ M : ℝ, {i : Flag | isRep x i ∧ |x.off i| < M}.Finite

def strip (w : ℝ) (x : Code) := collect {i : Flag | isRep x i ∧ |x.off i| ≤ w}

def wires (A : ℝ) (s : ℕ) (u : Weld.Tile) (x : Code) := collect
  {i : Flag | isRep x i ∧ |x.off i + x.vel i*((u.1:ℝ)*s) - (u.2:ℝ)*s| ≤ A*s}

theorem mem_strip {x : Code} (hf : LocallyFinite x) (w : ℝ) (i : Flag) :
    i ∈ strip w x ↔ isRep x i ∧ |x.off i| ≤ w :=
  mem_collect ((hf (w+1)).subset fun _ h => ⟨h.1,by linarith [h.2]⟩) _

theorem mem_wires {x : Code} (hf : LocallyFinite x) (A : ℝ) (s : ℕ) (u : Weld.Tile) (i : Flag) :
    i ∈ wires A s u x ↔ isRep x i ∧ |x.off i + x.vel i*((u.1:ℝ)*s) - (u.2:ℝ)*s| ≤ A*s :=
  mem_collect (finite_offset_list _ hf ..) _

theorem measurable_strip (w : ℝ) : Measurable (strip w) :=
  measurable_collect fun i => (measurable_isRep i).and (measurableSet_le (Code.measurable_off i).abs measurable_const).mem

theorem addr_iff {s : ℕ} (hs : 0 < s) (u : Weld.Tile) (q : CrossPlane) :
    addr s q = u ↔ (q.1 - ((corner s u).1:ℝ),q.2 - ((corner s u).2:ℝ)) ∈ crossSquare s := by
  have pos : (0:ℝ) < s := Nat.cast_pos.mpr hs
  obtain ⟨i,j⟩ := u
  simp only [addr,Prod.mk.injEq,Int.floor_eq_iff,le_div_iff₀ pos,div_lt_iff₀ pos,crossSquare,
    Set.mem_prod,Set.mem_Ico,corner,Int.cast_mul,Int.cast_natCast]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

def rows (s : ℕ) (u : Weld.Tile) (x : Code) := collect {p : Cell | x.live p = true ∧ addr s (x.pos p) = u}

theorem mem_rows {s : ℕ} (hs : 0 < s) (u : Weld.Tile) (x : Code) (p : Cell) :
    p ∈ rows s u x ↔ x.live p = true ∧ addr s (x.pos p) = u := by
  apply mem_collect
  let g := corner s u
  apply ((Set.finite_Icc (g.1-1) (g.1+s)).prod (Set.finite_Icc (g.2-1) (g.2+s))).subset
  rintro q ⟨_,hq⟩; obtain ⟨⟨l,r⟩,b,t⟩ := (addr_iff hs u _).mp hq
  have bound {i j : ℤ} {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (lo : 0 ≤ (i:ℝ) + v - j) (up : (i:ℝ)+v-j < s) :
      j-1 ≤ i ∧ i ≤ j+s := by constructor <;> apply (Int.cast_le (R := ℝ)).mp <;> push_cast <;> linarith [hv.1,hv.2]
  exact ⟨bound ((x.1 q).2.1.1).property l r,bound ((x.1 q).2.1.2).property b t⟩

theorem measurable_rows (s : ℕ) (u : Weld.Tile) : Measurable (rows s u) :=
  measurable_collect fun p => ((Code.continuous_live p).measurable.eq_const true).and
    (((measurable_addr _).comp (Code.continuous_pos p).measurable).eq_const u)

theorem rows_shift {s : ℕ} (hs : 0 < s) (u : Weld.Tile) (x : Code) :
    (rows s (0,0) (Code.shift (corner s u) x)).image (corner s u + ·) = rows s u x := by
  let g := corner s u
  have eqn p : p ∈ rows s (0,0) (Code.shift g x) ↔ g+p ∈ rows s u x := by
    simp only [mem_rows hs,Code.shift_live,Code.shift_pos,addr_iff hs,corner,Int.zero_mul,Int.cast_zero,sub_zero,
      Prod.fst_sub,Prod.snd_sub,g]
  ext p; constructor
  · intro hp; obtain ⟨q,hq,rfl⟩ := mem_image.mp hp; exact (eqn q).1 hq
  · intro hp; exact mem_image.mpr ⟨-g+p,(eqn _).2 (by simpa using hp),by simp [g]⟩

/-- The inverse reindexing: old canonical whole-wire name to receiving
canonical name, not merely translation of the old representative flag. -/
def receive (g : Cell) (x : Code) (i : Flag) := repOf (Code.shift g x) (Code.moveFlag (-g) i)

theorem strip_receive {x : Code} (h : NameLaw x) (hf : LocallyFinite x) {A : ℝ} {s : ℕ} (u : Weld.Tile)
    (newFin : LocallyFinite (Code.shift (corner s u) x)) :
    Set.BijOn (receive (corner s u) x) (wires A s u x) (strip (A*s) (Code.shift (corner s u) x)) := by
  let g := corner s u
  let e := h.shiftRepEquiv g
  have eqn (i : Rep (Code.shift g x)) : (i:Flag) ∈ strip (A*s) (Code.shift g x) ↔ (e i : Flag) ∈ wires A s u x := by
    rw [mem_strip newFin,mem_wires hf,h.shiftRepEquiv_off]
    rw [and_iff_right i.property,and_iff_right (e i).property]; simp [e,g,corner]
  have ret (i : Rep x) : receive g x i = (e.symm i : Flag) := rfl
  refine ⟨?_,?_,?_⟩
  · intro i hi; let j : Rep x := ⟨i,((mem_wires hf _ _ _ _).mp hi).1⟩
    change receive g x j ∈ _; rw [ret]; exact (eqn _).2 (by simpa using hi)
  · intro i hi j hj same
    let p : Rep x := ⟨i,((mem_wires hf _ _ _ _).mp hi).1⟩
    let q : Rep x := ⟨j,((mem_wires hf _ _ _ _).mp hj).1⟩
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext (show receive g x p = receive g x q from same)))
  · intro j hj; let i : Rep (Code.shift g x) := ⟨j,((mem_strip newFin _ _).mp hj).1⟩
    exact ⟨e i,(eqn i).1 hj,(ret (e i)).trans (congrArg Subtype.val (e.symm_apply_apply i))⟩

end
end E101.Bridge.Local
