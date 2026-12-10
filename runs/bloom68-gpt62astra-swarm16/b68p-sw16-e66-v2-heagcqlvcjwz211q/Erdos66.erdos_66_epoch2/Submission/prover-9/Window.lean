import Submission.Carry

/-! # Sliding mixed-radix windows, indexed by raw low and high coordinates

`Table` limits a summand to local sets of digits on a contiguous list of
positions; the low residue and high quotient are stored separately in a context.
When two contexts use different windows, `rebase` factors off the unmatched
parts on either side of any common interior window. -/

namespace Erdos66.Window
open Finset Erdos66.Carry

/-- Global list of radices. All indices start at the least significant digit. -/
structure Radix where
  base : ℕ → ℕ
  pos (j : ℕ) : 0 < base j

namespace Radix
variable (b : Radix)

/-- Product of the radices on `[lo,lo+len)`. -/
def width (lo len : ℕ) : ℕ := ∏ j ∈ range len, b.base (lo+j)
abbrev period (cut : ℕ) := b.width 0 cut

theorem width_zero (lo : ℕ) : b.width lo 0 = 1 := by simp [width]
theorem width_succ (lo len : ℕ) : b.width lo (len+1) = b.base lo * b.width (lo+1) len := by
  simp only [width, prod_range_succ', Nat.add_zero]
  rw [mul_comm]; congr 1
  exact prod_congr rfl (fun j _ => by congr 1; omega)
theorem width_add (lo a z : ℕ) : b.width lo (a+z) = b.width lo a * b.width (lo+a) z := by
  simp [width, prod_range_add, Nat.add_assoc]
theorem width_pos (lo len : ℕ) : 0 < b.width lo len := prod_pos (by intros; apply b.pos)
theorem period_add (lo len : ℕ) : b.period (lo+len) = b.period lo * b.width lo len := by
  simpa [period] using b.width_add 0 lo len

/-- Digit at index `j` of a nonnegative integer. -/
def digit (n j : ℕ) : ℕ := (n/b.period j)%b.base j
@[simp] theorem digit_lt (n j : ℕ) : b.digit n j < b.base j := Nat.mod_lt _ (b.pos j)
end Radix

/-- A profile of admissible digits, one finite set per global index. We only
inspect this table in the context's current window. -/
structure Table (b : Radix) where
  digits : ℕ → Finset ℕ
  digit_lt {j a} : a ∈ digits j → a < b.base j

namespace Table
variable {b : Radix}

/-- All represented integers for this (relative, normalized) window. -/
def slice (D : Table b) (lo len : ℕ) : Finset ℕ := match len with
  | 0 => {0}
  | n+1 => join (b.base lo) (D.digits lo) (D.slice (lo+1) n)

@[simp] theorem slice_zero (D : Table b) (lo : ℕ) : D.slice lo 0 = {0} := rfl

theorem slice_lt_width (D : Table b) (lo len : ℕ) : ∀ a ∈ D.slice lo len, a < b.width lo len := by
  induction len generalizing lo with
  | zero => simp [b.width_zero]
  | succ n ih =>
    intro a h
    rw [b.width_succ]
    change a ∈ join _ _ _ at h
    obtain ⟨⟨l,q⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hl,hq⟩ := mem_product.mp hp
    have hsmall := D.digit_lt hl
    have hmul := Nat.mul_le_mul_left (b.base lo) (ih (lo+1) _ hq)
    rw [Nat.mul_succ] at hmul
    dsimp at *
    omega

theorem join_assoc (r s : ℕ) (L M H : Finset ℕ) :
    join r L (join s M H) = join (r*s) (join r L M) H := by
  ext k
  constructor
  · intro hk
    obtain ⟨⟨l,u⟩,hm,rfl⟩ := mem_image.mp hk
    obtain ⟨hl,hu⟩ := mem_product.mp hm
    obtain ⟨⟨m,h⟩,hm,hu'⟩ := mem_image.mp hu
    obtain ⟨hmm,hh⟩ := mem_product.mp hm
    dsimp at *; subst u
    refine mem_image.mpr ⟨(l+r*m,h), mem_product.mpr ⟨?_,hh⟩,by dsimp; ring⟩
    exact mem_image.mpr ⟨(l,m), mem_product.mpr ⟨hl,hmm⟩,rfl⟩
  · intro hk
    obtain ⟨⟨u,h⟩,hm,rfl⟩ := mem_image.mp hk
    obtain ⟨hu,hh⟩ := mem_product.mp hm
    obtain ⟨⟨l,m⟩,hl,hu'⟩ := mem_image.mp hu
    obtain ⟨hll,hmm⟩ := mem_product.mp hl
    dsimp at *; subst u
    refine mem_image.mpr ⟨(l,m+s*h), mem_product.mpr ⟨hll,?_⟩,by dsimp; ring⟩
    exact mem_image.mpr ⟨(m,h), mem_product.mpr ⟨hmm,hh⟩,rfl⟩

@[simp] theorem join_left_zero (S : Finset ℕ) : join 1 {0} S = S := by
  ext x
  simp [mem_join (r:=1) (L:={0}) (by decide) (by simp), Nat.mod_one]

theorem slice_add (D : Table b) (lo a z : ℕ) :
    D.slice lo (a+z) = join (b.width lo a) (D.slice lo a) (D.slice (lo+a) z) := by
  induction a generalizing lo with
  | zero => simp [b.width_zero]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [slice, b.width_succ]
    rw [ih, join_assoc]
    congr 2; omega

/-- A whole raw context fiber; the raw tags are the residue modulo the low
cutoff and the quotient at the upper cutoff. -/
def fiber (D : Table b) (lo len low high : ℕ) : Finset ℕ :=
  join (b.period lo) {low} (join (b.width lo len) (D.slice lo len) {high})

theorem mem_fiber (D : Table b) (lo len low high x : ℕ) (hlow : low < b.period lo) :
    x ∈ D.fiber lo len low high ↔ x % b.period lo = low ∧
      (x / b.period lo) % b.width lo len ∈ D.slice lo len ∧ x / b.period (lo+len) = high := by
  simp [fiber, mem_join (L:={low}) (b.width_pos 0 lo) (by simpa using hlow),
    mem_join (b.width_pos lo len) (D.slice_lt_width lo len), b.period_add, Nat.div_div_eq_div_mul]

/-- Rebase around an arbitrary subwindow, not necessarily using all active digits. -/
theorem rebase (D : Table b) (lo cutL core cutR low high : ℕ) :
    D.fiber lo (cutL+core+cutR) low high =
      join (b.period (lo+cutL))
        (join (b.period lo) {low} (D.slice lo cutL))
        (join (b.width (lo+cutL) core) (D.slice (lo+cutL) core)
          (join (b.width (lo+cutL+core) cutR) (D.slice (lo+cutL+core) cutR) {high})) := by
  rw [fiber,b.period_add]
  conv_lhs =>
    rw [Nat.add_assoc,b.width_add,D.slice_add, ← join_assoc]
    enter [3,3]
    rw [b.width_add,D.slice_add, ← join_assoc]
  rw [join_assoc]


/-- Carry cells of an actual integer target in a local window (`n` is the
quotient of the global target by the common lower period). -/
def cells (D E : Table b) (lo len n : ℕ) : List Cell := match len with
  | 0 => []
  | k+1 => ⟨b.base lo, D.digits lo, E.digits lo, n % b.base lo,
    fun _ ha => D.digit_lt ha, fun _ hb => E.digit_lt hb, Nat.mod_lt _ (b.pos _)⟩ ::
    cells D E (lo+1) k (n / b.base lo)

@[simp] theorem cells_width (D E : Table b) (lo len n : ℕ) :
    Cell.width (D.cells E lo len n) = b.width lo len := by
  induction len generalizing lo n with
  | zero => simp [Cell.width,cells,b.width_zero]
  | succ k ih =>
    rw [b.width_succ]
    change _ * Cell.width (D.cells E (lo+1) k (n/b.base lo)) = _
    rw [ih]

@[simp] theorem cells_target (D E : Table b) (lo len n : ℕ) :
    Cell.targetSum (D.cells E lo len n) = n % b.width lo len := by
  induction len generalizing lo n with
  | zero => simp [Cell.targetSum,cells,b.width_zero,Nat.mod_one]
  | succ k ih =>
    rw [b.width_succ,Nat.mod_mul]
    change _ + _ * Cell.targetSum (D.cells E (lo+1) k (n/b.base lo)) = _
    rw [ih]

@[simp] theorem cells_left (D E : Table b) (lo len n : ℕ) :
    Cell.leftSet (D.cells E lo len n) = D.slice lo len := by
  induction len generalizing lo n with
  | zero => rfl
  | succ k ih => change join _ _ (Cell.leftSet _) = join _ _ _; rw [ih]

@[simp] theorem cells_right (D E : Table b) (lo len n : ℕ) :
    Cell.rightSet (D.cells E lo len n) = E.slice lo len := by
  induction len generalizing lo n with
  | zero => rfl
  | succ k ih => change join _ _ (Cell.rightSet _) = join _ _ _; rw [ih]

/-- Exact row evaluator for two fibers, possibly with different exterior
sizes collapsed into *arbitrary* low/high finite sets. -/
theorem kernel_around (D E : Table b) (lo len n : ℕ) (A B X Y : Finset ℕ)
    (hA : ∀ x ∈ A, x < b.period lo) (hB : ∀ x ∈ B, x < b.period lo) (c : Fin 2) :
    kernel 1 (join (b.period lo) A (join (b.width lo len) (D.slice lo len) X))
      (join (b.period lo) B (join (b.width lo len) (E.slice lo len) Y)) n c 0 =
      (kernel (b.period lo) A B (n % b.period lo) *
        (((D.cells E lo len (n/b.period lo)).map Cell.mat).prod *
          kernel 1 X Y (n / b.period (lo+len)))) c 0 := by
  have h := congrFun (congrFun (Cell.kernel_window (D.cells E lo len (n/b.period lo))
    (u := n / b.period (lo+len)) A B X Y hA hB (Nat.mod_lt n (b.width_pos 0 lo))) c) (0:Fin 2)
  rw [cells_target, cells_width, cells_left, cells_right, b.period_add, ← Nat.div_div_eq_div_mul,
    Nat.mod_add_div, Nat.mod_add_div] at h
  rw [b.period_add, ← Nat.div_div_eq_div_mul]
  convert h using 1; simp [kernel]


theorem mem_middle_iff (D : Table b) (lo len x : ℕ) :
    x / b.period lo % b.width lo len ∈ D.slice lo len ↔
      ∀ j, lo ≤ j → j < lo+len → b.digit x j ∈ D.digits j := by
  induction len generalizing lo with
  | zero => simp [b.width_zero, Nat.mod_one]; omega
  | succ k ih =>
    rw [b.width_succ,slice,mem_join (b.pos _) (fun _ h => D.digit_lt h),
      Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
    have hpi : b.period (lo+1) = b.period lo * b.base lo := by
      rw [b.period_add,b.width_succ,b.width_zero,mul_one]
    rw [Nat.div_div_eq_div_mul, ← hpi, ih]
    constructor
    · rintro ⟨hl,hs⟩ j hj hj'
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact hl
      · apply hs <;> omega
    · intro hall
      refine ⟨hall _ le_rfl (by omega), fun j hj hj' => hall j (by omega) (by omega)⟩

theorem fiber_iff (D : Table b) (lo len low high x : ℕ) (hlow : low < b.period lo) :
    x ∈ D.fiber lo len low high ↔ x%b.period lo = low ∧
      (∀ j, lo ≤ j → j < lo+len → b.digit x j ∈ D.digits j) ∧ x / b.period (lo+len) = high := by
  rw [mem_fiber _ _ _ _ _ _ hlow,mem_middle_iff]

def lowSection (D : Table b) (lo common low : ℕ) :=
  join (b.period lo) {low} (D.slice lo (common-lo))

def highSection (D : Table b) (common hi top : ℕ) :=
  join (b.width common (hi-common)) (D.slice common (hi-common)) {top}

theorem lowSection_lt (D : Table b) {lo common low : ℕ} (hlo : lo≤common)
    (hr : low < b.period lo) : ∀ a ∈ D.lowSection lo common low, a < b.period common := by
  intro a ha
  rw [lowSection, mem_join (L:={low}) (b.width_pos 0 lo) (by simpa using hr)] at ha
  have h := D.slice_lt_width _ _ _ ha.2
  rw [Nat.div_lt_iff_lt_mul (b.width_pos 0 lo)] at h
  rwa [mul_comm, ← b.period_add, Nat.add_sub_of_le hlo] at h

theorem rebase_of_le (D : Table b) (lo len L U low high : ℕ) (hlo : lo≤L) (hLU : L≤U)
    (hhi : U≤lo+len) :
    D.fiber lo len low high =
      join (b.period L) (D.lowSection lo L low)
        (join (b.width L (U-L)) (D.slice L (U-L)) (D.highSection U (lo+len) high)) := by
  have h := D.rebase lo (L-lo) (U-L) (lo+len-U) low high
  simpa [lowSection,highSection,show L-lo+(U-L)+(lo+len-U)=len by omega,
    Nat.add_sub_of_le hlo,Nat.add_sub_of_le hLU] using h

end Table

/-- Raw context = era index, raw low residue, and raw top quotient. -/
@[ext] structure Raw where
  era : ℕ
  low : ℕ
  top : ℕ
  deriving DecidableEq

/-- A raw finite model may prescribe different digit tables for every context,
and can omit contexts altogether by not including them in `F`. -/
def rawSet {b : Radix} (lo len : ℕ → ℕ) (D : Raw → Table b) (v : Raw) :=
  (D v).fiber (lo v.era) (len v.era) v.low v.top

/-- The whole high tile underlying a raw context; independent of the low residue. -/
def tile (b : Radix) (lo len : ℕ → ℕ) (v : Raw) : Finset ℕ :=
  let U := b.period (lo v.era + len v.era)
  Ico (v.top*U) ((v.top+1)*U)

theorem mem_tile_iff {b : Radix} (lo len : ℕ → ℕ) (v : Raw) (x : ℕ) :
    x ∈ tile b lo len v ↔ x/b.period (lo v.era+len v.era) = v.top := by
  rw [tile,mem_Ico, ← Nat.div_lt_iff_lt_mul (b.width_pos ..), ← Nat.le_div_iff_mul_le (b.width_pos ..)]
  dsimp [Radix.period]
  omega

theorem pairwiseDisjoint_rawSet {b : Radix} (lo len : ℕ → ℕ) (D : Raw → Table b) (F : Finset Raw)
    (hlow : ∀ v∈F, v.low < b.period (lo v.era))
    (herra : ∀ v∈F, ∀ w∈F, v.era ≠ w.era → Disjoint (tile b lo len v) (tile b lo len w)) :
    (SetLike.coe F : Set Raw).PairwiseDisjoint (rawSet lo len D) := by
  intro v hv w hw hvw
  rw [Function.onFun, Finset.disjoint_left]
  intro x hxv hxw
  obtain ⟨hvlo,_,hvhi⟩ := ((D v).mem_fiber _ _ _ _ _ (hlow _ hv)).mp hxv
  obtain ⟨hwlo,_,hwhi⟩ := ((D w).mem_fiber _ _ _ _ _ (hlow _ hw)).mp hxw
  by_cases e : v.era = w.era
  · apply hvw
    exact Raw.ext e (by simpa [e] using hvlo.symm.trans (by simpa [e] using hwlo))
      (by simpa [e] using hvhi.symm.trans (by simpa [e] using hwhi))
  · exact Finset.disjoint_left.mp (herra _ hv _ hw e) ((mem_tile_iff _ _ _ _).mpr hvhi) ((mem_tile_iff _ _ _ _).mpr hwhi)


/-- Two contexts sharing a central window give an exact carry-matrix row, regardless
of unmatched seams and era labels. The raw coordinates may depend on a realization. -/
theorem raw_pair_kernel {b : Radix} (lo len : ℕ → ℕ) (D : Raw → Table b) (v w : Raw) (L U n : ℕ)
    (hL : lo v.era ≤ L) (hL' : lo w.era ≤ L) (hLU : L≤U)
    (hU : U ≤ lo v.era+len v.era) (hU' : U ≤ lo w.era+len w.era)
    (hv : v.low < b.period (lo v.era)) (hw : w.low < b.period (lo w.era)) :
    kernel 1 (rawSet lo len D v) (rawSet lo len D w) n 0 0 =
      (kernel (b.period L) ((D v).lowSection (lo v.era) L v.low)
           ((D w).lowSection (lo w.era) L w.low) (n % b.period L) *
        ((((D v).cells (D w) L (U-L) (n/b.period L)).map Cell.mat).prod *
          kernel 1 ((D v).highSection U (lo v.era+len v.era) v.top)
           ((D w).highSection U (lo w.era+len w.era) w.top) (n/b.period U))) 0 0 := by
  simp only [rawSet, (D v).rebase_of_le _ _ _ _ _ _ hL hLU hU,
    (D w).rebase_of_le _ _ _ _ _ _ hL' hLU hU']
  simpa [Nat.add_sub_of_le hLU] using (D v).kernel_around (D w) L (U-L) n _ _ _ _
    ((D v).lowSection_lt hL hv) ((D w).lowSection_lt hL' hw) 0

/-- The actual set of integers obtained from any finite raw activation.
No independence assumptions are needed for this decomposition. -/
def sample {b : Radix} (lo len : ℕ → ℕ) (D : Raw → Table b) (F : Finset Raw) : Set ℕ :=
  ↑(F.biUnion (rawSet lo len D))

theorem sumRep_sample {b : Radix} (lo len : ℕ → ℕ) (D : Raw → Table b) (F : Finset Raw) (n : ℕ)
    (hlow : ∀ v∈F, v.low < b.period (lo v.era))
    (herra : ∀ v∈F, ∀ w∈F, v.era ≠ w.era → Disjoint (tile b lo len v) (tile b lo len w)) :
    AdditiveCombinatorics.sumRep (sample lo len D F) n =
    ∑ v ∈ F, ∑ w ∈ F, kernel 1 (rawSet lo len D v) (rawSet lo len D w) n 0 0 :=
  sumRep_split F _ (pairwiseDisjoint_rawSet lo len D F hlow herra) (by simp [sample])

end Erdos66.Window
