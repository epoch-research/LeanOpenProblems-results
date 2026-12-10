import Submission.SyncedCarry
import Submission.TagAverage
import Submission.E66Layer

/-! # Construction of synchronized period certificates for a field layer

The period matrix retains the natural carry of a low tag digit while summing the high
parabola mask determined by that digit. The estimate for a cyclically complementary pair of
tags is inherited from `Family.Good.flat`; incomplete cycles cost only O(t/r).
-/

namespace Erdos66.SyncedCarry
open Finset
noncomputable section

/-- Boolean version of a binary carry, to interface with `TagAverage`. -/
def boolCarry (c : Fin 2) := decide (c = 1)

/-- Fraction of raw residues giving the prescribed output carry from the given input. -/
def branchFrac (r n : ℕ) (c e : Fin 2) : ℝ :=
    TagAverage.len r n c.val (boolCarry e) / (r:ℝ)

lemma branchFrac_rows {r n : ℕ} (hn : n<r) (c : Fin 2) :
    ∑ e : Fin 2, branchFrac r n c e = 1 := by
  have hr : (r:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hn).ne'
  have hc := c.isLt
  have hcut : TagAverage.cut n c.val ≤ r := by unfold TagAverage.cut; omega
  simp [Fin.sum_univ_two,branchFrac,boolCarry,TagAverage.len,Nat.cast_sub hcut, ← add_div,hr]

lemma branchFrac_nonneg (r n : ℕ) (c e : Fin 2) : 0 ≤ branchFrac r n c e := by
  unfold branchFrac; positivity

lemma branch_sum_eq {Y : Type*} [AddCommMonoid Y] {r n : ℕ} (hn : n<r) (c e : Fin 2)
    (f : ℕ → ℕ → Y) :
    (∑ u∈lowClip r n c e, f u (partner r n c e u)) =
    ∑ i∈range (TagAverage.len r n c.val (boolCarry e)),
      f (TagAverage.start n c.val (boolCarry e)+i)
        (TagAverage.target r n c.val (boolCarry e)-(TagAverage.start n c.val (boolCarry e)+i)) := by
  fin_cases e <;> simp [lowClip, partner, boolCarry, TagAverage.len,TagAverage.start,
    TagAverage.target,TagAverage.cut,sum_Ico_eq_sum_range]

/-- Reduce the value of a raw digit modulo the tag modulus. -/
def toTag (t : ℕ) [NeZero t] (a : ℕ) : Fin t :=
  ⟨a%t, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne t))⟩

lemma toTag_zmod (t : ℕ) [NeZero t] (a : ℕ) : (ZMod.finEquiv t).symm (a:ZMod t) = toTag t a := by
  cases t with
  | zero => exact (NeZero.ne (0:ℕ) rfl).elim
  | succ t => rfl

lemma toTag_layer (D : Layer.Family) (a : ℕ) : toTag D.t a = D.tag a := rfl

/-- Average over a single branch of a tag-derived function in finite tag coordinates. -/
lemma branch_avg_fin {t : ℕ} [NeZero t] {r n : ℕ} (hn : n<r) (c e : Fin 2)
    (f : Fin t → Fin t → ℝ) {M : ℝ} (hM : 0≤M) (hf : ∀ z z', |f z z'|≤M) :
    |(∑ u∈lowClip r n c e, f (toTag t u) (toTag t (partner r n c e u))) / r -
      branchFrac r n c e *
        ((∑ z : Fin t, f z (toTag t (TagAverage.target r n c.val (boolCarry e))-z)) / t)| ≤
      2*(t:ℝ)*M/r := by
  let E := (ZMod.finEquiv t).symm
  have aux := TagAverage.branch_tag_average (t:=t) hn (by have := c.isLt; omega : c.val≤1)
    (boolCarry e) (fun z z' ↦ f (E z) (E z')) hM (fun z z' ↦ hf ..)
  rw [branch_sum_eq hn c e (fun a b : ℕ ↦ f (toTag t a) (toTag t b))]
  have hs (v : ℕ) : (∑ z : ZMod t, f (E z) (E ((v:ZMod t)-z))) =
      ∑ z : Fin t, f z ((toTag t v)-z) :=
    Fintype.sum_equiv E.toEquiv _ _ (fun z ↦ by simp [E,toTag_zmod])
  simp_rw [hs] at aux
  simpa only [E,toTag_zmod,branchFrac] using aux

/-- General normalized single-axis score: all admissible high-digit pairs adding to the
target digit up to either outgoing carry. -/
def highScore (s m : ℕ) (h : ℝ) (A B : Finset ℕ) (i : Fin 2) : ℝ :=
    h * ∑ j : Fin 2, ∑ a∈A, ∑ b∈B, (dig s m a b i j:ℝ)

lemma highScore_nonneg {s m : ℕ} {h : ℝ} (hh : 0≤h) (A B : Finset ℕ) (i : Fin 2) :
    0 ≤ highScore s m h A B i := by unfold highScore; positivity

lemma part_tagged {r s n m : ℕ} (hn : n<r) (h : ℝ) (A B : ℕ → Finset ℕ) (c e i : Fin 2) :
    part (normT (h/r) (kernel r s n m (tagged r A) (tagged r B))) c e i =
      (∑ u∈lowClip r n c e, highScore s m h (A u) (B (partner r n c e u)) i) / r := by
  simp only [part,normT_apply,kernel_tagged hn,Nat.cast_sum,highScore]
  rw [← mul_sum, sum_comm, ← mul_sum]
  ring

/-- A paired cell with the high set a function of the low digit on each operand. -/
def tagCell {r s n m : ℕ} (hn : n<r) (hm : m<s) (A B : ℕ → Finset ℕ)
    (hA : ∀u, ∀a∈A u, a<s) (hB : ∀u, ∀a∈B u, a<s) : Cell :=
  {r,s,n,m,A:=tagged r A,B:=tagged r B,hn,hm,
   hA:=by rintro ⟨a,b⟩ hz; obtain ⟨ha,hb⟩ := mem_tagged.mp hz; exact ⟨ha,hA _ _ hb⟩,
   hB:=by rintro ⟨a,b⟩ hz; obtain ⟨ha,hb⟩ := mem_tagged.mp hz; exact ⟨ha,hB _ _ hb⟩}

/-- Generic tag averaging constructor. Here `h` is the normalization specific to the high
cell: `1` for two curves, `1/p` on a curve/full seam, `1/p²` for two unconstrained operands. -/
def prepare {t : ℕ} [NeZero t] {r s n m : ℕ} (hn : n<r) (hm : m<s)
    (A B : Fin t → Finset ℕ) (hA : ∀z, ∀u∈A z, u<s) (hB : ∀z, ∀u∈B z, u<s)
    (h lo hi M : ℝ) (hh : 0 ≤ h) (hl : 0 ≤ lo) (hu : 0 ≤ hi) (hM : 0 ≤ M)
    (hbound : ∀ z z' i, highScore s m h (A z) (B z') i ≤ M)
    (hmean : ∀ (b : Fin t) (i : Fin 2),
      lo ≤ ((∑ z:Fin t, highScore s m h (A z) (B (b-z)) i)/t) ∧
      ((∑ z:Fin t, highScore s m h (A z) (B (b-z)) i)/t) ≤ hi) : Prepared := by
  let d := tagCell hn hm (fun u ↦ A (toTag t u)) (fun u ↦ B (toTag t u))
    (fun _ ↦ hA _) (fun _ ↦ hB _)
  let F := normT (h/r) d.transfer
  have hclose (c e i : Fin 2) :
      |part F c e i - branchFrac r n c e *
        ((∑ z : Fin t, highScore s m h (A z) (B (toTag t (TagAverage.target r n c.val (boolCarry e))-z)) i)/t)|
          ≤ 2*(t:ℝ)*M/r := by
    change |part (normT (h/r) (kernel r s n m (tagged r (fun u ↦ A (toTag t u))) (tagged r (fun u ↦ B (toTag t u))))) c e i - _| ≤ _
    rw [part_tagged hn]
    exact branch_avg_fin hn c e (fun z w ↦ highScore s m h (A z) (B w) i) hM (fun z w ↦ by
      rw [abs_of_nonneg (highScore_nonneg hh ..)]; exact hbound ..)
  refine ⟨d,h/r,{ A:=F, P:=branchFrac r n, a:=lo,b:=hi,err:=2*t*M/r,
                    hP:=branchFrac_nonneg r n,rows:=branchFrac_rows hn,ha:=hl,hb:=hu,
                    herr:=by positivity,hA:=?_,below:=?_,above:=?_ }, rfl⟩
  · intro a b; exact mul_nonneg (div_nonneg hh (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · intro c e i
    have h₀ := (abs_le.mp (hclose c e i)).1
    have h₁ := mul_le_mul_of_nonneg_left (hmean (toTag t (TagAverage.target r n c.val (boolCarry e))) i).1
      (branchFrac_nonneg r n c e)
    linarith
  · intro c e i
    have h₀ := (abs_le.mp (hclose c e i)).2
    have h₁ := mul_le_mul_of_nonneg_left (hmean (toTag t (TagAverage.target r n c.val (boolCarry e))) i).2
      (branchFrac_nonneg r n c e)
    linarith


/-- A seam has exact mean without incomplete-cycle error: the unrestricted high operand
always supplies precisely the unique complementary digit. -/
def prepareExact {r s n m : ℕ} (hn : n<r) (hm : m<s) (A B : ℕ → Finset ℕ)
    (hA : ∀u, ∀a∈A u, a<s) (hB : ∀u, ∀a∈B u, a<s) (h : ℝ) (hh : 0≤h)
    (hscore : ∀ u v i, highScore s m h (A u) (B v) i = 1) : Prepared := by
  let d := tagCell hn hm A B hA hB
  let F := normT (h/r) d.transfer
  have hpart (c e i : Fin 2) : part F c e i = branchFrac r n c e := by
    change part (normT (h/r) (kernel r s n m (tagged r A) (tagged r B))) c e i = _
    rw [part_tagged hn]
    simp_rw [hscore]
    fin_cases e <;> simp [branchFrac, TagAverage.len, TagAverage.cut, lowClip,boolCarry]
  exact ⟨d, h/r, { A:=F,P:=branchFrac r n,a:=1,b:=1,err:=0,
                    hA:=fun _ _ ↦ mul_nonneg (div_nonneg hh (Nat.cast_nonneg _)) (Nat.cast_nonneg _),
                    hP:=branchFrac_nonneg r n,rows:=branchFrac_rows hn,ha:=by norm_num,hb:=by norm_num,herr:=by norm_num,
                    below:=by simp [hpart],above:=by simp [hpart]}, rfl⟩

lemma sum_free {s m a : ℕ} (hm : m<s) (ha : a<s) (i : Fin 2) :
    ∑ j : Fin 2, ∑ b∈range s, (dig s m a b i j:ℝ) = 1 := by
  have hbranch (j : Fin 2) : ∑ b∈range s, (dig s m a b i j:ℝ) =
      if a∈lowClip s m i j then 1 else 0 := by
    have heq (b : ℕ) (hb : b∈range s) : dig s m a b i j = bit (a∈lowClip s m i j ∧ b=partner s m i j a) := by
      simp [dig,bit,←clip_pair hm,ha,mem_range.mp hb]
    calc
      _ = ∑ b∈range s, (bit (a∈lowClip s m i j ∧ b=partner s m i j a):ℝ) :=
        sum_congr rfl (fun b hb ↦ congrArg _ (heq b hb))
      _ = _ := by
        by_cases h : a∈lowClip s m i j
        · have hv := ((clip_pair hm i j).mpr ⟨h,rfl⟩).2.1
          simp [bit,h,hv]
        · simp [bit,h]
  simp only [hbranch,Fin.sum_univ_two]
  by_cases h : a < m+1-i.val <;> simp [lowClip,ha,h,not_le_of_gt,not_lt.mp] at *

lemma highScore_free {s m : ℕ} (hm : m<s) (h : ℝ) (A : Finset ℕ) (hA : ∀a∈A, a<s)
    (i : Fin 2) : highScore s m h A (range s) i = h*A.card := by
  unfold highScore
  rw [sum_comm]
  congr 1
  calc
    _ = ∑ _∈A, (1:ℝ) := sum_congr rfl (fun a ha ↦ sum_free hm (hA a ha) i)
    _ = _ := by simp

lemma highScore_symm (s m : ℕ) (h : ℝ) (A B : Finset ℕ) (i : Fin 2) :
    highScore s m h A B i = highScore s m h B A i := by
  simp only [highScore]
  congr 1
  refine sum_congr rfl (fun j _ ↦ ?_)
  rw [sum_comm]
  simp only [dig,add_comm _ (_:ℕ)]

lemma highScore_raw (D : Layer.Family) (z w : Fin D.t) (m : ℕ) (i : Fin 2) :
    highScore (D.p^2) m 1 (D.raw z) (D.raw w) i = (∑ j, D.rawCount z w m i j : ℕ) := by
  simp [highScore,dig,bit,Layer.Family.rawCount,Layer.count]



namespace Prepared

/-- Nonnegativity follows from `Good.flat`; no extra condition on the numerical error is needed. -/
lemma error_nonneg {D : Layer.Family} {err rare : ℝ} (g : D.Good err rare) : 0≤err := by
  have hp : 0<D.p^2 := by have := D.hp; positivity
  have h := g.flat 0 0 0 hp
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) (Nat.cast_pos.mpr D.ht)

/-- The untrimmed certificate when both operands are restricted in a field layer. -/
def common {D : Layer.Family} {err rare : ℝ} (g : D.Good err rare) {r n m : ℕ}
    (hn : n<r) (hm : m<D.p^2) : Prepared := by
  have he := error_nonneg g
  have ht := Nat.cast_pos (α:=ℝ).mpr D.ht
  refine prepare hn hm D.raw D.raw D.raw_lt D.raw_lt 1 (max 0 (1-err)) (1+err) 8
    (by norm_num) (le_max_left ..) (by positivity) (by norm_num) ?_ ?_
  · intro z w i
    rw [highScore_raw,Fin.sum_univ_two]
    exact_mod_cast Nat.add_le_add (g.raw_count z w m i 0) (g.raw_count z w m i 1)
  · intro b i
    simp_rw [highScore_raw]
    have hf := abs_le.mp (g.flat b m i hm)
    rw [Nat.cast_sum] at hf
    constructor
    · refine max_le (by positivity) ((le_div_iff₀ ht).mpr ?_)
      linarith only [hf.1]
    · apply (div_le_iff₀ ht).mpr
      linarith only [hf.2]

/-- The graph/free seam, in that order. -/
def leftCurve {D : Layer.Family} {err rare : ℝ} (g : D.Good err rare) {r n m : ℕ}
    (hn : n<r) (hm : m<D.p^2) : Prepared := by
  refine prepareExact hn hm (fun u ↦ D.raw (D.tag u)) (fun _ ↦ range (D.p^2))
    (fun u ↦ D.raw_lt _) (fun _ _ h ↦ mem_range.mp h) (1/D.p) (by positivity) ?_
  intro u v i; rw [highScore_free hm _ _ (D.raw_lt _) i, g.card_raw]
  have hp : 0 < (D.p:ℝ) := by have := D.hp; positivity
  field_simp

/-- The free/graph seam. -/
def rightCurve {D : Layer.Family} {err rare : ℝ} (g : D.Good err rare) {r n m : ℕ}
    (hn : n<r) (hm : m<D.p^2) : Prepared := by
  refine prepareExact hn hm (fun _ ↦ range (D.p^2)) (fun u ↦ D.raw (D.tag u))
    (fun _ _ h ↦ mem_range.mp h) (fun u ↦ D.raw_lt _) (1/D.p) (by positivity) ?_
  intro u v i; rw [highScore_symm,highScore_free hm _ _ (D.raw_lt _) i,g.card_raw]
  have hp : 0 < (D.p:ℝ) := by have := D.hp; positivity
  field_simp

/-- A pair of sites for which neither high operand has a restriction. -/
def allFree {s r n m : ℕ} (hn : n<r) (hm : m<s) : Prepared := by
  refine prepareExact hn hm (fun _ ↦ range s) (fun _ ↦ range s)
    (fun _ _ h ↦ mem_range.mp h) (fun _ _ h ↦ mem_range.mp h) (1/s) (by positivity) ?_
  intro u v i; rw [highScore_free hm _ _ (fun _ h ↦ mem_range.mp h),card_range]
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
  field_simp

/-- An unused tag site: the high digit has radix `1` and contributes no restriction. -/
def blank {r n : ℕ} (hn : n<r) := allFree hn (show 0<1 by decide)

/-- A certificate for an arbitrary field-layer slot, controlled by the two bits giving
whether the slot is interior to each operand's middle window. -/
def layer {D : Layer.Family} {err rare : ℝ} (g : D.Good err rare)
    (useA useB : Bool) {r n m : ℕ} (hn : n<r) (hm : m<D.p^2) : Prepared :=
  match useA, useB with
  | true, true => common g hn hm
  | true, false => leftCurve g hn hm
  | false, true => rightCurve g hn hm
  | false, false => allFree hn hm

/-- Local natural-number mask, as a function of the low tag digit. -/
def layerMask (D : Layer.Family) (on : Bool) (u : ℕ) : Finset ℕ :=
  if on then D.raw (D.tag u) else range (D.p^2)

lemma layerMask_lt (D : Layer.Family) (on : Bool) (u a : ℕ) (ha : a∈layerMask D on u) :
    a<D.p^2 := by cases on <;> simp [layerMask] at ha <;> first | exact ha | exact D.raw_lt _ _ ha

/-- Concrete paired cell, independent of `Good` witnesses and errors. -/
def layerCell (D : Layer.Family) (useA useB : Bool) {r n m : ℕ} (hn : n<r) (hm : m<D.p^2) : Cell :=
  tagCell hn hm (layerMask D useA) (layerMask D useB) (layerMask_lt D useA) (layerMask_lt D useB)

/-- Same simplification invariants for concrete data on unused tag digits. -/
def blankCell {r n : ℕ} (hn : n<r) : Cell :=
  tagCell hn (show 0<1 by decide) (fun _ ↦ range 1) (fun _ ↦ range 1)
    (fun _ _ h ↦ mem_range.mp h) (fun _ _ h ↦ mem_range.mp h)

@[simp] lemma layer_d {D : Layer.Family} {err rare : ℝ} (g : D.Good err rare)
    (a b : Bool) {r n m : ℕ} (hn : n<r) (hm : m<D.p^2) :
    (layer g a b hn hm).d = layerCell D a b hn hm := by cases a <;> cases b <;> rfl

@[simp] lemma blank_d {r n : ℕ} (hn : n<r) : (blank hn).d = blankCell hn := rfl

/-- The sparse scale contributed by a field when the operand is restricted there. -/
def mass (D : Layer.Family) (active : Bool) : ℕ := if active then D.p else 1

@[simp] lemma layer_norm {D : Layer.Family} {err rare : ℝ} (g : D.Good err rare)
    (a b : Bool) {r n m : ℕ} (hn : n<r) (hm : m<D.p^2) :
    (layer g a b hn hm).norm = ((mass D a:ℝ)*(mass D b:ℝ))/(r*D.p^2:ℝ) := by
  have hp : 0 < (D.p:ℝ) := by have := D.hp; positivity
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  cases a <;> cases b <;> simp [layer,allFree,common,leftCurve,rightCurve,prepare,prepareExact,mass] <;> field_simp

@[simp] lemma blank_norm {r n : ℕ} (hn : n<r) : (blank hn).norm = 1/r := by
  simp [blank,allFree,prepareExact]

/-- Total (i.e. summed over both possible outgoing low carries) one-slot error. -/
def defect (D : Layer.Family) (err : ℝ) (a b : Bool) (r : ℕ) : ℝ :=
  if a && b then err + 32*(D.t:ℝ)/r else 0

/-- A linearized envelope on both sides of a prepared cell's multiplicative estimates. -/
structure Certified (v : Prepared) (δ : ℝ) : Prop where
  nonneg : 0≤δ
  lower : 1-δ≤v.model.lo
  upper : v.model.hi≤1+δ

theorem certified_layer {D : Layer.Family} {err rare : ℝ} (g : D.Good err rare)
    (a b : Bool) {r n m : ℕ} (hn : n<r) (hm : m<D.p^2) :
    Certified (layer g a b hn hm) (defect D err a b r) := by
  cases a <;> cases b
  any_goals exact ⟨le_refl _, by norm_num [layer,allFree,common,leftCurve,rightCurve,prepareExact,defect,Comparison.lo],
                              by norm_num [layer,allFree,common,leftCurve,rightCurve,prepareExact,defect,Comparison.hi]⟩
  have he := error_nonneg g
  simp only [layer,defect,Bool.true_and,↓reduceIte]
  refine ⟨by positivity, ?_, ?_⟩
  · change 1-(err+32*(D.t:ℝ)/r) ≤ max 0 ((max 0 (1-err)) - 2 * (2 * (D.t:ℝ) * 8 / r))
    apply le_trans _ (le_max_right ..)
    rw [show 1-(err+32*(D.t:ℝ)/r) = (1-err)-2*(2*(D.t:ℝ)*8/r) by ring]
    exact sub_le_sub_right (le_max_right ..) _
  · change 1+err + 2 * (2*(D.t:ℝ)*8/r) ≤ 1+(err+32*(D.t:ℝ)/r)
    ring_nf; rfl

theorem certified_blank {r n : ℕ} (hn : n<r) : Certified (blank hn) 0 := by
  constructor <;> norm_num [blank,allFree,prepareExact,Comparison.lo,Comparison.hi]


private lemma list_numeric {α : Type*} (I : List α) (V : α→Prepared) (δ : α→ℝ)
    (h : ∀j∈I, Certified (V j) (δ j)) :
    (1-(I.map δ).sum) ≤ (I.map (fun j ↦ (V j).model.lo)).prod ∧
    (I.map (fun j ↦ (V j).model.hi)).prod ≤ Real.exp (I.map δ).sum := by
  induction I with
  | nil => simp
  | cons j L ih =>
    have hj := h j (List.mem_cons_self ..)
    have hL i (hi : i∈L) := h i (List.mem_cons_of_mem _ hi)
    obtain ⟨hl,hu⟩ := ih hL
    have hs : 0 ≤ (L.map δ).sum := List.sum_nonneg (by
      intro x hx; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx; exact (hL i hi).nonneg)
    have hpp : 0 ≤ (L.map (fun j ↦ (V j).model.lo)).prod := List.prod_nonneg (by simp [Comparison.lo])
    have hp : 0≤(V j).model.lo := le_max_left ..
    have hq : 0≤(V j).model.hi := add_nonneg (V j).model.hb (mul_nonneg (by norm_num) (V j).model.herr)
    simp only [List.map_cons,List.sum_cons,List.prod_cons]
    constructor
    · by_cases hδ : 1≤δ j
      · exact (by linarith : 1-(δ j+(L.map δ).sum) ≤ 0).trans (mul_nonneg hp hpp)
      · calc
          _ ≤ (1-δ j)*(1-(L.map δ).sum) := by nlinarith only [mul_nonneg hj.nonneg hs]
          _ ≤ (1-δ j)*(L.map (fun j ↦ (V j).model.lo)).prod := mul_le_mul_of_nonneg_left hl (by linarith)
          _ ≤ _ := mul_le_mul_of_nonneg_right hj.lower hpp
    · rw [Real.exp_add]
      calc
        _ ≤ (V j).model.hi * Real.exp (L.map δ).sum := mul_le_mul_of_nonneg_left hu hq
        _ ≤ _ := mul_le_mul_of_nonneg_right (hj.upper.trans (by simpa [add_comm] using Real.add_one_le_exp (δ j))) (Real.exp_pos _).le

/-- Exponential upper and additive lower envelopes in terms of the sum of slot errors.
In particular `blank` and all seams contribute literally zero to the exponent. -/
theorem period_envelope {α : Type*} (I : List α) (V : α→Prepared) (δ : α→ℝ)
    (h : ∀j∈I, Certified (V j) (δ j)) :
    (1-(I.map δ).sum) ≤ (I.map (fun j ↦ (V j).norm)).prod * Cell.circle (I.map (fun j ↦ (V j).d)) ∧
    (I.map (fun j ↦ (V j).norm)).prod * Cell.circle (I.map (fun j ↦ (V j).d)) ≤ Real.exp (I.map δ).sum := by
  have hbox := bounds (I.map V)
  simp only [List.map_map,Function.comp_def] at hbox
  obtain ⟨hl,hu⟩ := list_numeric I V δ h
  exact ⟨hl.trans hbox.1,hbox.2.trans hu⟩

/-- Absolute relative error of the full cyclic count is at most twice the total slot defect,
provided that total is at most one. -/
theorem period_error {α : Type*} (I : List α) (V : α→Prepared) (δ : α→ℝ)
    (h : ∀j∈I, Certified (V j) (δ j)) (hs : (I.map δ).sum ≤ 1) :
    |(I.map (fun j ↦ (V j).norm)).prod * Cell.circle (I.map (fun j ↦ (V j).d)) - 1| ≤
      2*(I.map δ).sum := by
  obtain ⟨hl,hu⟩ := period_envelope I V δ h
  have hS : 0 ≤ (I.map δ).sum := List.sum_nonneg (by
    intro z hz; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz; exact (h j hj).nonneg)
  have he := Real.abs_exp_sub_one_le (show |(I.map δ).sum| ≤ 1 by simpa [abs_of_nonneg hS] using hs)
  rw [abs_of_nonneg hS] at he
  rw [abs_le] at he ⊢
  constructor <;> linarith

end Prepared

end
end Erdos66.SyncedCarry
