import Submission.E66MacroMean
import Submission.E66NativePieces

/-! The f90 joint slope cells of the original physical frame. Doubly constrained
links use the immutable kernel and the same sign tape. The other three modes
have relative factor exactly one. -/
set_option autoImplicit false
set_option maxRecDepth 2048
noncomputable section
namespace E66NativeMean
open E66Layout E66Cohort E66DynamicSigns E66MacroMean E66MacroMean.Sites Finset
open scoped Classical
variable {q : Requests} {F : Factory q} {z : Policy} {l r : ℕ}
local notation "P" => F.physical z
local notation "C" => grid P l r
variable (G : Sites.Alignment (F.physical z) l r)

/-- The field totals after the native pad borrow; subtraction is in the actual
width field, not saturated subtraction of natural digits. -/
def target (T : Frame.S C → ℕ) (b : Frame.Bits C) (e : Frame.E C) (y : Bool) : ZMod (F.prime e.val.bits) :=
  let s := if y then Frame.ys e else Frame.xs e
  ((T s / (frame G).h s : ℕ) : ZMod (F.prime e.val.bits)) - (b s).toNat

theorem fiber_card (T : Frame.S C → ℕ) (b : Frame.Bits C) (k : Fin (frame G).M) (e : Frame.E C) :
    ((frame G).fiber T b k e).card = if e.val ∈ (frame G).left ∧ e.val ∈ (frame G).right then
      (E66Parabola.fiber (F.den e.val.bits (row e.val) ((frame G).tagL T k) : ZMod (F.prime e.val.bits)) (F.den e.val.bits (row e.val) ((frame G).tagR T k))
        (target G T b e false) (target G T b e true)).card else
      (if e.val ∈ (frame G).left then 1 else F.prime e.val.bits)*(if e.val ∈ (frame G).right then 1 else F.prime e.val.bits) := by
  refine Eq.trans ?_ (graph_card _ _ (target G T b e false) (target G T b e true)
    (F.den_ne e.val.bits (row e.val) ((frame G).tagL T k)) (F.den_ne e.val.bits (row e.val) ((frame G).tagR T k)) (e.val ∈ (frame G).left) (e.val ∈ (frame G).right))
  unfold Frame.fiber
  congr 1; apply filter_congr; intro v _
  have hx : ((frame G).other T b (Frame.xs e) v.1 : ZMod (F.prime e.val.bits)) = target G T b e false - v.1.val :=
    cast_target (p:=F.prime e.val.bits) (F.primeFact _).out.pos _ _ _ _
  have hy : ((frame G).other T b (Frame.ys e) v.2 : ZMod (F.prime e.val.bits)) = target G T b e true - v.2.val :=
    cast_target (p:=F.prime e.val.bits) (F.primeFact _).out.pos _ _ _ _
  change ((e.val ∈ (frame G).left → F.denom e.val ((frame G).tagL T k)*v.2.val ≡ v.1.val^2 [MOD F.prime e.val.bits]) ∧
    (e.val ∈ (frame G).right → F.denom e.val ((frame G).tagR T k)*(frame G).other T b (Frame.ys e) v.2 ≡
      ((frame G).other T b (Frame.xs e) v.1)^2 [MOD F.prime e.val.bits])) ↔ _
  simp only [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_mul,hx,hy]; rfl

private def code {m : ℕ} (T : Frame.S C → ℕ) (v : Pose) (e : Frame.E C) : ℕ :=
  if e.val ∈ (frame G).left ∧ e.val ∈ (frame G).right then
    F.sumSlope (Pose.cell (T (frame G).low : ZMod m) v) e.val.bits (row e.val) (row e.val) else 0

private def coeff {m : ℕ} (T : Frame.S C → ℕ) (b : Frame.Bits C) (v : Pose) (e : Frame.E C) : ℝ :=
  if e.val ∈ (frame G).left ∧ e.val ∈ (frame G).right then
    (quadraticChar (ZMod (F.prime e.val.bits)) (E66Parabola.discr (code G (m:=m) T v e)
      (target G T b e false) (target G T b e true)) : ℤ) else 0

private theorem coeff_abs {m : ℕ} (T : Frame.S C → ℕ) (b : Frame.Bits C) (v : Pose) (e : Frame.E C) :
    |coeff G (m:=m) T b v e| ≤ 1 := by
  unfold coeff; split_ifs
  · have aux (d : ZMod (F.prime e.val.bits)) : |((quadraticChar _ d : ℤ) : ℝ)| ≤ 1 := by
      by_cases hd : d = 0
      · simp [hd]
      · rcases quadraticChar_dichotomy hd with h|h <;> simp [h]
    exact aux _
  · norm_num

/-- One calculation supplies both f90's actual *ordinary* slope vector and
its relative fiber on the finer wide-half/borrow class. -/
private theorem piece_factor {m : ℕ} [NeZero m] (hm : (frame G).m = m) (hM : (frame G).M ≤ 2*m)
    (T : Frame.S C → ℕ) (b : Frame.Bits C) (k : Fin (frame G).M) (v : Pose)
    (hv : Pose.ofVal (T (frame G).low : ZMod m) k.val = v) (e : Frame.E C)
    (hrow : row e.val < (F.spec e.val.bits).R) (hp : 2*m ≤ (F.spec e.val.bits).Q) :
    (frame G).slopeSums T k e = code G (m:=m) T v e ∧
    ((frame G).fiber T b k e).card / (frame G).free e = 1 + coeff G (m:=m) T b v e *
      ((sign (F.tape (row e.val,tagArg true (k.val : ZMod (2*m)))) *
        sign (F.tape (row e.val,tagArg false (liftTag false (T (frame G).low : ZMod m) - (k.val : ZMod (2*m)))))) : ℤ) := by
  classical
  let j := (T (frame G).low : ZMod m); let c := Pose.cell j v
  obtain ⟨t,ht,hlift,ht₁,ht₂⟩ := Pose.read (K:=T (frame G).low) k hM hv
  change t ∈ c.clip univ at ht
  have hsmall : (frame G).small T k = c.right t := by rw [Frame.small,hm,ht₂]
  have hwide : k.val = c.left t := ht₁.symm
  have sig₁ : tagArg true (k.val : ZMod (2*m)) = c.left t := by rw [← hlift]; rfl
  have sig₂ : tagArg false (liftTag false j - (k.val : ZMod (2*m))) = c.right t := by rw [← hlift]; rfl
  rw [sig₁,sig₂]
  rw [fiber_card]
  have hne : ((frame G).pe e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (F.primeFact e.val.bits).out.ne_zero
  by_cases h : e.val ∈ (frame G).left ∧ e.val ∈ (frame G).right
  · have hs := F.sum_on_cell c hp hrow hrow ht
    have hk := F.kernel_cell c hp hrow hrow ht (target G T b e false) (target G T b e true)
    have card := congrArg (fun i : ℤ => (i : ℝ)) hk
    simp only [Int.cast_natCast,Int.cast_add,Int.cast_one,Int.cast_mul] at card
    simp only [Frame.slopeSums,code,coeff,Frame.free,h.1,h.2,true_and,if_true,one_mul,div_one,Int.cast_mul]
    change (F.den _ _ ((frame G).tagL T k) + F.den _ _ ((frame G).tagR T k) = _) ∧ _
    cases hh : (frame G).flip <;> simp only [Frame.tagL,Frame.tagR,hh,Bool.false_eq_true,↓reduceIte,hsmall,hwide]
    · refine ⟨(Nat.add_comm ..).trans hs,?_⟩
      rw [graph_swap (p:=F.prime e.val.bits)]; simpa only [mul_assoc] using card
    · refine ⟨hs,?_⟩; simpa only [mul_assoc] using card
  · simp only [Frame.slopeSums,code,coeff,h,if_false,zero_mul,add_zero,true_and,Frame.free]
    by_cases hl : e.val ∈ (frame G).left <;> by_cases hr : e.val ∈ (frame G).right <;> simp [hl,hr,show F.prime e.val.bits = (frame G).pe e from rfl,hne]

/-- The grid is one of the two original snapshots, including in a period tie. -/
theorem grid_cases (P₀ : SitePlan) (l r : ℕ) : grid P₀ l r = P₀.layout l ∨ grid P₀ l r = P₀.layout r := by
  unfold grid coarse; split_ifs <;> simp

/-- Exact finite tape charge before division by the physical wide tag count. -/
def pieceCharge (d n : ℕ) : ℝ := (2:ℝ)^d * (4*((2:ℝ)^(32+n)/2^(n/32))+4)

/-- Sorted-cell discrepancy in the original f90 frame, for *all* totals and
borrow branches. The displayed numeric inequalities are discharged on physical
near dyads in `E66NativeMean`; no hypothesis is a character estimate. -/
theorem aligned_cells (n : ℕ) (hm : (frame G).m = 2^(32+n)) (hM : (frame G).M ≤ 2*2^(32+n))
    (rows : ∀ e : Frame.E C, row e.val < n/32) (pitch : ∀ e : Frame.E C, 2*2^(32+n) ≤ (F.spec e.val.bits).Q)
    {δ : ℝ} (hδ : 4*pieceCharge (grid P l r).links.card n ≤ δ*(frame G).M)
    (T : Frame.S C → ℕ) (b : Frame.Bits C) : (frame G).CellBound T b δ := by
  classical
  let m := 2^(32+n); let d := (grid P l r).links.card
  let j := (T (frame G).low : ZMod m)
  let J := liftTag false j
  let pose (k : Fin (frame G).M) := Pose.ofVal j k.val
  let part (v : Pose) := univ.filter fun k => pose k = v
  let uval := code G (m:=m) T
  let dif (k : Fin (frame G).M) := (frame G).relative T b k-1
  let E := pieceCharge d n
  have hE : 0 ≤ E := by dsimp [E,pieceCharge]; positivity
  obtain ⟨w,hw⟩ : ∃ w, grid P l r = F.schedule.layout w := by
    rcases grid_cases P l r with h|h; exact ⟨l,h⟩; exact ⟨r,h⟩
  have hinj : Set.InjOn row (grid P l r).links := by rw [hw]; exact F.row_injective _
  let num : Frame.E C ≃ Fin d := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let em : Fin d ↪ Fin (n/32) := ⟨fun i => ⟨row (num.symm i).val,rows _⟩,fun i j h => num.symm.injective
    (Subtype.ext (hinj (num.symm i).property (num.symm j).property (congrArg Fin.val h)))⟩
  have hem (e : Frame.E C) : (em (num e)).val = row e.val := by
    change row (num.symm (num e)).val = _; rw [num.symm_apply_apply]
  have hf (k : Fin (frame G).M) (v : Pose) (h : pose k = v) (e : Frame.E C) :=
    piece_factor G hm hM T b k v h e (F.row_link (t:=w) (hw ▸ e.property)) (pitch e)
  have hs (k : Fin (frame G).M) : (frame G).slopeSums T k = uval (pose k) := funext fun e => (hf k _ rfl e).1
  have bound (v : Pose) : |∑ k ∈ part v, dif k| ≤ E := by
    let cf (i : Fin d) := coeff G (m:=m) T b v (num.symm i)
    let weight (t : ZMod (2*m)) := ∏ i, (1 + cf i * ((sign (F.tape ((em i).val,tagArg true t)) *
      sign (F.tape ((em i).val,tagArg false (J-t))) : ℤ) : ℝ))
    have hmix := mixed_weight_error F.tape em em (fun _ => true) (fun _ => false) cf (fun i => coeff_abs G ..)
      J (Pose.low j v) (Pose.high (frame G).M j v) (F.balanced n · J _ _)
    have eq := Pose.sum_eq j v hM dif (fun t => weight t-1) (by
      intro k hk; apply congrArg (·-1); unfold Frame.relative weight
      refine Fintype.prod_equiv num _ _ ?_; intro e
      simpa only [cf,hem,Equiv.symm_apply_apply,J,j] using (hf k v hk e).2)
    change |∑ k : Fin (frame G).M with pose k = v, dif k| ≤ E
    rw [eq,sum_sub_distrib]; simp only [sum_const,nsmul_eq_mul,mul_one]
    exact hmix.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (by norm_num)) (by positivity))
  let err (u : Frame.E C → ℕ) := ∑ v : Pose, if uval v = u then E else 0
  refine (frame G).cellBound_of_relative err ?_ ?_
  · intro u _
    have hex : ∑ k ∈ (frame G).cell T u, dif k = ∑ v : Pose, if uval v = u then ∑ k ∈ part v, dif k else 0 := by
      rw [Frame.cell,sum_filter,← sum_fiberwise univ pose (fun k => if (frame G).slopeSums T k = u then dif k else 0)]
      apply sum_congr rfl; intro v _; by_cases hv : uval v = u
      · rw [if_pos hv]; apply sum_congr rfl; intro k hk
        rw [hs,(mem_filter.mp hk).2,if_pos hv]
      · rw [if_neg hv]; apply sum_eq_zero; intro k hk
        rw [hs,(mem_filter.mp hk).2,if_neg hv]
    change |∑ k ∈ (frame G).cell T u, dif k| ≤ err u
    rw [hex]; apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro v _
    by_cases h : uval v = u <;> simp [h,bound]
  · calc
      _ = ∑ v : Pose, if uval v ∈ (frame G).cells T then E else 0 := by
        unfold err; rw [sum_comm]; simp
      _ ≤ ∑ _ : Pose, E := sum_le_sum fun v _ => by split_ifs <;> first | exact le_rfl | exact hE
      _ = 4*E := by simp [Pose]
      _ ≤ _ := hδ

end E66NativeMean
