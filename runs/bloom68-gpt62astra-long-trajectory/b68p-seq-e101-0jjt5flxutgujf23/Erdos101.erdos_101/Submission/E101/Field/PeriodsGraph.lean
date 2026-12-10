import Submission.E101.Field.PeriodsUnits
import Submission.E101.Field.GaugeCode
import Submission.E101.Process.WireShift
import Submission.E101.Process.ValidClosed
import Submission.E101.Stationary.KeepBasic

/-! # Named true fourfolds and the Borel comparison graph

`drawingEdges D` uses exactly the comparisons of `D.CycleOn`. The code
version uses ambient flag *indices* for a fixed Borel domain, but edges
only touch the first representatives of actual parent wire names. In
particular the first representative need not belong to a retained row.
-/
namespace E101.Periods
open Gauge Critical Process MeasureTheory Stationary
noncomputable section
variable {W S : Type*}

def rowEdges (L : S → Fin 4 → W) : Edges W := fun i j k => ∃ p a b d,
  a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ L p a = i ∧ L p b = j ∧ L p d = k

theorem rowEdges_symm (L : S → Fin 4 → W) : SymmetricEdges (rowEdges L) := by
  rintro i j k ⟨p,a,b,d,hab,had,hbd,ei,ej,ek⟩; exact ⟨p,b,a,d,hab.symm,hbd,had,ej,ei,ek⟩

theorem rowEdges_regular {L : S → Fin 4 → W} {v : W → ℝ} (h : ∀ p, Function.Injective (v ∘ L p)) :
    RegularEdges (rowEdges L) v := by
  rintro i j k ⟨p,a,b,d,_,had,hbd,rfl,rfl,rfl⟩
  exact div_ne_zero (sub_ne_zero.mpr ((h p).ne had)) (sub_ne_zero.mpr ((h p).ne hbd))

abbrev drawingEdges (D : Drawing W S) := rowEdges fun p => D.wire p

theorem closedIn_iff (D : Drawing W S) : ClosedIn k₀ (drawingEdges D) D.v ↔
    ∀ {n} (c : ComparisonCycle W n), D.CycleOn c → IsAlgebraic ℚ (c.period D.v) :=
  ⟨fun h _ c H => mem_k₀.mp (h c H), fun h _ c H => mem_k₀.mpr (h c H)⟩

namespace CodeGraph

local instance : BorelSpace Code := by
  let : BorelSpace (Cell → Tile) := inferInstance
  exact Prod.borelSpace

abbrev Base := Code × Keep.Bits
abbrev Site (z : Base) := {p : Cell // z.1.live p = true ∧ z.2 p = true}
abbrev label (x : Code) (p : Cell) (a : Role) : Flag := repOf x (p,a)

def edges (z : Base) := rowEdges fun p : Site z => label z.1 p.val

def reroot (g : Cell) (z : Base) : Base := (Code.shift g z.1, Keep.shift g z.2)
abbrev ref (z : Base) := root flagRank.toEmbedding (edges z)
abbrev u (z : Base) := unit flagRank.toEmbedding (edges z) z.1.vel
abbrev kept (z : Base) : Set (CodeLab.Live z.1) := {p | z.2 p.val = true}

theorem edges_iff (z : Base) (i j k : Flag) : edges z i j k ↔ ∃ p : Cell,
    z.1.live p = true ∧ z.2 p = true ∧ ∃ a b d : Role, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
    label z.1 p a = i ∧ label z.1 p b = j ∧ label z.1 p d = k := by
  constructor
  · rintro ⟨p,h⟩; exact ⟨p.val,p.property.1,p.property.2,h⟩
  · rintro ⟨p,hp,hb,h⟩; exact ⟨⟨p,hp,hb⟩,h⟩

theorem measurable_edge (i j k : Flag) : Measurable fun z => edges z i j k := by
  simp_rw [edges_iff]; refine .exists fun p => ?_
  have hb : Measurable fun z : Base => z.2 p := (measurable_pi_apply p).comp measurable_snd
  refine (((Code.continuous_live p).measurable.comp measurable_fst).eq_const true).and
    ((hb.eq_const true).and (.exists fun a => .exists fun b => .exists fun d => ?_))
  exact measurable_const.and (measurable_const.and (measurable_const.and (
    (((measurable_repOf (p,a)).comp measurable_fst).eq_const i).and (
    (((measurable_repOf (p,b)).comp measurable_fst).eq_const j).and (((measurable_repOf (p,d)).comp measurable_fst).eq_const k)))))

theorem measurable_ref (i : Flag) : Measurable fun z => ref z i := measurable_root measurable_edge ..
theorem measurable_u (i : Flag) : Measurable fun z => u z i :=
  measurable_unit measurable_edge _ (fun a => (Code.continuous_vel a).measurable.comp measurable_fst) i

/-- A Borel reading at a *role*, including the base-dependent name lookup. -/
theorem measurable_at_label {α : Type*} [MeasurableSpace α] (f : Base → Flag → α)
    (hf : ∀ i, Measurable fun z => f z i) (p : Cell) (a : Role) : Measurable fun z => f z (label z.1 p a) :=
  (measurable_from_prod_countable_left (f := fun t : Base × Flag => f t.1 t.2) hf).comp
    (measurable_id.prodMk ((measurable_repOf (p,a)).comp measurable_fst))

@[fun_prop] theorem measurable_reroot (g : Cell) : Measurable (reroot g) :=
  ((Code.continuous_shift g).measurable.comp measurable_fst).prodMk ((Keep.continuous_shift g).measurable.comp measurable_snd)

variable {z : Base} {gap : ℝ}

theorem names {x : Code} (V : Valid gap x) : NameLaw x := ⟨V.refl_iff,V.symm,@V.trans,@V.same_data⟩

theorem regular (V : Valid gap z.1) (hg : 0 < gap) : RegularEdges (edges z) z.1.vel := by
  apply rowEdges_regular; intro p a b he
  have e (c : Role) := (names V).same_data ((names V).same_repOf (i := (p.val,c)) p.property.1)
  exact V.role_of_vel_eq hg p.property.1 p.property.1 ((e a).2.2.1.trans (he.trans (e b).2.2.1.symm))

/-- Lift the actually visited indices of a critical cycle to parent names;
there are no conditions on unused indices (even on the empty code). -/
theorem closed_of_critical (V : Valid gap z.1) (hg : 0 < gap)
    (hc : ∀ {n} (c : ComparisonCycle (Rep z.1) n), ((CodeLab.drawing V hg).restrict (kept z)).CycleOn c →
      IsAlgebraic ℚ (c.period fun l => z.1.vel l)) : ClosedIn k₀ (edges z) z.1.vel := by
  intro n c H
  have rep (p : Site z) (a : Role) : isRep z.1 (label z.1 p a) := (names V).isRep_repOf p.property.1
  have hw (e) : isRep z.1 (c.wire e) := by obtain ⟨p,a,b,d,_,_,_,h,_,_⟩ := H e; exact h ▸ rep p a
  have ht (e) : isRep z.1 (c.third e) := by obtain ⟨p,a,b,d,_,_,_,_,_,h⟩ := H e; exact h ▸ rep p d
  let c' : ComparisonCycle (Rep z.1) n := ⟨fun e => ⟨_,hw e⟩, fun e => ⟨_,ht e⟩⟩
  apply mem_k₀.mpr (hc c' _); intro e
  obtain ⟨p,a,b,d,hab,had,hbd,hi,hj,hk⟩ := H e
  exact ⟨⟨⟨p.val,p.property.1⟩,p.property.2⟩,a,b,d,hab,had,hbd,Subtype.ext hi,Subtype.ext hj,Subtype.ext hk⟩

/-- New-lab name to old-lab name. The fallback on padded non-names is used
only for total readings; it imposes no equality on two unused components. -/
def old (g : Cell) (x : Code) (i : Flag) : Flag :=
  if isRep (Code.shift g x) i then repOf x (Code.moveFlag g i) else Code.moveFlag g i

theorem measurable_old (g : Cell) (i : Flag) : Measurable (fun x => old g x i) :=
  .ite ((measurableSet_isRep i).preimage (Code.continuous_shift g).measurable) (measurable_repOf _) measurable_const

theorem old_label {x : Code} (V : NameLaw x) (g : Cell) (p : Cell) (a : Role) (hp : x.live (g+p) = true) :
    old g x (label (Code.shift g x) p a) = label x (g+p) a := by
  rw [old,if_pos ((V.shift g).isRep_repOf (i := (p,a)) hp)]; exact V.repOf_moveFlag_repOf g hp

theorem old_vel {x : Code} (V : NameLaw x) (g : Cell) (i : Flag) : x.vel (old g x i) = (Code.shift g x).vel i := by
  unfold old; split
  next h => exact (V.shiftRepEquiv_vel g ⟨i,h⟩).symm
  next => rfl

theorem old_off {x : Code} (V : NameLaw x) (g : Cell) (i : Flag) : (Code.shift g x).off i =
    x.off (old g x i) + x.vel (old g x i) * (g.1 : ℝ) - (g.2 : ℝ) := by
  unfold old; split
  next h => exact V.shiftRepEquiv_off g ⟨i,h⟩
  next => exact Code.shift_off ..

theorem old_edge (V : NameLaw z.1) (g : Cell) : ∀ ⦃i j k⦄, edges (reroot g z) i j k →
    edges z (old g z.1 i) (old g z.1 j) (old g z.1 k) := by
  rintro i j k ⟨p,a,b,d,hab,had,hbd,rfl,rfl,rfl⟩
  exact ⟨⟨g+p.val,p.property⟩,a,b,d,hab,had,hbd,(old_label V g _ a p.property.1).symm,
    (old_label V g _ b p.property.1).symm,(old_label V g _ d p.property.1).symm⟩

theorem old_connected (V : NameLaw z.1) (g : Cell) {i j : Flag} (h : Connected (edges (reroot g z)) i j) :
    Connected (edges z) (old g z.1 i) (old g z.1 j) :=
  h.elim fun _ hp => ⟨_,hp.relabel _ (old_edge V g)⟩

theorem reroot_add (g h : Cell) (z : Base) : reroot g (reroot h z) = reroot (g+h) z :=
  Prod.ext (Code.shift_add ..).symm (add_vadd g h z.2).symm

/-- Equivalence of the components on genuine representatives, not equality
of the two labs' least indices. -/
theorem old_connected_iff (V : NameLaw z.1) (g : Cell) (i j : Rep (Code.shift g z.1)) :
    Connected (edges z) (old g z.1 i) (old g z.1 j) ↔ Connected (edges (reroot g z)) i.val j.val := by
  refine ⟨fun h => ?_,old_connected V g⟩
  have back (l : Rep (Code.shift g z.1)) : old (-g) (Code.shift g z.1) (old g z.1 l) = l := by
    have he : old g z.1 l = (V.shiftRepEquiv g l : Flag) := if_pos l.property
    rw [he]
    have hr := (V.shiftRepEquiv g l).property
    rw [old,if_pos (by simpa only [← Code.shift_add,neg_add_cancel,Code.shift_zero] using hr)]
    exact congrArg Subtype.val ((V.shiftRepEquiv g).symm_apply_apply l)
  have e : reroot (-g) (reroot g z) = z := by rw [reroot_add,neg_add_cancel]; exact Prod.ext (Code.shift_zero _) (zero_vadd Cell _)
  have hh := old_connected (z := reroot g z) (V.shift g) (-g) (i := old g z.1 i) (j := old g z.1 j) (e.symm ▸ h)
  change Connected _ (old (-g) (Code.shift g z.1) (old g z.1 i)) (old (-g) (Code.shift g z.1) (old g z.1 j)) at hh
  rwa [back,back] at hh

variable {K : Subfield ℝ}

theorem closed_reroot (V : NameLaw z.1) (g : Cell) (hc : ClosedIn K (edges z) z.1.vel) :
    ClosedIn K (edges (reroot g z)) (Code.shift g z.1).vel := by
  intro n c h
  let c' : ComparisonCycle Flag n := ⟨old g z.1 ∘ c.wire, old g z.1 ∘ c.third⟩
  simpa only [ComparisonCycle.period,ComparisonCycle.gain,ComparisonCycle.target,c',Function.comp_apply,old_vel V] using
    hc c' (fun e => old_edge V g (h e))

/-- Use `a` as reference for comparing the two normalizations. The same
positive real factor works for **every** wire in its (new-lab) component.
The remaining ratios are individual nonzero elements of the public field. -/
def factor (g : Cell) (z : Base) (a : Flag) : ℝ := u (reroot g z) a / u z (old g z.1 a)

theorem measurable_factor (g : Cell) (a : Flag) : Measurable fun z => factor g z a := by
  have num : Measurable (fun z : Base => u (reroot g z) a) := (measurable_u a).comp (measurable_reroot g)
  have m := measurable_from_prod_countable_left (f := fun t : Base × Flag => u t.1 t.2) measurable_u
  have idx : Measurable fun z : Base => old g z.1 a := (measurable_old g a).comp measurable_fst
  unfold factor; apply num.div
  change Measurable ((fun t : Base × Flag => u t.1 t.2) ∘ (fun z => (z,old g z.1 a)))
  exact m.comp (measurable_id.prodMk idx)

theorem factor_pos (V : Valid gap z.1) (hg : 0 < gap) (g : Cell) (a : Flag) : 0 < factor g z a :=
  div_pos (unit_pos _ (regular (z := reroot g z) (V.shift g) hg) _) (unit_pos _ (regular V hg) _)

theorem factor_ratio (V : Valid gap z.1) (hg : 0 < gap) (hc : ClosedIn K (edges z) z.1.vel)
    (g : Cell) {a i : Flag} (h : Connected (edges (reroot g z)) a i) : factor g z i / factor g z a ∈ K := by
  have A : Normalized K (edges z) z.1.vel (u z) := normalized_unit _ (rowEdges_symm _) hc
  have B := normalized_unit flagRank.toEmbedding (rowEdges_symm _) (closed_reroot (names V) g hc)
  apply ratio_mem (u := u z ∘ old g z.1) (u' := u (reroot g z)) h (regular (z := reroot g z) (V.shift g) hg)
    (fun i => (unit_pos _ (regular V hg) _).ne') (fun i => (unit_pos _ (regular (z := reroot g z) (V.shift g) hg) i).ne') _ B
  intro i j k he
  simpa only [coeff,gain,old_vel (names V),Function.comp_apply,reroot] using A (old_edge (names V) g he)

end CodeGraph
end
end E101.Periods
