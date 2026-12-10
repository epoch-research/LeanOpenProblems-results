import Submission.Stencil8
/-! Countable measurable selection and canonical path gauges for the actual
cyclic tagged-word field. No measurable basis or invariant representatives
are required: choices are Borel, and only their charts are equivariant. -/
namespace Erdos101.PrimaryType8.FieldFamily
open scoped Classical
noncomputable section
variable {Ω ι I : Type*} [MeasurableSpace Ω] (A : FieldFamily Ω ι)

/-- Countable measurable case split, without endowing the varying fields with
any ambient topology. -/
theorem branchTest [Countable I] {c : Ω → I} (hc : ∀ i, MeasurableSet {w | c w = i})
    (P : I → Ω → Prop) (hp : ∀ i, MeasurableSet {w | P i w}) : MeasurableSet {w | P (c w) w} := by
  have h : MeasurableSet (⋃ i, {w | c w = i} ∩ {w | P i w}) := .iUnion (fun i => (hc i).inter (hp i))
  apply h.congr; ext; simp

theorem branch [Countable I] {c : Ω → I} (hc : ∀ i, MeasurableSet {w | c w = i})
    {f : I → A.V} (hf : ∀ i, A.Section (f i)) : A.Section (fun w => f (c w) w) := by
  choose a ha ea using hf
  refine ⟨fun w => a (c w) w,?_, fun w => ea (c w) w⟩
  intro j; exact branchTest hc (fun i w => a i w = j) fun i => ha i j

theorem cond {B : Ω → Prop} (h : MeasurableSet {w | B w}) {u v : A.V} (hu : A.Section u) (hv : A.Section v) :
    A.Section (fun w => if B w then u w else v w) := by
  obtain ⟨a,ha,ea⟩ := hu; obtain ⟨b,hb,eb⟩ := hv
  refine ⟨fun w => if B w then a w else b w,?_, fun w => ?_⟩
  · intro j; apply ((h.inter (ha j)).union (h.compl.inter (hb j))).congr
    ext w; by_cases hw : B w <;> simp [hw]
  · by_cases hw : B w <;> simp only [hw,if_true,if_false]; exacts [ea w,eb w]

/-- A named section determined by an exhaustive countable family and a
measurable identification predicate is a genuine moving-field section. -/
theorem recover {f : ℕ → A.V} (hf : ∀ i, A.Section (f i)) {u : A.V}
    (exists' : ∀ w, ∃ i, f i w = u w) (h : ∀ i, MeasurableSet {w | f i w = u w}) : A.Section u := by
  let c (w : Ω) := Nat.find (exists' w)
  have hc : Measurable c := measurable_find exists' h
  have e : (fun w => f (c w) w) = u := funext fun w => Nat.find_spec (exists' w)
  rw [←e]; exact A.branch (fun i => measurableSet_eq_fun hc measurable_const) hf

end
end Erdos101.PrimaryType8.FieldFamily

namespace Erdos101.Stencil8
open PrimaryType8 MeasureTheory
open scoped Classical
noncomputable section
variable {Ω ι W Γ : Type*} [MeasurableSpace Ω]
namespace Patterns
variable {A : FieldFamily Ω ι} (P : Patterns A W Γ)

def total (j : W×Γ) (w : Ω) : (A.D w).CoordField := if P.valid j.1 j.2 w then P.gain j.1 j.2 w else 0

theorem total_section (j : W×Γ) : A.Section (P.total j) :=
  A.cond (P.mvalid j.1 j.2) (P.typed j.1 j.2) (by simpa only [map_zero] using A.qconst 0)

theorem total_field (w : Ω) : P.K w = IntermediateField.adjoin ℚ (Set.range fun j => P.total j w) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr; rintro _ ⟨k,z,hv,rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨(k,z),by simp [total,hv]⟩
  · apply IntermediateField.adjoin_le_iff.mpr; rintro _ ⟨⟨k,z⟩,rfl⟩
    by_cases hv : P.valid k z w
    · simp only [total,if_pos hv]; exact IntermediateField.subset_adjoin _ _ ⟨k,z,hv,rfl⟩
    · change P.total (k,z) w ∈ P.K w; rw [total,if_neg hv]; exact (P.K w).zero_mem

/-- Exhaustive Borel numbering of precisely the actual word field, NOT the ambient field. -/
theorem enumerate [Countable ι] [Countable W] [Countable Γ] :
    ∃ a : ℕ → A.V, (∀ i, A.Section (a i)) ∧ ∀ w, Set.range (fun i => a i w) = (P.K w : Set (A.D w).CoordField) := by
  obtain ⟨a,ha,h⟩ := A.enumerate_subfield P.total P.total_section
  refine ⟨fun i w => (a i w : (A.D w).CoordField), ha, ?_⟩
  intro w; rw [P.total_field]; ext y; constructor
  · rintro ⟨i,rfl⟩; exact (a i w).property
  · intro hy; obtain ⟨n,hn⟩ := h w ⟨y,hy⟩; exact ⟨n,congrArg Subtype.val hn⟩

end Patterns

abbrev Row (Γ : Type*) := Γ × Fin 4
namespace Arrow
def left (a : Arrow Γ) : Row Γ := (a.off,a.src)
def right (a : Arrow Γ) : Row Γ := (a.off,a.dst)
def witness (a : Arrow Γ) : Row Γ := (a.off,a.tag)
def back (a : Arrow Γ) : Arrow Γ := {a with src := a.dst, dst := a.src}
end Arrow
namespace Coordinates
variable {A : FieldFamily Ω ι} (C : Coordinates A Γ)

def point (u : Row Γ) (w : Ω) (c : Fin 2) : (A.D w).CoordField := (A.D w).x (C.name u.1 u.2 c)

theorem point_section (u : Row Γ) (c : Fin 2) : A.Section (fun w => C.point u w c) := by
  simpa only [MvPolynomial.aeval_X,point] using (show A.Section (fun w => MvPolynomial.aeval (A.D w).x (MvPolynomial.X (C.name u.1 u.2 c))) from A.eval_poly _)

def good (a : Arrow Γ) (w : Ω) := w ∈ C.marked a.off ∧ a.src ≠ a.dst ∧
  C.point a.left w 0 ≠ C.point a.witness w 0 ∧ C.point a.right w 0 ≠ C.point a.witness w 0

def weight (a : Arrow Γ) (w : Ω) := (C.point a.left w 0-C.point a.witness w 0)/(C.point a.right w 0-C.point a.witness w 0)

def trail (w : Ω) : Row Γ → List (Arrow Γ) → Row Γ → Prop
  | u, [], v => C.point u w = C.point v w
  | u, a::l, v => C.point u w = C.point a.left w ∧ C.good a w ∧ trail w a.right l v

def valPath (l : List (Arrow Γ)) (w : Ω) := (l.map (fun a => C.weight a w)).prod

private theorem diff_section (u v : Row Γ) : A.Section (fun w => C.point u w 0-C.point v w 0) := by
  let p : PrimaryType8.Poly ι := MvPolynomial.X (C.name u.1 u.2 0) - MvPolynomial.X (C.name v.1 v.2 0)
  simpa only [p,point,map_sub,MvPolynomial.aeval_X] using (show A.Section (fun w => MvPolynomial.aeval (A.D w).x p) from A.eval_poly _)

variable [Countable ι]
private theorem mpoint (u v : Row Γ) : MeasurableSet {w | C.point u w = C.point v w} := by
  simp_rw [funext_iff]; rw [Set.ofPred_forall]; exact .iInter fun _ => A.eq (C.point_section ..) (C.point_section ..)

private theorem mgood (a : Arrow Γ) : MeasurableSet {w | C.good a w} := (C.mm _).inter ((MeasurableSet.const _).inter (((A.eq (C.point_section ..) (C.point_section ..)).compl).inter (A.eq (C.point_section ..) (C.point_section ..)).compl))
private theorem mtrail (l : List (Arrow Γ)) (u v : Row Γ) : MeasurableSet {w | C.trail w u l v} := by
  induction l generalizing u with
  | nil => exact C.mpoint u v
  | cons a l ih => exact (C.mpoint u a.left).inter ((C.mgood a).inter (ih _))

theorem path_section (l : List (Arrow Γ)) : A.Section (C.valPath l) := by
  induction l with
  | nil => change A.Section (fun _ => 1); simpa only [map_one] using A.qconst 1
  | cons a _ ih => exact A.mul (A.div (C.diff_section ..) (C.diff_section ..)) ih

omit [Countable ι] in
private theorem path_ne {l : List (Arrow Γ)} {w : Ω} {u v : Row Γ} (h : C.trail w u l v) : C.valPath l w ≠ 0 := by
  induction l generalizing u with
  | nil => exact one_ne_zero
  | cons a l ih => exact mul_ne_zero (div_ne_zero (sub_ne_zero.mpr h.2.1.2.2.1) (sub_ne_zero.mpr h.2.1.2.2.2)) (ih h.2.2)

omit [Countable ι] in
private theorem start_eq {l : List (Arrow Γ)} {w : Ω} {u u' v : Row Γ} (hx : C.point u' w = C.point u w)
    (h : C.trail w u l v) : C.trail w u' l v := by
  cases l with
  | nil => exact hx.trans h
  | cons a l => exact ⟨hx.trans h.1,h.2⟩

omit [Countable ι] in
private theorem join {l l' : List (Arrow Γ)} {w : Ω} {u v y : Row Γ} (h : C.trail w u l v) (h' : C.trail w v l' y) :
    C.trail w u (l++l') y := by
  induction l generalizing u with
  | nil => exact C.start_eq h h'
  | cons a l ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

def rev (l : List (Arrow Γ)) := l.reverse.map Arrow.back
omit [Countable ι] in
private theorem reverse_trail {l : List (Arrow Γ)} {w : Ω} {u v : Row Γ} (h : C.trail w u l v) : C.trail w v (rev l) u := by
  induction l generalizing u with
  | nil => exact Eq.symm h
  | cons a l ih =>
    simp only [rev,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    apply C.join (ih h.2.2)
    exact ⟨rfl,⟨h.2.1.1,Ne.symm h.2.1.2.1, h.2.1.2.2.2,h.2.1.2.2.1⟩,h.1.symm⟩

omit [Countable ι] in
private theorem val_join (l l' : List (Arrow Γ)) (w : Ω) : C.valPath (l++l') w = C.valPath l w * C.valPath l' w := by
  simp only [valPath,List.map_append,List.prod_append]
omit [Countable ι] in
private theorem val_rev (l : List (Arrow Γ)) (w : Ω) : C.valPath (rev l) w = (C.valPath l w)⁻¹ := by
  induction l with
  | nil => exact inv_one.symm
  | cons a l ih =>
    rw [show rev (a::l) = rev l ++ [a.back] from by simp [rev],C.val_join,ih]
    change _ * ((_/_) * 1) = ((_ / _) * _)⁻¹
    rw [mul_one,mul_inv_rev,inv_div]; rfl

omit [Countable ι] in
private theorem at_good {l : List (Arrow Γ)} {w : Ω} {u v : Row Γ} (h : C.trail w u l v) (i : ℕ) (hi : i<l.length) : C.good l[i] w := by
  induction l generalizing u i with
  | nil => simp at hi
  | cons a l ih => cases i with
    | zero => exact h.2.1
    | succ j => exact ih h.2.2 j (by simpa using hi)

omit [Countable ι] in
private theorem adjacent {l : List (Arrow Γ)} {w : Ω} {u v : Row Γ} (h : C.trail w u l v) (i : ℕ) (hi : i+1<l.length) :
    C.point (l[i]'(by omega)).right w = C.point l[i+1].left w := by
  induction l generalizing u i with
  | nil => simp at hi
  | cons a l ih => cases i with
    | zero => cases l with
      | nil => simp at hi
      | cons b r => exact h.2.2.1
    | succ j => exact ih h.2.2 j (by simpa using hi)

omit [Countable ι] in
private theorem finish_at {l : List (Arrow Γ)} {w : Ω} {u v : Row Γ} (h : C.trail w u l v) (i : ℕ) (hi : i+1=l.length) :
    C.point (l[i]'(by omega)).right w = C.point v w := by
  induction l generalizing u i with
  | nil => simp at hi
  | cons a l ih => cases i with
    | zero => cases l with
      | nil => exact h.2.2
      | cons b r => simp at hi
    | succ j => exact ih h.2.2 j (by simpa using hi)

variable [Countable Γ] [AddCommGroup Γ]

/-- Every actual closed marked trail in occurrence coordinates supplies an
element of exactly the cyclic tagged-word field (empty trail gives 1). -/
theorem loop_in_field {l : List (Arrow Γ)} {w : Ω} {u : Row Γ} (h : C.trail w u l u) : C.valPath l w ∈ C.system.K w := by
  cases l with
  | nil => exact (C.system.K w).one_mem
  | cons a l =>
    let f : Fin (l.length+1) → Arrow Γ := (a::l).get
    let k : Word Γ := ⟨l.length,f⟩
    have hstep (i : Fin (l.length+1)) : C.good (f i) w := C.at_good h i.val i.isLt
    have hadj (i : Fin (l.length+1)) : C.point (f i).right w = C.point (f (i+1)).left w := by
      rcases lt_or_eq_of_le (Fin.le_last i) with hi|hi
      · have hn := Fin.val_add_one_of_lt hi
        change C.point (a::l)[i.val].right w = C.point (a::l)[(i+1).val].left w
        simp only [hn]; apply C.adjacent h
      · subst i; rw [Fin.last_add_one]; exact (C.finish_at h l.length rfl).trans h.1
    have hv : C.trueWord k 0 w := by
      intro i; simp only [zero_add]
      exact ⟨(hstep i).1,(hstep i).2.1,(hstep i).2.2.1,(hstep i).2.2.2, fun c => congrFun (hadj i) c⟩
    have he : C.holonomy k 0 w = C.valPath (a::l) w := by
      simp only [holonomy,zero_add]
      change (∏ i, C.weight (f i) w) = ((a::l).map (fun a => C.weight a w)).prod
      rw [←List.prod_ofFn]; congr 1
      exact (List.map_ofFn (f := f) (g := fun a => C.weight a w)).symm.trans (congrArg _ (List.ofFn_get (a::l)))
    exact IntermediateField.subset_adjoin _ _ ⟨k,0,hv,he⟩

/-- A path in the tagged-arc graph. Equality of raw occurrences means
coordinate equality, so no canonical enumeration of the varying quotient
vertex set is necessary. -/
def reached (w : Ω) (u v : Row Γ) : Prop := ∃ l, C.trail w u l v

omit [AddCommGroup Γ] in
private theorem mreached (u v : Row Γ) : MeasurableSet {w | C.reached w u v} := by
  change MeasurableSet {w | ∃ l, C.trail w u l v}; rw [Set.ofPred_exists]; exact .iUnion fun l => C.mtrail l u v

private def listR : ℕ → Row Γ := (exists_surjective_nat (Row Γ)).choose
private def listP : ℕ → List (Arrow Γ) := (exists_surjective_nat (List (Arrow Γ))).choose
omit [Countable ι] in
private theorem firstRoot (u : Row Γ) (w : Ω) : ∃ n, C.reached w (listR n) u := by
  obtain ⟨n,e⟩ := (exists_surjective_nat (Row Γ)).choose_spec u
  exact ⟨n,[],(show C.point (listR n) w = C.point u w from congrArg (fun r => C.point r w) e)⟩
private def rootID (u : Row Γ) (w : Ω) := Nat.find (C.firstRoot u w)
private theorem mroot (u : Row Γ) : Measurable (C.rootID u) := measurable_find (C.firstRoot u) fun _ => C.mreached ..
omit [Countable ι] in
private theorem root_same {u v : Row Γ} {w : Ω} (h : C.reached w u v) : C.rootID u w = C.rootID v w := by
  obtain ⟨l,hl⟩ := h
  have go {a b : Row Γ} {m : List (Arrow Γ)} (hh : C.trail w b m a) : C.rootID a w ≤ C.rootID b w := by
    apply Nat.find_min'
    obtain ⟨r,hr⟩ := Nat.find_spec (C.firstRoot b w)
    exact ⟨r++m,C.join hr hh⟩
  exact le_antisymm (go (C.reverse_trail hl)) (go hl)
omit [Countable ι] in
private theorem somePath (u : Row Γ) (w : Ω) : ∃ n, C.trail w (listR (C.rootID u w)) (listP n) u := by
  obtain ⟨l,hl⟩ := Nat.find_spec (C.firstRoot u w)
  obtain ⟨n,he⟩ := (exists_surjective_nat (List (Arrow Γ))).choose_spec l
  change listP n = l at he
  exact ⟨n, by rw [he]; exact hl⟩
private def pathID (u : Row Γ) (w : Ω) := Nat.find (C.somePath u w)
private theorem mpath (u : Row Γ) : Measurable (C.pathID u) := measurable_find (C.somePath u) fun n =>
  FieldFamily.branchTest (fun i => measurableSet_eq_fun (C.mroot u) (measurable_const (a := i)))
    (fun r w => C.trail w (listR r) (listP n) u) (fun _ => C.mtrail ..)
private def route (u : Row Γ) (w : Ω) : List (Arrow Γ) := listP (C.pathID u w)
omit [Countable ι] in
private theorem chosen (u : Row Γ) (w : Ω) : C.trail w (listR (C.rootID u w)) (C.route u w) u :=
  Nat.find_spec (C.somePath u w)

/-- Borel unary switch with the SAME value at all occurrences of a site.
Used before comparing gauges under rerooting; gauge IDs are not invariant. -/
def gauge (u : Row Γ) (w : Ω) := C.valPath (C.route u w) w

theorem gauge_section (u : Row Γ) : A.Section (C.gauge u) :=
  A.branch (fun i => measurableSet_eq_fun (C.mpath u) (measurable_const (a := i))) (f := fun n => C.valPath (listP n)) fun _ => C.path_section _

omit [Countable ι] in
theorem gauge_ne (u : Row Γ) (w : Ω) : C.gauge u w ≠ 0 := C.path_ne (C.chosen u w)

omit [Countable ι] in
theorem gauge_same {u v : Row Γ} {w : Ω} (h : C.point u w = C.point v w) : C.gauge u w = C.gauge v w := by
  have go {u v : Row Γ} (hx : C.point u w = C.point v w) : C.pathID v w ≤ C.pathID u w := by
    have e := C.root_same (show C.reached w u v from ⟨[],hx⟩)
    apply Nat.find_min'; rw [← e]
    have hd := C.join (C.chosen u w) (show C.trail w u [] v from hx)
    rw [List.append_nil] at hd; exact hd
  exact congrArg (fun n => C.valPath (listP n) w) (le_antisymm (go h.symm) (go h))

def switched (a : Arrow Γ) (w : Ω) := C.gauge a.left w * C.weight a w / C.gauge a.right w

theorem switched_section (a : Arrow Γ) : A.Section (C.switched a) :=
  A.div (A.mul (C.gauge_section _) (A.div (C.diff_section ..) (C.diff_section ..))) (C.gauge_section _)

theorem switched_ne {a : Arrow Γ} {w : Ω} (h : C.good a w) : C.switched a w ≠ 0 :=
  div_ne_zero (mul_ne_zero (C.gauge_ne _ _) (div_ne_zero (sub_ne_zero.mpr h.2.2.1) (sub_ne_zero.mpr h.2.2.2))) (C.gauge_ne _ _)

/-- Actual switched gains, not merely their types, belong to the intrinsic
holonomy field. Joining the two chosen paths and the marked arrow gives a
cyclic word of positive length, and `loop_in_field` computes its product. -/
theorem switched_mem {a : Arrow Γ} {w : Ω} (h : C.good a w) : C.switched a w ∈ C.system.K w := by
  let u := a.left; let v := a.right
  have edge : C.trail w u [a] v := ⟨rfl,h,rfl⟩
  have er := C.root_same (show C.reached w u v from ⟨[a],edge⟩)
  have hp := C.join (C.join (C.chosen u w) edge) (C.reverse_trail (C.chosen v w))
  rw [← er] at hp
  have hx := C.loop_in_field hp
  rw [C.val_join,C.val_join,C.val_rev] at hx
  simpa only [switched,gauge,u,v,div_eq_mul_inv,show C.valPath [a] w = C.weight a w by exact mul_one _] using hx

/-- Scaling at source and target does not change the product about ANY valid
cyclic word. This includes words whose matching endpoints have different
occurrence names but identical primary point coordinates. -/
theorem switched_holonomy (k : Word Γ) (z : Γ) (w : Ω) (hw : C.trueWord k z w) :
    (∏ i, C.switched {k.2 i with off := z+(k.2 i).off} w) = C.holonomy k z w := by
  let a (i : Fin (k.1+1)) : Arrow Γ := {k.2 i with off := z+(k.2 i).off}
  let g (i : Fin (k.1+1)) := C.gauge (a i).left w
  have hg (i : Fin (k.1+1)) : C.gauge (a i).right w = g (i+1) := C.gauge_same (funext (hw i).2.2.2.2)
  have hprod : (∏ i, g (i+1)) = ∏ i,g i := by simpa only [finRotate_apply] using Equiv.prod_comp (finRotate (k.1+1)) g
  change (∏ i, g i * C.weight (a i) w / C.gauge (a i).right w) = ∏ i, C.weight (a i) w
  simp only [hg,Finset.prod_div_distrib,Finset.prod_mul_distrib,hprod]
  exact mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.mpr (fun _ _ => C.gauge_ne _ _))

/-- Switched homogeneous primary lifts. -/
def ray (u : Row Γ) (w : Ω) : Fin 3 → (A.D w).CoordField :=
  C.gauge u w • ![C.point u w 0,C.point u w 1,1]

theorem ray_section (u : Row Γ) (c : Fin 3) : A.Section (fun w => C.ray u w c) := by
  fin_cases c
  · exact A.mul (C.gauge_section _) (C.point_section ..)
  · exact A.mul (C.gauge_section _) (C.point_section ..)
  · change A.Section (fun w => C.gauge u w * 1); simpa only [mul_one] using C.gauge_section u

/-- In chart coordinates, all finite linear relation tests have Borel truth
values. No choice of basis occurs in these tests. -/
theorem linear_tests {J : Type*} [Fintype J] (u : J → Row Γ) (s : J → A.V) (hs : ∀ j, A.Section (s j)) :
    MeasurableSet {w | (∑ j, s j w • C.ray (u j) w) = 0} := by
  simp_rw [funext_iff]; rw [Set.ofPred_forall]; apply MeasurableSet.iInter
  intro c; simp only [Finset.sum_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul]
  exact A.eq (A.sum Finset.univ (fun i _ => A.mul (hs i) (C.ray_section _ _))) (by simpa only [map_zero] using A.qconst 0)

/-- Sufficient API for a concrete ordered number-field identification φ (or
any other coefficient coding). It suffices that testing a Borel K-section
against a prescribed φ(q) is measurable in Ω. -/
theorem fixed_relations {κ J : Type*} [Fintype J] (φ : ∀ w, κ → C.system.K w)
    (hm : ∀ q : κ, ∀ s : ∀ w, C.system.K w, A.Section (fun w => (s w : (A.D w).CoordField)) → MeasurableSet {w | s w = φ w q})
    (u : J → Row Γ) (coef : J → κ) : MeasurableSet {w | (∑ j, ((φ w (coef j) : C.system.K w) : (A.D w).CoordField) • C.ray (u j) w) = 0} := by
  obtain ⟨a,ha,hr⟩ := C.system.enumerate
  let e (i : ℕ) (w : Ω) : C.system.K w := ⟨a i w,by rw [← SetLike.mem_coe,← hr]; exact Set.mem_range_self i⟩
  apply C.linear_tests; intro j
  apply A.recover ha
  · intro w; apply Set.mem_range.mp; rw [hr]; exact (φ w (coef j)).property
  · intro i; exact (hm (coef j) (e i) (ha i)).congr (Set.ext fun w => Subtype.ext_iff)

/-- A primitive homogeneous ternary relation over the intrinsic field on a
true nonvertical collinear triple. The given scalar identity is just the
two-by-two determinant equation for affinely collinear primary points. -/
theorem ternary {a : Arrow Γ} {w : Ω} (h : C.good a w) (uv : C.point a.left w 0 ≠ C.point a.right w 0)
    (line : (C.point a.left w 1-C.point a.witness w 1)*(C.point a.right w 0-C.point a.witness w 0) =
      (C.point a.left w 0-C.point a.witness w 0)*(C.point a.right w 1-C.point a.witness w 1)) :
    ∃ r s : C.system.K w, (r : (A.D w).CoordField) = C.switched a w ∧ r ≠ 0 ∧ s ≠ 0 ∧
      C.ray a.left w = r.val • C.ray a.right w + s.val • C.ray a.witness w := by
  let b : Arrow Γ := {a with dst := a.tag, tag := a.dst}
  have hb : C.good b w := ⟨h.1, fun he => h.2.2.1 (by simp only [point,Arrow.left,Arrow.witness]; rw [he]), uv,h.2.2.2.symm⟩
  refine ⟨⟨C.switched a w,C.switched_mem h⟩,⟨C.switched b w,C.switched_mem hb⟩,rfl,?_,?_,?_⟩
  · exact fun hz => (C.switched_ne h) (congrArg Subtype.val hz)
  · exact fun hz => (C.switched_ne hb) (congrArg Subtype.val hz)
  let u := a.left; let v := a.right; let t := a.witness
  let x := fun r => C.point r w 0; let y := fun r => C.point r w 1
  let s := fun r => C.gauge r w
  have hv := sub_ne_zero.mpr h.2.2.2; change x v-x t ≠ 0 at hv
  have ht : x t-x v ≠ 0 := sub_ne_zero.mpr h.2.2.2.symm
  have sg (r : Row Γ) : s r ≠ 0 := C.gauge_ne _ _
  change (y u-y t)*(x v-x t)=(x u-x t)*(y v-y t) at line
  change s u • ![x u,y u,1] = ((s u * ((x u-x t)/(x v-x t)) / s v) • (s v • ![x v,y v,1]))
      + ((s u * ((x u-x v)/(x t-x v)) / s t) • (s t • ![x t,y t,1]))
  simp only [smul_smul, div_mul_cancel₀ _ (sg _)]
  have ss : (x u - x v)/(x t - x v) = 1-(x u-x t)/(x v-x t) := by
    field_simp; ring
  rw [ss]; ext i; fin_cases i
  · change s u*x u = (s u*((x u-x t)/(x v-x t)))*x v+(s u*(1-(x u-x t)/(x v-x t)))*x t
    field_simp; ring
  · change s u*y u = (s u*((x u-x t)/(x v-x t)))*y v+(s u*(1-(x u-x t)/(x v-x t)))*y t
    field_simp; linear_combination s u * line
  · change s u*1 = (s u*((x u-x t)/(x v-x t)))*1+(s u*(1-(x u-x t)/(x v-x t)))*1; ring

/-- The field of actual holonomies is carried to the same field on translating
the root. The presentation is via any ambient rational field transport
preserving the named coordinates (e.g. the rank-field reindexing). -/
theorem field_map (t : Γ) (σ : Ω → Ω) (φ : ∀ w,(A.D (σ w)).CoordField ≃ₐ[ℚ] (A.D w).CoordField)
    (hx : ∀ w z i c, φ w (C.point (z,i) (σ w) c) = C.point (t+z,i) w c)
    (hm : ∀ z, C.marked (t+z) = σ ⁻¹' C.marked z) (w : Ω) :
    (C.system.K (σ w)).map (φ w).toAlgHom = C.system.K w := by
  have valid (k : Word Γ) (z : Γ) : C.trueWord k (t+z) w ↔ C.trueWord k z (σ w) := by
    have rr (z' : Γ) (i c) : φ w ((A.D (σ w)).x (C.name z' i c)) = (A.D w).x (C.name (t+z') i c) := hx w z' i c
    unfold trueWord; dsimp only
    simp only [add_assoc,hm,Set.mem_preimage]
    change (∀ i, _ ∧ _ ∧ (A.D w).x _ ≠ (A.D w).x _ ∧ (A.D w).x _ ≠ (A.D w).x _ ∧
        ∀ c : Fin 2, (A.D w).x _ = (A.D w).x _) ↔
      (∀ i, _ ∧ _ ∧ (A.D (σ w)).x _ ≠ (A.D (σ w)).x _ ∧ (A.D (σ w)).x _ ≠ (A.D (σ w)).x _ ∧ ∀ c : Fin 2, (A.D (σ w)).x _ = (A.D (σ w)).x _)
    simp only [← rr,ne_eq,(φ w).injective.eq_iff]
  have hol (k : Word Γ) (z : Γ) : φ w (C.holonomy k z (σ w)) = C.holonomy k (t+z) w := by
    change φ w (∏ i, (C.point (z+(k.2 i).off,(k.2 i).src) (σ w) 0-C.point (z+(k.2 i).off,(k.2 i).tag) (σ w) 0)/
        (C.point (z+(k.2 i).off,(k.2 i).dst) (σ w) 0-C.point (z+(k.2 i).off,(k.2 i).tag) (σ w) 0)) =
        ∏ i, (C.point (t+z+(k.2 i).off,(k.2 i).src) w 0-C.point (t+z+(k.2 i).off,(k.2 i).tag) w 0)/
        (C.point (t+z+(k.2 i).off,(k.2 i).dst) w 0-C.point (t+z+(k.2 i).off,(k.2 i).tag) w 0)
    simp only [map_prod,map_div₀,map_sub,hx,add_assoc]
  rw [Patterns.K, Patterns.K,IntermediateField.adjoin_map]; congr 1; ext y; constructor
  · rintro ⟨b,⟨k,z,hv,rfl⟩,rfl⟩; exact ⟨k,t+z,(valid k z).mpr hv,(hol k z).symm⟩
  · rintro ⟨k,z,hv,rfl⟩
    have e : t+(z-t)=z := by abel
    exact ⟨_,⟨k,z-t,(valid k _).mp (e.symm ▸ hv),rfl⟩,by change φ w (C.holonomy k (z-t) (σ w))=C.holonomy k z w; rw [hol,e]⟩

end Coordinates
end
end Erdos101.Stencil8
