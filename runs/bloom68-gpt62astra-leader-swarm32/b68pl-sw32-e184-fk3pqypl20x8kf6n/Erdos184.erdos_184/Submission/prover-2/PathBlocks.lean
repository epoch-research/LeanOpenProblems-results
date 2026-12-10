import Submission.InvolutionColor
import Submission.LinearTrace

/-! # Two-slot blocks and local order preserving partial rematching -/

namespace Erdos184.PathTools

noncomputable section

open Function

/-- Construct a tracing system from a locally bijective relation with decreasing weight. -/
private def chooseNext {X : Type*} (r : X → Prop) : Option X :=
  open scoped Classical in if h : ∃ x, r x then some h.choose else none

private theorem chooseNext_eq {X : Type*} (r : X → Prop) (u : ∀ a b, r a → r b → a = b) (y : X) :
    chooseNext r = some y ↔ r y := by
  classical
  unfold chooseNext
  split
  next h =>
    simp only [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, u _ _ h.choose_spec⟩
  next h => simp_all

def TraceSystem.ofRel {X : Type*} (r : X → X → Prop) (w : X → ℕ)
    (hu : ∀ x a b, r x a → r x b → a = b) (hv : ∀ x a b, r a x → r b x → a = b)
    (hd : ∀ x y, r x y → w y < w x) : TraceSystem X where
  next x := chooseNext (r x)
  prev y := chooseNext (r · y)
  inv_iff := (chooseNext_eq _ (hu _) _).trans (chooseNext_eq _ (hv _) _).symm
  weight := w
  drop := fun h => hd _ _ ((chooseNext_eq _ (hu _) _).mp h)

@[simp] theorem TraceSystem.ofRel_next {X : Type*} (r : X → X → Prop) (w hu hv hd) (x y : X) :
    (TraceSystem.ofRel r w hu hv hd).next x = some y ↔ r x y := chooseNext_eq _ (hu _) _
@[simp] theorem TraceSystem.ofRel_prev {X : Type*} (r : X → X → Prop) (w hu hv hd) (x y : X) :
    (TraceSystem.ofRel r w hu hv hd).prev y = some x ↔ r x y := chooseNext_eq _ (hv _) _

/-- Each incidence lies in one of a collection of finite linearly ordered groups. -/
structure Slots (D C : Type*) where
  loc : D → C
  size : C → ℕ
  idx : D → ℕ
  lt_size : ∀ d, idx d < size (loc d)
  slot_exists : ∀ c i, i < size c → ∃ d, loc d = c ∧ idx d = i
  slot_ext : ∀ x y, loc x = loc y → idx x = idx y → x = y

namespace Slots
variable {D C : Type*} (B : Slots D C)

private def adjIndex (i m : ℕ) := if i % 2 = 1 then i-1 else if i+1 < m then i+1 else i
private theorem adjIndex_lt {i m : ℕ} (h : i < m) : adjIndex i m < m := by
  unfold adjIndex; split <;> (try split) <;> omega
private theorem adjIndex_twice {i m : ℕ} (h : i < m) : adjIndex (adjIndex i m) m = i := by
  unfold adjIndex; split_ifs <;> omega

/-- The adjacent partner, with the final singleton fixed in an odd-size group. -/
def mate (d : D) :=
  (B.slot_exists (B.loc d) (adjIndex (B.idx d) (B.size (B.loc d))) (adjIndex_lt (B.lt_size d))).choose
@[simp] theorem loc_mate (d : D) : B.loc (B.mate d) = B.loc d := Exists.choose_spec
  (B.slot_exists (B.loc d) (adjIndex (B.idx d) _) (adjIndex_lt (B.lt_size d))) |>.1
private theorem idx_mate (d : D) : B.idx (B.mate d) = adjIndex (B.idx d) (B.size (B.loc d)) :=
  Exists.choose_spec (B.slot_exists (B.loc d) (adjIndex (B.idx d) _) (adjIndex_lt (B.lt_size d))) |>.2
@[simp] theorem mate_twice (d : D) : B.mate (B.mate d) = d := by
  apply B.slot_ext <;> simp [idx_mate,adjIndex_twice (B.lt_size d)]

/-- Half-edges at each side of an original edge receive opposite signs. Every complete adjacent
pair at a vertex also receives opposite signs. A doubled dummy copy handles unpaired last slots. -/
theorem exists_sign [Finite D] (rev : D → D) (hr : Involutive rev) (hrn : ∀ d, rev d ≠ d) :
    ∃ sign : D → Bool, (∀ d, sign (rev d) ≠ sign d) ∧
      ∀ d, B.mate d ≠ d → sign (B.mate d) ≠ sign d := by
  classical
  let f : D × Bool → D × Bool := fun z => (rev z.1,z.2)
  let g : D × Bool → D × Bool := fun z => (B.mate z.1, if B.mate z.1 = z.1 then !z.2 else z.2)
  have hf : Involutive f := by rintro ⟨d,b⟩; simp [f,hr d]
  have hg : Involutive g := by
    rintro ⟨d,b⟩; by_cases h : B.mate d = d
    · simp [g,h]
    · simp [g,h,Ne.symm h]
  have hfn : ∀ z, f z ≠ z := by rintro ⟨d,b⟩ h; exact hrn d (congrArg Prod.fst h)
  have hgn : ∀ z, g z ≠ z := by
    rintro ⟨d,b⟩; by_cases h : B.mate d = d <;> simp [g,h]
  obtain ⟨sg,hf',hg'⟩ := Tools.twoInvolutionsColor hf.toPerm hg.toPerm hf hg hfn hgn
  refine ⟨fun d => sg (d,false),fun d => hf' (d,false),?_⟩
  intro d h; simpa [g,h] using hg' (d,false)

abbrev block (x : D) := B.idx x / 2
def Full (x : D) : Prop := B.block x < B.size (B.loc x) / 2

variable (sg : D → Bool) (hm : ∀ d, B.mate d ≠ d → sg (B.mate d) ≠ sg d)

include hm in
/-- Inside a pair, the sign determines the slot. -/
theorem unique_sign {x y : D} (h : B.loc x = B.loc y) (he : B.block x = B.block y)
    (hs : sg x = sg y) : x = y := by
  by_contra hne
  have hx := B.lt_size x
  have hy := B.lt_size y
  rw [← h] at hy
  have hxy : B.idx x ≠ B.idx y := fun hz => hne (B.slot_ext x y h hz)
  have hin : B.idx (B.mate x) = B.idx y := by
    rw [idx_mate]; unfold adjIndex; unfold block at he
    split_ifs <;> omega
  have hmate : B.mate x = y := B.slot_ext _ _ ((B.loc_mate x).trans h) hin
  exact hm x (hmate ▸ Ne.symm hne) (hmate ▸ hs.symm)

include hm in
/-- Each full pair contains both signs. -/
theorem find_sign (c : C) (j : ℕ) (h : j < B.size c / 2) (b : Bool) :
    ∃ x, B.loc x = c ∧ B.block x = j ∧ sg x = b := by
  obtain ⟨x,hx,hi⟩ := B.slot_exists c (2*j) (by omega)
  have hidx : B.idx (B.mate x) = 2*j+1 := by
    rw [idx_mate,hi,hx]; unfold adjIndex; split <;> (try split) <;> omega
  by_cases hb : sg x = b
  · exact ⟨x,hx,by simp [block,hi],hb⟩
  · have hflip := hm x (fun e => by rw [e,hi] at hidx; omega)
    have hnew : sg (B.mate x) = b := by cases b <;> cases hs : sg x <;> cases hs' : sg (B.mate x) <;> simp_all
    exact ⟨B.mate x,(B.loc_mate x).trans hx,by unfold block; omega,hnew⟩

/-- Match the negative slot of one block to the positive slot of its successor, if full. -/
def Step (rev : D → D) (x y : {i : D // sg i = true}) : Prop :=
   B.loc (rev x) = B.loc y ∧ B.block (rev x) + 1 = B.block y ∧ B.Full y

variable (rev : D → D) (hr : Involutive rev) (hrev : ∀ x, sg (rev x) ≠ sg x)

include hm in
theorem step_functional (x y z) (hy : B.Step sg rev x y) (hz : B.Step sg rev x z) : y = z :=
  Subtype.ext (B.unique_sign sg hm (hy.1.symm.trans hz.1) (hy.2.1.symm.trans hz.2.1)
    (y.2.trans z.2.symm))

include hm hr hrev in
theorem step_inj (x y z) (hy : B.Step sg rev y x) (hz : B.Step sg rev z x) : y = z := by
  have hf (e : {i : D // sg i = true}) : sg (rev e) = false := by
    have := hrev e; cases h : sg (rev e) <;> simp_all [e.2]
  apply Subtype.ext; apply hr.injective
  exact B.unique_sign sg hm (hy.1.trans hz.1.symm) (by have := hy.2.1; have := hz.2.1; omega)
    ((hf y).trans (hf z).symm)

include hm hr hrev in
/-- A source slot is unpaired or in the first block. -/
theorem source_bound (x : {i : D // sg i = true}) (hn : ¬∃ y, B.Step sg rev y x)
    (hfull : B.Full x) : B.block x = 0 := by
  by_contra hx
  have hj : B.block x-1 < B.size (B.loc x)/2 := by unfold Full at hfull; omega
  obtain ⟨y,hy,hb,hs⟩ := B.find_sign sg hm (B.loc x) (B.block x-1) hj false
  have hpos : sg (rev y) = true := by have := hrev y; cases h : sg (rev y) <;> simp_all
  let z : {i : D // sg i = true} := ⟨rev y,hpos⟩
  apply hn; refine ⟨z,?_,?_,hfull⟩
  · simpa [z,hr y] using hy
  · change B.block (rev (rev y)) + 1 = _; rw [hr y,hb]; omega

include hm in
/-- A sink slot is unpaired or in the last full block. -/
theorem sink_bound (x : {i : D // sg i = true}) (hn : ¬∃ y, B.Step sg rev x y)
    (hfull : B.Full (rev x)) : B.block (rev x)+1 = B.size (B.loc (rev x))/2 := by
  by_contra h
  have hf := hfull; unfold Full at hf
  have hj : B.block (rev x)+1 < B.size (B.loc (rev x))/2 := by omega
  obtain ⟨y,hy,hb,hs⟩ := B.find_sign sg hm _ _ hj true
  refine hn ⟨⟨y,hs⟩,hy.symm,hb.symm,?_⟩
  unfold Full; simpa [hy,hb] using hj

end Slots
end
end Erdos184.PathTools
