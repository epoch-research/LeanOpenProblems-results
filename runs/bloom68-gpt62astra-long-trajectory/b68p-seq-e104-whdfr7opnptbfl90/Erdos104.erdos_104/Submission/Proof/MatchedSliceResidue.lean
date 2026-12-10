import Submission.Proof.LayerWallResidue

/-! Restrict the domain of a residue, rather than postulating a retraction
from a larger field. Composition uses only the matched subrings. -/
namespace Audit104.MatchedSlice
noncomputable section
open Height LayerWall

structure Mark (F C : Type*) [CommRing F] [CommRing C] where
  reg : Subring F
  ev : reg →+* C

namespace Mark
variable {F C B A L : Type*} [CommRing F] [CommRing C] [CommRing B] [CommRing A] [CommRing L]
    (M : Mark F C)

def Matches (x : F) (c : C) : Prop := ∃ r : M.reg, (r : F) = x ∧ M.ev r = c

variable {M} {x y : F} {a b : C}

theorem Matches.unique (h : M.Matches x a) (h' : M.Matches x b) : a = b := by
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨s,hs,rfl⟩ := h'
  exact congrArg M.ev (Subtype.ext hs.symm)

theorem Matches.add (h : M.Matches x a) (h' : M.Matches y b) : M.Matches (x+y) (a+b) := by
  obtain ⟨r,rfl,rfl⟩ := h; obtain ⟨s,rfl,rfl⟩ := h'; exact ⟨r+s,rfl,map_add ..⟩

theorem Matches.mul (h : M.Matches x a) (h' : M.Matches y b) : M.Matches (x*y) (a*b) := by
  obtain ⟨r,rfl,rfl⟩ := h; obtain ⟨s,rfl,rfl⟩ := h'; exact ⟨r*s,rfl,map_mul ..⟩

theorem Matches.neg (h : M.Matches x a) : M.Matches (-x) (-a) := by
  obtain ⟨r,rfl,rfl⟩ := h; exact ⟨-r,rfl,map_neg ..⟩

theorem Matches.sub (h : M.Matches x a) (h' : M.Matches y b) : M.Matches (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

variable (M) in
theorem zero_matches : M.Matches 0 0 := ⟨0,rfl,map_zero _⟩

variable (M) in
theorem one_matches : M.Matches 1 1 := ⟨1,rfl,map_one _⟩

theorem Matches.ne_zero (h : M.Matches x a) (ha : a ≠ 0) : x ≠ 0 :=
  fun e ↦ ha ((e ▸ h : M.Matches 0 a).unique M.zero_matches)

variable (M) (g : B →+* C)

/-- Elements regular for the first residue whose value comes from `B`. -/
def pullReg : Subring F where
  carrier := {x | ∃ b, M.Matches x (g b)}
  zero_mem' := ⟨0,(map_zero g).symm ▸ M.zero_matches⟩
  one_mem' := ⟨1,(map_one g).symm ▸ M.one_matches⟩
  add_mem' := by rintro _ _ ⟨b,h⟩ ⟨c,h'⟩; exact ⟨b+c,(map_add g b c).symm ▸ h.add h'⟩
  mul_mem' := by rintro _ _ ⟨b,h⟩ ⟨c,h'⟩; exact ⟨b*c,(map_mul g b c).symm ▸ h.mul h'⟩
  neg_mem' := by rintro _ ⟨b,h⟩; exact ⟨-b,(map_neg g b).symm ▸ h.neg⟩

private def valAt (x : M.pullReg g) : B := x.property.choose
private theorem valAt_spec (x : M.pullReg g) : M.Matches x (g (M.valAt g x)) := x.property.choose_spec

/-- Invert the embedding only on its image, and only on the indicated subring. -/
def pull (hg : Function.Injective g) : Mark F B where
  reg := M.pullReg g
  ev := {
    toFun := M.valAt g
    map_zero' := hg ((M.valAt_spec g 0).unique ((map_zero g).symm ▸ M.zero_matches))
    map_one' := hg ((M.valAt_spec g 1).unique ((map_one g).symm ▸ M.one_matches))
    map_add' := fun x y ↦ hg ((M.valAt_spec g (x+y)).unique (by rw [map_add]; exact (M.valAt_spec g x).add (M.valAt_spec g y)))
    map_mul' := fun x y ↦ hg ((M.valAt_spec g (x*y)).unique (by rw [map_mul]; exact (M.valAt_spec g x).mul (M.valAt_spec g y))) }

theorem matches_pull (hg : Function.Injective g) {x : F} {a : B} (h : M.Matches x (g a)) :
    (M.pull g hg).Matches x a :=
  let t : M.pullReg g := ⟨x,a,h⟩
  ⟨t,rfl,hg ((M.valAt_spec g t).unique h)⟩

theorem matches_pull_iff (hg : Function.Injective g) {x : F} {a : B} :
    (M.pull g hg).Matches x a ↔ M.Matches x (g a) := by
  refine ⟨?_,M.matches_pull g hg⟩
  rintro ⟨t,rfl,rfl⟩; exact M.valAt_spec g t

variable (N : Mark L B) (j : L →+* C) (hj : Function.Injective j)

/-- First read in `C`; require a value from the *second regular subring*
under `j`; apply its residue. This need not contain all of `C` as constants. -/
def chain : Mark F B :=
  let P := M.pull (j.comp N.reg.subtype) (hj.comp Subtype.val_injective)
  ⟨P.reg,N.ev.comp P.ev⟩

theorem matches_chain {x : F} {y : L} {c : B} (h : M.Matches x (j y)) (h' : N.Matches y c) :
    (M.chain N j hj).Matches x c := by
  obtain ⟨r,rfl,hr⟩ := h'
  obtain ⟨t,ht,et⟩ := M.matches_pull (j.comp N.reg.subtype) (hj.comp Subtype.val_injective) (a := r) h
  exact ⟨t,ht,(congrArg N.ev et).trans hr⟩

theorem matches_chain_iff {x : F} {c : B} : (M.chain N j hj).Matches x c ↔
    ∃ r : N.reg, M.Matches x (j (r : L)) ∧ N.ev r = c := by
  constructor
  · rintro ⟨t,rfl,rfl⟩
    let g := j.comp N.reg.subtype
    let h := hj.comp (Subtype.val_injective (p := (· ∈ N.reg)))
    let P := M.pull g h
    exact ⟨P.ev t,(M.matches_pull_iff g h).mp ⟨t,rfl,rfl⟩,rfl⟩
  · rintro ⟨r,hr,he⟩; exact M.matches_chain N j hj hr ⟨r,rfl,he⟩

section Place
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [IsAlgClosed K]
  [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E] [FunctionField K E] (P : Place K E)

def ofPlace : Mark E K := ⟨P.integers.toSubring,read P⟩

theorem of_reads {x : E} {a : K} (h : Reads P x a) : (ofPlace P).Matches x a :=
  ⟨⟨x,integral_of_reads P h⟩,rfl,(read_eq_iff P _ a).mpr h⟩
theorem matches_ofPlace_iff {x : E} {a : K} : (ofPlace P).Matches x a ↔ Reads P x a := by
  refine ⟨?_,of_reads P⟩
  rintro ⟨t,rfl,rfl⟩; exact (read_eq_iff P t _).mp rfl
end Place
end Mark
end
end Audit104.MatchedSlice
