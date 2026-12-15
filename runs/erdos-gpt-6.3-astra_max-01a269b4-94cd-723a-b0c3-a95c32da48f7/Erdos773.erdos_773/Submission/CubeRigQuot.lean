import Submission.CubeRigCube

/-! # Linear algebra modulo exact lists

Multiplication by *any* integer sequence preserves exact lists on `bM`, so we may
quotient by them before differencing. Approximate lists on this quotient still keep
track of the cost in precision of each multiplication.
-/

noncomputable section
open Filter Finset
namespace E773.CubeRig

variable [Scale]

def exactLists : Submodule Z TF where
  carrier := {F | Listed 0 bM F}
  add_mem' := fun h g => Listed.add h g
  zero_mem' := Listed.zero
  smul_mem' := fun c _ h => Listed.smul_zero h c

abbrev V := TF ⧸ exactLists

def InList (E : H) (x : V) : Prop := ∃ F : TF, Listed E bM F ∧ exactLists.mkQ F = x

variable {F G : TF} {E B : H} {x y : V} {k : Z}

theorem inList_iff : InList E (exactLists.mkQ F) ↔ Listed E bM F := by
  refine ⟨?_,fun h => ⟨F,h,rfl⟩⟩
  rintro ⟨G,hG,h⟩
  have he : Listed 0 bM (F-G) := (Submodule.Quotient.eq exactLists).mp h.symm
  simpa only [sub_add_cancel] using (he.of_zero.add hG)

namespace InList

theorem add (h : InList E x) (g : InList E y) : InList E (x+y) := by
  obtain ⟨F,hF,rfl⟩ := h
  obtain ⟨G,hG,rfl⟩ := g
  exact ⟨_, hF.add hG, map_add _ _ _⟩

theorem sub (h : InList E x) (g : InList E y) : InList E (x-y) := by
  obtain ⟨F,hF,rfl⟩ := h
  obtain ⟨G,hG,rfl⟩ := g
  exact ⟨_, hF.sub hG, map_sub _ _ _⟩

theorem smul (h : InList E x) (hk : vz k ≪ₛ B) : InList (B*E) (k • x) := by
  obtain ⟨F,hF,rfl⟩ := h
  exact ⟨_, hF.smul hk, map_smul _ _ _⟩

theorem smul_mild (h : InList E x) (hk : Mild (vz k)) : InList E (k • x) := by
  obtain ⟨F,hF,rfl⟩ := h
  exact ⟨_, hF.smul_mild hk, map_smul _ _ _⟩

theorem cancel (h : InList E (k • x)) (hk : ∀ᶠ i in U, 0 < k i) (hm : Mild (vz k)) :
    InList E x := by
  obtain ⟨F,rfl⟩ := exactLists.mkQ_surjective x
  rw [← map_smul] at h
  exact inList_iff.mpr <| (inList_iff.mp h).of_smul (hk.mono fun _ hi => hi.ne') hm

end InList

def dil (F : TF) (k : Z) : TF := fun i t => F i (k i * t)

/-- Input scaling of a flat function becomes an additive map in the scale. -/
def coeff (hf : Flat F) : Z →+ V :=
  AddMonoidHom.mk' (fun a => exactLists.mkQ (dil F a)) <| by
    intro a b
    rw [← map_add]
    apply (Submodule.Quotient.eq exactLists).mpr
    change Listed 0 bM (dil F (a+b) - (dil F a + dil F b))
    apply (hf.defect (s := bM) (fun i t => a i*t) (fun i t => b i*t)).congr
    filter_upwards with i x _
    simp only [dil, Pi.sub_apply, Pi.add_apply, add_mul, sub_add_eq_sub_sub]

theorem coeff_apply (hf : Flat F) (a : Z) : coeff hf a = exactLists.mkQ (dil F a) := rfl

theorem coeff_sub (hf : Flat F) (hg : Flat G) (a : Z) :
    (coeff hf - coeff hg) a = exactLists.mkQ (dil (F-G) a) := by
  rw [AddMonoidHom.sub_apply, coeff_apply, coeff_apply, ← map_sub]
  rfl

def input (F G : TF) (d c : Z) :=
  (c^2-d^2) • dil F (c^2+d^2) - (c^2+d^2) • dil G (c^2-d^2)

/-- Fix the second coefficient of the dense relation. -/
theorem dense_input (h : TRel F G) :
    ∃ d : Z, Thick fun c => Listed (qH/nH) bM (input F G d c) := by
  obtain ⟨S,K,hd,hK,hs⟩ := h
  obtain ⟨d,s,hd',hs',hh⟩ := thick_slice hd
    (hs.mono fun _ hi _ hp => (hi _ hp).1)
  refine ⟨d,s,hd',hs',?_⟩
  intro c hc
  obtain ⟨A,hA⟩ := ev_ex.mp ((hs.and (hh c hc)).mono fun _ hi => (hi.1 _ hi.2).2)
  refine ⟨fun i => K i * Q i / N i,A,?_,?_,hA.mono fun _ hi => hi.2⟩
  · change (val K * qH / nH) ≪ₛ qH / nH
    rw [mul_div_assoc]
    exact SLe.smul hK (SLe.refl _)
  · exact hK.mono (sz_nonneg _) (vle.mpr <| hA.mono fun _ hi => hi.1)

end E773.CubeRig
