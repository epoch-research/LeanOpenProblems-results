import Submission.E101.Additive.TerminalReadout
import Submission.E101.Additive.SamplerCap

/-! # A private scale from five named mate pairs

`Y` is a single redraw of the name bank. There is no cap, or spanning
square, at the physical limit in this argument. Scalar labels enter only
later, as keys identifying lists of names.
-/
noncomputable section
open scoped Classical
namespace E101.Terminal.Packet
open Finset Submodule
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Same homogeneous representative up to *nonzero* scale. -/
def Rep (x y : V) : Prop := ∃ a : ℝ, a ≠ 0 ∧ a • x = y

namespace Rep
protected theorem refl (x : V) : Rep x x := ⟨1,one_ne_zero,one_smul ..⟩
protected theorem symm {x y : V} (h : Rep x y) : Rep y x := by
  obtain ⟨a,ha,rfl⟩ := h; exact ⟨a⁻¹,inv_ne_zero ha,inv_smul_smul₀ ha _⟩
protected theorem trans {x y z : V} (h : Rep x y) (h' : Rep y z) : Rep x z := by
  obtain ⟨a,ha,rfl⟩ := h; obtain ⟨b,hb,rfl⟩ := h'; exact ⟨b*a,mul_ne_zero hb ha,mul_smul ..⟩
theorem nonzero {x y : V} (h : Rep x y) (hx : x ≠ 0) : y ≠ 0 := by
  obtain ⟨a,ha,rfl⟩ := h; exact smul_ne_zero ha hx
theorem mem {x y : V} (h : Rep x y) {P : Submodule ℝ V} (hx : x ∈ P) : y ∈ P := by
  obtain ⟨a,_,rfl⟩ := h; exact P.smul_mem _ hx
end Rep

/-- The vector two-space over a projective line. This definition also
allows a degenerate pair of spanning vectors. -/
def plane (x d : V) := span ℝ (Set.range ![x,d])

/-- Cap on *lifted* named rays within one bank. No mixed-bank cap is needed. -/
structure BankCap {N : Type*} [Fintype N] (Y : N → V) : Prop where
  nonzero : ∀ n, Y n ≠ 0
  separate : ∀ {n m}, Rep (Y n) (Y m) → n = m
  four : ∀ x d : V, (univ.filter fun n => Y n ∈ plane x d).card ≤ 4

/-- A list of eligible names, not an a priori choice of an off-line square. -/
@[ext] structure Mates (N : Type*) where
  lo : Fin 5 → N
  hi : Fin 5 → N
  distinct : Function.Injective lo
  moved : lo 0 ≠ hi 0

/-- In this occurrence, the five labelled mates differ by the *same* `d`.
The low slot numbered 0 reads the designated base. -/
def Fits {N : Type*} (m : Mates N) (Y : N → V) (x d : V) : Prop :=
  ∃ y : Fin 5 → V, y 0 = x ∧ (∀ i, Rep (Y (m.lo i)) (y i)) ∧ (∀ i, Rep (Y (m.hi i)) (y i+d))

namespace Fits
variable {N : Type*} [Fintype N] {m : Mates N} {Y : N → V} {x d : V}

omit [Fintype N] in
theorem base (h : Fits m Y x d) : Rep (Y (m.lo 0)) x := by
  obtain ⟨y,h,lo,_⟩ := h; exact h ▸ lo 0

theorem independent (h : Fits m Y x d) (cap : BankCap Y) : LinearIndependent ℝ ![x,d] := by
  obtain ⟨y,h0,lo,hi⟩ := h
  have X := h0 ▸ lo 0; have X' : Rep (Y (m.hi 0)) (x+d) := h0 ▸ hi 0
  apply (LinearIndependent.pair_iff' (X.nonzero (cap.nonzero _))).mpr
  intro a ha
  have sum : (1+a) • x = x+d := by rw [add_smul,one_smul,ha]
  have non : 1+a ≠ 0 := by intro e; exact X'.nonzero (cap.nonzero _) (by rw [← sum,e,zero_smul])
  exact m.moved (cap.separate ((X.trans ⟨_,non,sum⟩).trans X'.symm))

/-- Any two admissible readings of these SAME drawn names differ by just
one common scalar, simultaneously on the base and the mate difference. -/
theorem rigid (cap : BankCap Y) (h : Fits m Y x d) {x' d' : V} (h' : Fits m Y x' d') :
    ∃ a : ℝ, a ≠ 0 ∧ a • x = x' ∧ a • d = d' := by
  have li := h.independent cap
  obtain ⟨y,hy,lo,hi⟩ := h; obtain ⟨y',hy',lo',hi'⟩ := h'
  obtain ⟨i,off⟩ : ∃ i, y i ∉ plane x d := by
    by_contra! all
    have bound := card_le_card_of_injOn (s := (univ : Finset (Fin 5))) (t := univ.filter (fun n => Y n ∈ plane x d))
      m.lo (fun j _ => mem_filter.mpr ⟨mem_univ _,(lo j).symm.mem (all j)⟩) m.distinct.injOn
    have := bound.trans (cap.four x d); norm_num at this
  have tri : LinearIndependent ℝ ![x,d,y i] := by
    convert! li.finSnoc off using 1
    funext k; fin_cases k <;> rfl
  obtain ⟨a,ha,ea⟩ := (lo 0).symm.trans (lo' 0); rw [hy,hy'] at ea
  obtain ⟨b,_,eb⟩ := (hi 0).symm.trans (hi' 0); rw [hy,hy'] at eb
  obtain ⟨c,_,ec⟩ := (lo i).symm.trans (lo' i)
  obtain ⟨e,_,ee⟩ := (hi i).symm.trans (hi' i)
  obtain ⟨hab,_,_⟩ := square_scales x d (y i) tri a b c e (by rw [ea,eb,ec,ee]; abel)
  rw [← hab,smul_add,ea] at eb
  exact ⟨a,ha,ea,add_left_cancel eb⟩
end Fits

def normalize (f : V →ₗ[ℝ] ℝ) (d x : V) := (f d)⁻¹ • x

theorem normalize_eq {N : Type*} [Fintype N] {m : Mates N} {Y : N → V} (cap : BankCap Y)
    {x d x' d' : V} (h : Fits m Y x d) (h' : Fits m Y x' d') (f : V →ₗ[ℝ] ℝ) :
    normalize f d x = normalize f d' x' := by
  obtain ⟨a,ha,rfl,rfl⟩ := h.rigid cap h'
  simp [normalize,smul_smul,ha]

/-- An affine line of readouts lies over a vector two-space in the *drawn*
bank. Injectivity of the assignment to names controls multiplicities. -/
theorem lineCap_of_reps {N : Type*} [Fintype N] {Y : N → V} (cap : BankCap Y) {T : Finset V}
    (name : T → N) (inj : Function.Injective name) (rep : ∀ v : T, Rep (Y (name v)) v.val) :
    Sampler.LineCap T := by
  intro x d _
  let U := T.filter (fun v => ∃ a : ℝ, v = x+a • d)
  let b (v : U) : T := ⟨v.val,(mem_filter.mp v.property).1⟩
  have maps (v : U) : Y (name (b v)) ∈ plane x d := by
    obtain ⟨a,e⟩ := (mem_filter.mp v.property).2
    apply (rep (b v)).symm.mem; change v.val ∈ _; rw [e]
    exact (plane x d).add_mem (subset_span ⟨0,rfl⟩) ((plane x d).smul_mem _ (subset_span ⟨1,rfl⟩))
  have bound := card_le_card_of_injOn (s := (univ : Finset U)) (t := univ.filter (fun n => Y n ∈ plane x d))
    (name ∘ b) (fun v _ => mem_filter.mpr ⟨mem_univ _,maps v⟩)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun v : T => v.val) (inj h)))
  simpa only [card_univ,Fintype.card_coe] using bound.trans (cap.four x d)

/-- Factor normalized values through private keys. `same` concerns only
names, and `identify` only the designated low name; none of the `x,d` is
assumed private. The common functional is chosen by the caller *after*
selecting the finitely many representations. -/
theorem private_read {I K N : Type*} [Fintype I] [Fintype N] (key : I → K) (m : I → Mates N)
    (same : ∀ i j, key i = key j → m i = m j)
    (identify : ∀ i j, (m i).lo 0 = (m j).lo 0 → key i = key j)
    {Y : N → V} (cap : BankCap Y) (x d : I → V) (fit : ∀ i, Fits (m i) Y (x i) (d i))
    (f : V →ₗ[ℝ] ℝ) (nz : ∀ i, f (d i) ≠ 0) :
    ∃ R : K → V, (∀ i, R (key i) = normalize f (d i) (x i)) ∧ (Set.range key).InjOn R ∧
      Sampler.LineCap (univ.image (R ∘ key)) := by
  classical
  let v i := normalize f (d i) (x i)
  let R (k : K) := if h : ∃ i, key i=k then v h.choose else 0
  have atKey (i : I) : R (key i) = v i := by
    let h : ∃ j, key j=key i := ⟨i,rfl⟩
    simp only [R,dif_pos h]
    exact normalize_eq cap ((same _ _ h.choose_spec) ▸ fit h.choose) (fit i) f
  have reads (i : I) : Rep (Y ((m i).lo 0)) (R (key i)) := by
    rw [atKey]; exact (fit i).base.trans ⟨_,inv_ne_zero (nz i),rfl⟩
  refine ⟨R,atKey,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    exact identify i j (cap.separate ((h ▸ reads i).trans (reads j).symm))
  · let T := univ.image (R ∘ key)
    have pre (a : T) : ∃ i, R (key i)=a.val := (mem_image.mp a.property).imp fun _ h => h.2
    let idx (a : T) := (pre a).choose
    have eqn (a : T) : R (key (idx a))=a.val := (pre a).choose_spec
    apply lineCap_of_reps cap (fun a : T => (m (idx a)).lo 0)
    · intro a b h; exact Subtype.ext ((eqn a).symm.trans ((congrArg R (identify _ _ h)).trans (eqn b)))
    · intro a; exact eqn a ▸ reads (idx a)

end E101.Terminal.Packet
