import Submission.TwoFrames

/-! Ordinary two-frame specialization allowing the full finite pointwise language, such as
complex conjugation, real-part tests, signs and metric guards. -/

noncomputable section
namespace Erdos104.TwoFrames
open Filter Germ
variable {I J σ γ α β Q R : Type*}

/-- Finite computations over coordinates. Unary/binary symbols can be *any* fixed
operations at the ordinary level, not just regular functions or polynomials. -/
inductive Recipe (σ R : Type*)
  | var (i : σ)
  | literal (r : R)
  | unary (f : R→R) (e : Recipe σ R)
  | binary (f : R→R→R) (e₁ e₂ : Recipe σ R)

namespace Recipe

def val (x : σ→R) : Recipe σ R → R
  | .var i => x i
  | .literal r => r
  | .unary f e => f (val x e)
  | .binary f e g => f (val x e) (val x g)

/-- Interpret the same operations on germs pointwise. -/
def up (U : Ultrafilter I) : Recipe σ R → Recipe σ (F U R)
  | .var i => .var i
  | .literal r => .literal (Germ.const r)
  | .unary f e => .unary (Germ.map f) (e.up U)
  | .binary f e g => .binary (Germ.map₂ f) (e.up U) (g.up U)

theorem val_repr (U : Ultrafilter I) (x : σ→I→R) (e : Recipe σ R) :
    val (fun i ↦ Germ.ofFun (l:=(U:Filter I)) (x i)) (e.up U) =
      Germ.ofFun (fun j ↦ val (fun i ↦ x i j) e) := by
  induction e with
  | var i => rfl
  | literal r => rfl
  | unary f e ih => simp only [up,val,ih,map_coe]; rfl
  | binary f e g h₁ h₂ => simp only [up,val,h₁,h₂,map₂_coe]

theorem pair_repr (e : Recipe (α⊕β) R) (U : Ultrafilter I)
    {a : α→F U R} {b : β→F U R} {g : α→I→R} {z : β→I→R}
    (hg : ∀ j, Germ.ofFun (l:=(U:Filter I)) (g j)=a j) (hz : ∀ j, Germ.ofFun (l:=(U:Filter I)) (z j)=b j) :
    (e.up U).val (Sum.elim a b) = Germ.ofFun (l:=(U:Filter I)) (fun i ↦
      e.val (Sum.elim (fun j ↦ g j i) (fun j ↦ z j i))) := by
  let x := Sum.elim g z
  have eh : (fun j ↦ Germ.ofFun (l:=(U:Filter I)) (x j)) = Sum.elim a b := by
    funext j; cases j with
    | inl j => exact hg j
    | inr j => exact hz j
  rw [← eh,val_repr]
  apply congrArg Germ.ofFun
  funext i; apply congrArg (fun f ↦ val f e); funext j; cases j <;> rfl

end Recipe

/-- A finite list of equality/inequality tests, including terms such as `conj z` for which
plain polynomial specialization is insufficient. -/
structure Tests (σ R Q : Type*) where
  lhs : Q→Recipe σ R
  rhs : Q→Recipe σ R
  same : Q→Prop

namespace Tests

def sat (d : Tests σ R Q) (x : σ→R) : Prop :=
  ∀ q, (d.lhs q).val x = (d.rhs q).val x ↔ d.same q

def up (d : Tests σ R Q) (U : Ultrafilter I) : Tests σ (F U R) Q :=
  ⟨fun q ↦ (d.lhs q).up U,fun q ↦ (d.rhs q).up U,d.same⟩

theorem realize [Finite Q] (d : Tests σ R Q) (U : Ultrafilter I) (x : σ→I→R)
    (h : (d.up U).sat (fun j ↦ Germ.ofFun (l:=(U:Filter I)) (x j))) :
    ∀ᶠ i in (U:Filter I), d.sat (fun j ↦ x j i) := by
  apply eventually_all.mpr; intro q
  have he : ((d.lhs q).up U).val _ = ((d.rhs q).up U).val _ ↔ d.same q := h q
  rw [Recipe.val_repr,Recipe.val_repr] at he
  by_cases hq : d.same q
  · exact (Germ.coe_eq.mp (he.mpr hq)).mono (fun i hh ↦ ⟨fun _ ↦ hq,fun _ ↦ hh⟩)
  · exact (Ultrafilter.eventually_not.mpr (fun h' ↦ hq (he.mp (Germ.coe_eq.mpr h')))).mono
      (fun i hh ↦ ⟨fun h' ↦ False.elim (hh h'), fun h' ↦ False.elim (hq h')⟩)

private theorem reps (U : Ultrafilter I) (x : σ→F U R) :
    ∃ f : σ→I→R, ∀ a, Germ.ofFun (l:=(U:Filter I)) (f a) = x a := by
  have h (a : σ) : ∃ f : I→R, Germ.ofFun (l:=(U:Filter I)) f = x a := Germ.inductionOn (x a) fun f ↦ ⟨f,rfl⟩
  exact Classical.axiomOfChoice h

private theorem realize_pair [Finite Q] (d : Tests (α⊕β) R Q) (U : Ultrafilter I)
    {a : α→F U R} {b : β→F U R} {g : α→I→R} {z : β→I→R}
    (hg : ∀ j, Germ.ofFun (l:=(U:Filter I)) (g j)=a j) (hz : ∀ j, Germ.ofFun (l:=(U:Filter I)) (z j)=b j)
    (he : (d.up U).sat (Sum.elim a b)) :
    ∀ᶠ i in (U:Filter I), d.sat (Sum.elim (fun j ↦ g j i) (fun j ↦ z j i)) := by
  let y := Sum.elim g z
  have eh : (fun j ↦ Germ.ofFun (l:=(U:Filter I)) (y j)) = Sum.elim a b := by
    funext j; cases j with
    | inl j => exact hg j
    | inr j => exact hz j
  apply (d.realize U y (eh ▸ he)).mono
  intro i hi
  have hh : (fun j ↦ y j i) = Sum.elim (fun j ↦ g j i) (fun j ↦ z j i) := by funext j; cases j <;> rfl
  exact hh ▸ hi

/-- Descend a finite true diagram from a twice-iterated ultrapower into two ordinary frames
with the same static parameters, preserving the values of all equality and inequality tests.
In particular this applies in complex germ fields to pointwise conjugation and all unit
identities. All designated moving coordinates are genuinely different in the two frames. -/
theorem frames_separating [Finite Q] [Finite γ] (d : Tests (α⊕β) R Q) (U : Ultrafilter I) (V : Ultrafilter J)
    (c : α→F U R) (x : β→F V (F U R))
    (h : ((d.up U).up V).sat (Sum.elim (fun a ↦ Germ.const (c a)) x))
    (tag : γ→Recipe (α⊕β) R) (moves : ∀ i a,
        (((tag i).up U).up V).val (Sum.elim (fun j ↦ Germ.const (c j)) x) ≠ Germ.const a) :
    ∃ (c₀ : α→R) (x₁ x₂ : β→R), d.sat (Sum.elim c₀ x₁) ∧ d.sat (Sum.elim c₀ x₂) ∧
      ∀ i, (tag i).val (Sum.elim c₀ x₁) ≠ (tag i).val (Sum.elim c₀ x₂) := by
  obtain ⟨v,hv⟩ := reps V x
  have good := (d.up U).realize_pair V (g:=fun j _ ↦ c j) (fun _ ↦ rfl) hv h
  obtain ⟨j,hj⟩ := good.exists
  let val (i : γ) (m : J) := ((tag i).up U).val (Sum.elim c (fun b ↦ v b m))
  have sep₀ (i : γ) (r : F U R) : Germ.ofFun (l:=(V:Filter J)) (val i) ≠ Germ.const r := by
    have he := ((tag i).up U).pair_repr V (g:=fun j _ ↦ c j) (fun _ ↦ rfl) hv
    exact he ▸ moves i r
  have avoid : ∀ᶠ l in (V:Filter J), ∀ i, val i j ≠ val i l := by
    apply eventually_all.mpr; intro i
    exact Ultrafilter.eventually_not.mpr (fun hh ↦ sep₀ i _ (Germ.coe_eq.mpr (Eventually.mono hh (fun _ ↦ Eq.symm))))
  obtain ⟨l,hl,hs⟩ := (good.and avoid).exists
  obtain ⟨g,hg⟩ := reps U c
  obtain ⟨v₁,h₁⟩ := reps U (fun b ↦ v b j); obtain ⟨v₂,h₂⟩ := reps U (fun b ↦ v b l)
  have sep : ∀ᶠ i in (U:Filter I), ∀ q,
      (tag q).val (Sum.elim (fun a ↦ g a i) (fun b ↦ v₁ b i)) ≠ (tag q).val (Sum.elim (fun a ↦ g a i) (fun b ↦ v₂ b i)) := by
    apply eventually_all.mpr; intro q
    exact Ultrafilter.eventually_not.mpr (fun hh ↦ hs q (((tag q).pair_repr U hg h₁).trans
      ((Germ.coe_eq.mpr hh).trans ((tag q).pair_repr U hg h₂).symm)))
  obtain ⟨i,⟨i₁,i₂⟩,im⟩ := (((d.realize_pair U hg h₁ hj).and (d.realize_pair U hg h₂ hl)).and sep).exists
  exact ⟨_,_,_,i₁,i₂,im⟩

/-- Descend a finite true diagram from a twice-iterated ultrapower into two ordinary frames
with the same static parameters, preserving the values of all equality and inequality tests.
In particular this applies in complex germ fields to pointwise conjugation and all unit
identities. All designated moving coordinates are genuinely different in the two frames. -/
theorem two_frames [Finite Q] [Finite γ] (d : Tests (α⊕β) R Q) (U : Ultrafilter I) (V : Ultrafilter J)
    (c : α→F U R) (x : β→F V (F U R))
    (h : ((d.up U).up V).sat (Sum.elim (fun a ↦ Germ.const (c a)) x))
    (tag : γ→β) (moves : ∀ i a, x (tag i) ≠ Germ.const a) :
    ∃ (c₀ : α→R) (x₁ x₂ : β→R), d.sat (Sum.elim c₀ x₁) ∧ d.sat (Sum.elim c₀ x₂) ∧
      ∀ i, x₁ (tag i) ≠ x₂ (tag i) :=
  d.frames_separating U V c x h (fun i ↦ .var (.inr (tag i))) moves

end Tests
end Erdos104.TwoFrames
