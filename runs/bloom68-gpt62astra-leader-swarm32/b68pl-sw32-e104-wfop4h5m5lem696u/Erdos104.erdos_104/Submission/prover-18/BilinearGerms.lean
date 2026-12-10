import Submission.GermWitness

/-! Descend finite bilinear-supported arrangements from two successive germ fields to
one genuine complex frame. Distinct labels in the entire sites-and-centers roster remain
distinct and a single nonzero form on any prescribed pair retains both hits. -/

noncomputable section
namespace Erdos104.BilinearGerms
open Filter Germ TwoFrames ComplexConjugate

variable {I J : Type*} (U : Ultrafilter I) (V : Ultrafilter J)

abbrev E := F V (F U ℂ)

def bar : E U V → E U V := Germ.map (Germ.map (l:=(U:Filter I)) conj)

/-- Coefficients ordered `1,z,w,zw`. -/
def form {R : Type*} [CommSemiring R] (s : R→R) (c : Fin 4→R) (z : R) :=
  c 0+c 1*z+c 2*s z+c 3*z*s z

private theorem descend {σ R Q : Type*} [Finite Q] (d : Tests σ R Q) (x : σ→F U R)
    (H : (d.up U).sat x) : ∃ y : σ→R, d.sat y := by
  have reps (i : σ) : ∃ f : I→R, Germ.ofFun (l:=(U:Filter I)) f = x i :=
    Germ.inductionOn (x i) fun f ↦ ⟨f,rfl⟩
  choose f hf using reps
  have h := d.realize U f (funext hf ▸ H)
  obtain ⟨i,hi⟩ := h.exists
  exact ⟨_,hi⟩

inductive Query (D M : Type*)
  | cmp (a b : D)
  | coeff (i : Fin 4)
  | norm (r : Fin 3) (e : M)
  | curve (r : Fin 3) (e : M)
  deriving Fintype

private def value {L R M : Type*} [Field R] (a : Fin 3 → M → L) (q : M→L) (c : Fin 4→L)
    (D : Finset L) (s : R→R) (f : L→R) : Query D M → R
  | .cmp x y => f x-f y
  | .coeff i => f (c i)
  | .norm r e => (f (a r e)-f (q e))*(s (f (a r e))-s (f (q e)))-1
  | .curve r e => form s (f∘c) (f (a r e))

private abbrev expr (L : Type*) := Recipe L ℂ
private def addE {L : Type*} : expr L → expr L → expr L := .binary (·+·)
private def subE {L : Type*} : expr L → expr L → expr L := .binary (·-·)
private def mulE {L : Type*} : expr L → expr L → expr L := .binary (·*·)
private def conjE {L : Type*} : expr L → expr L := .unary conj

private def code {L M : Type*} (a : Fin 3→M→L) (q : M→L) (c : Fin 4→L) (D : Finset L) :
    Query D M → expr L
  | .cmp x y => subE (.var x) (.var y)
  | .coeff i => .var (c i)
  | .norm r e => let z := .var (a r e); let o := .var (q e)
                 subE (mulE (subE z o) (subE (conjE z) (conjE o))) (.literal 1)
  | .curve r e => let z := .var (a r e); let w := conjE z
                  addE (addE (addE (.var (c 0)) (mulE (.var (c 1)) z)) (mulE (.var (c 2)) w)) (mulE (mulE (.var (c 3)) z) w)

/-- A finite chart: retain all equalities of true slots simply by making the transfer
one function of the *value* of the slot, and also separate all distinct values in `D`.
No specialization is claimed on the field as a whole. -/
theorem frame {M : Type*} [Fintype M] (D : Finset (E U V))
    (a : Fin 3→M→E U V) (q : M→E U V) (c : Fin 4→E U V) :
    ∃ T : E U V→ℂ, Set.InjOn T D ∧ (∀ i, T (c i)=0 ↔ c i=0) ∧
      (∀ r e, (T (a r e)-T (q e))*(conj (T (a r e))-conj (T (q e)))=1 ↔
        (a r e-q e)*(bar U V (a r e)-bar U V (q e))=1) ∧
      (∀ r e, form conj (T∘c) (T (a r e))=0 ↔ form (bar U V) c (a r e)=0) := by
  let t : Tests (E U V) ℂ (Query D M) := ⟨code a q c D,fun _ ↦ .literal 0,
    fun k ↦ value a q c D (bar U V) id k=0⟩
  have hg : ((t.up U).up V).sat id := by rintro k; cases k <;> rfl
  obtain ⟨y,hy⟩ := descend V (t.up U) id hg
  obtain ⟨T,hT⟩ := descend U t y hy
  have sig' (k : Query D M) : value a q c D conj T k=0 ↔ value a q c D (bar U V) id k=0 := by
    have hk := hT k; cases k <;> exact hk
  refine ⟨T,?_,fun i ↦ sig' (.coeff i),?_,fun r e ↦ sig' (.curve r e)⟩
  · intro x hx y hy he
    exact sub_eq_zero.mp ((sig' (.cmp ⟨x,hx⟩ ⟨y,hy⟩)).mp (sub_eq_zero.mpr he))
  · intro r e
    exact sub_eq_zero.symm.trans ((sig' (.norm r e)).trans sub_eq_zero)

end Erdos104.BilinearGerms
