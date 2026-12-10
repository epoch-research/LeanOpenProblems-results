import FormalConjecturesUtil

/-! Two ordinary placements of a finite algebraic diagram. A twice-iterated ultrapower is
used solely as a germ quotient: the first specialization avoids all previous values of the
moving coordinates, and the second one realizes both frames at the same ordinary index.
There is no need for quantifier elimination, a real curve selection theorem or analytic arcs. -/

noncomputable section
namespace Erdos104.TwoFrames
open Filter Germ MvPolynomial
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {I J α β σ γ : Type*}

abbrev F (U : Ultrafilter I) (R : Type*) := Germ (U:Filter I) R

def const (U : Ultrafilter I) (R : Type*) [CommSemiring R] : R →+* F U R :=
  (Germ.coeRingHom (U:Filter I)).comp (Pi.constRingHom I R)

/-- A simultaneous finite diagram of polynomial zero and nonzero tests. -/
def Meets {Q : Type*} (p : Q → MvPolynomial σ S) (zero : Q→Prop) (f : S→+*R) (x : σ→R) : Prop :=
  ∀ q, eval₂Hom f x (p q)=0 ↔ zero q

theorem eval_repr (U : Ultrafilter I) (f : S→+*R) (x : σ→I→R) (p : MvPolynomial σ S) :
    eval₂Hom ((const U R).comp f) (fun j ↦ Germ.ofFun (l:=(U:Filter I)) (x j)) p =
      (Germ.ofFun (fun i ↦ eval₂Hom f (fun j ↦ x j i) p) : F U R) := by
  let g := RingHom.pi (fun i ↦ eval₂Hom f (fun j ↦ x j i))
  have h : eval₂Hom ((const U R).comp f) (fun j ↦ Germ.ofFun (l:=(U:Filter I)) (x j)) =
          (Germ.coeRingHom (U:Filter I)).comp g := by
    apply MvPolynomial.ringHom_ext
    · intro r; rw [eval₂Hom_C]
      apply Germ.coe_eq.mpr (.of_forall (fun i ↦ ?_))
      change f r = eval₂Hom f _ (C r); simp
    · intro j; rw [eval₂Hom_X']
      apply Germ.coe_eq.mpr (.of_forall (fun i ↦ ?_)); change x j i = eval₂Hom f _ (X j); simp
  exact DFunLike.congr_fun h p

/-- All finite tests can be read at once on an ultrafilter-large set of indices. -/
theorem meets_eventually (U : Ultrafilter I) (f : S→+*R) {Q : Type*} [Finite Q]
    {p : Q→MvPolynomial σ S} {zero : Q→Prop} (x : σ→I→R)
    (h : Meets p zero ((const U R).comp f) (fun j ↦ Germ.ofFun (l:=(U:Filter I)) (x j))) :
    ∀ᶠ i in (U:Filter I), Meets p zero f (fun j ↦ x j i) := by
  apply eventually_all.mpr; intro q
  have he := h q; rw [eval_repr] at he
  by_cases hz : zero q
  · exact (Germ.coe_eq.mp (he.mpr hz)).mono (fun i hh ↦ ⟨fun _ ↦ hz, fun _ ↦ hh⟩)
  · have hn := Ultrafilter.eventually_not.mpr (fun h' ↦ hz (he.mp (Germ.coe_eq.mpr h')))
    exact hn.mono (fun i hh ↦ ⟨fun h' ↦ False.elim (hh h'), fun h' ↦ False.elim (hz h')⟩)

omit [CommSemiring R] in
private theorem reps (U : Ultrafilter I) (x : α→F U R) :
    ∃ f : α→I→R, ∀ a, Germ.ofFun (l:=(U:Filter I)) (f a)=x a := by
  have h (a : α) : ∃ f : I→R, Germ.ofFun (l:=(U:Filter I)) f = x a := Germ.inductionOn (x a) fun f ↦ ⟨f,rfl⟩
  exact Classical.axiomOfChoice h

/-- First stage: keep the entire static tuple fixed, realize the diagram twice in the
smaller coefficient field, and separate every designated moving coordinate between frames. -/
theorem double_placement (V : Ultrafilter J) (f : S→+*R) {Q : Type*} [Finite Q]
    (p : Q→MvPolynomial (α⊕β) S) (zero : Q→Prop) (c : α→R) (x : β→F V R)
    (h : Meets p zero ((const V R).comp f) (Sum.elim (fun a ↦ const V R (c a)) x))
    [Finite γ] (tag : γ→β) (moves : ∀ i a, x (tag i)≠const V R a) :
    ∃ x₁ x₂ : β→R, Meets p zero f (Sum.elim c x₁) ∧ Meets p zero f (Sum.elim c x₂) ∧
      ∀ i, x₁ (tag i) ≠ x₂ (tag i) := by
  obtain ⟨g, hg⟩ := reps V x
  let y : α⊕β → J→R := Sum.elim (fun a _ ↦ c a) g
  have eq : (fun j ↦ Germ.ofFun (l:=(V:Filter J)) (y j)) = Sum.elim (fun a ↦ const V R (c a)) x := by
    funext j; cases j with
    | inl _ => rfl
    | inr b => exact hg b
  have he := meets_eventually V f y (eq ▸ h)
  obtain ⟨j,hj⟩ := he.exists
  have avoid : ∀ᶠ l in (V:Filter J), ∀ i, g (tag i) j ≠ g (tag i) l := by
    apply eventually_all.mpr; intro i
    exact Ultrafilter.eventually_not.mpr (fun hh ↦ moves i _ ((hg (tag i)).symm.trans (Germ.coe_eq.mpr (Eventually.mono hh (fun _ ↦ Eq.symm)))))
  obtain ⟨l,hl,ha⟩ := (he.and avoid).exists
  have ey (w : J) : (fun a ↦ y a w) = Sum.elim c (fun b ↦ g b w) := by funext b; cases b <;> rfl
  rw [ey] at hj hl
  exact ⟨_,_,hj,hl,ha⟩

/-- Joint ordinary realization from a twice-iterated ultrapower. The same ordinary tuple
`c₀` represents all shared parameters at both times. All guards are preserved literally, and
at each marked coordinate the two realized values differ. The final coefficient map can
fix an arbitrary prescribed base ring (for example `ℝ` or `ℂ`). -/
theorem two_frames (U : Ultrafilter I) (V : Ultrafilter J) (f : S→+*R) {Q : Type*} [Finite Q]
    (p : Q→MvPolynomial (α⊕β) S) (zero : Q→Prop) (c : α→F U R) (x : β→F V (F U R))
    (h : Meets p zero ((const V (F U R)).comp ((const U R).comp f))
        (Sum.elim (fun a ↦ const V (F U R) (c a)) x))
    [Finite γ] (tag : γ→β) (moves : ∀ i a, x (tag i) ≠ const V (F U R) a) :
    ∃ (c₀ : α→R) (x₁ x₂ : β→R), Meets p zero f (Sum.elim c₀ x₁) ∧
        Meets p zero f (Sum.elim c₀ x₂) ∧ ∀ i, x₁ (tag i) ≠ x₂ (tag i) := by
  obtain ⟨a,b,ha,hb,hab⟩ := double_placement V ((const U R).comp f) p zero c x h tag moves
  obtain ⟨g,hg⟩ := reps U c; obtain ⟨v,hv⟩ := reps U a; obtain ⟨w,hw⟩ := reps U b
  have transfer (z : β→F U R) (z' : β→I→R) (hz : ∀ j, Germ.ofFun (l:=(U:Filter I)) (z' j)=z j)
      (he : Meets p zero ((const U R).comp f) (Sum.elim c z)) :
      ∀ᶠ i in (U:Filter I), Meets p zero f (Sum.elim (fun j ↦ g j i) (fun j ↦ z' j i)) := by
    let y := Sum.elim g z'
    have eh : (fun j ↦ Germ.ofFun (l:=(U:Filter I)) (y j)) = Sum.elim c z := by
      funext j; cases j with
      | inl j => exact hg j
      | inr j => exact hz j
    apply (meets_eventually U f y (eh ▸ he)).mono
    intro i hi
    have hh : (fun j ↦ y j i) = Sum.elim (fun j ↦ g j i) (fun j ↦ z' j i) := by funext j; cases j <;> rfl
    exact hh ▸ hi
  have avoid : ∀ᶠ i in (U:Filter I), ∀ q, v (tag q) i ≠ w (tag q) i := by
    apply eventually_all.mpr; intro q
    exact Ultrafilter.eventually_not.mpr (fun h ↦ hab q ((hv _).symm.trans ((Germ.coe_eq.mpr h).trans (hw _))))
  obtain ⟨i,⟨h0,h1⟩,hs⟩ := (((transfer a v hv ha).and (transfer b w hw hb)).and avoid).exists
  exact ⟨_,_,_,h0,h1,hs⟩

end Erdos104.TwoFrames
