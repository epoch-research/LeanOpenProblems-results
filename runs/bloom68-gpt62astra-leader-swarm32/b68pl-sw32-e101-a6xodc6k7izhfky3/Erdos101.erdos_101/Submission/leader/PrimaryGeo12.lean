import Submission.Board12

/-! Simultaneous patch realization for the stationary primary field: all signs,
point identities and incidences on a finite set of occupied nodes are read in
ONE genuine finite planar cap. No assumption that the field itself embeds in
`ℝ` or that the projectively rescaled drawing is faithful is used. -/
namespace Erdos101.PrimaryGeo12
open Board12 ShearedWeb12 EuclideanGeometry

abbrev Poly (K : Type*) := MvPolynomial (Rank × K) ℚ
abbrev hot {A D K : Type*} (ω : World A D K) (x : Rank) := (ω x).1.2.1
abbrev sig {A D K : Type*} (ω : World A D K) (p : Poly K) := (ω 0).2 p

def coord {F : Type*} (p : F × F) (j : Fin 2) := if j=0 then p.1 else p.2
@[simp] lemma coord_fst {F : Type*} (p : F × F) : coord p 0 = p.1 := rfl
@[simp] lemma coord_snd {F : Type*} (p : F × F) : coord p 1 = p.2 := rfl

def valuation {K : Type*} {F : Type*} (ax : Fin 4 → Fin 2 → K) (v : Rank × K → F)
    (x : Rank) (i : Fin 4) : F × F := (v (x,ax i 0),v (x,ax i 1))

/-- Polynomial sign tests use 0 = zero, 1 = negative (2 = positive). -/
structure Agrees {K F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (t : Poly K → Fin 3) (v : Rank × K → F) : Prop where
  zero : ∀ p, t p=0 ↔ MvPolynomial.aeval v p=0
  neg : ∀ p, t p=1 ↔ MvPolynomial.aeval v p<0

/-- A finite chart's raw field signature at a root. `raw` needs only to
hold at active locations. `realizes` concerns all polys evaluated jointly. -/
structure Raw {A D K : Type*} (ax : Fin 4 → Fin 2 → K) (W : Web) (n : ℕ) (r : Torus n)
    (ω : World A D K) where
  v : Rank × K → ℝ
  realizes : Agrees (sig ω) v
  active : ∀ x, hot ω x=1 ↔ ∃ e : W.M, Location W n r x e
  raw : ∀ x (e : W.M), Location W n r x e → ∀ i, valuation ax v x i=W.label i e

/-- Exact finite sign realizer in a true patch. The same injection and the
same tuple of scalars realize **all** queries in `T` including those with
unoccupied raw indices. Fields `zero` and `neg` compare actual scalar values,
not just realizability of a sign formula in an auxiliary model. -/
structure Copy {K F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (ax : Fin 4 → Fin 2 → K) (v : Rank × K → F) (U : Finset Rank) (T : Finset (Poly K)) where
  W : Web
  node : ↥U ↪ ↥W.M
  u : Rank × K → ℝ
  site : ∀ x : U, ∀ i, valuation ax u x i = W.label i (node x)
  eqv : ∀ p ∈ T, MvPolynomial.aeval v p=0 ↔ MvPolynomial.aeval u p=0
  neg : ∀ p ∈ T, MvPolynomial.aeval v p<0 ↔ MvPolynomial.aeval u p<0

/-- `Admits` is the deterministic simultaneous realization property of a
signed primary model on the designated occupied set `H`. -/
def Admits {K F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (H : Set Rank) (ax : Fin 4 → Fin 2 → K) (v : Rank × K → F) : Prop :=
  ∀ (U : Finset Rank) (T : Finset (Poly K)), (∀ x∈U, x∈H) → Nonempty (Copy ax v U T)

private theorem cylinder_open {A D K : Type*} [TopologicalSpace A] (ω : World A D K)
    (U : Finset Rank) (T : Finset (Poly K)) : IsOpen {w : World A D K |
      (∀ x∈U, hot w x=hot ω x) ∧ (∀ p∈T, sig w p=sig ω p)} := by
  have h1 : IsClopen (⋂ x ∈ U, {w : World A D K | hot w x=hot ω x}) :=
    isClopen_biInter_finset fun x _ => (isClopen_discrete ({hot ω x}:Set (Fin 2))).preimage
      (show Continuous (fun w : World A D K => hot w x) by unfold hot; fun_prop)
  have h2 : IsClopen (⋂ p ∈ T, {w : World A D K | sig w p=sig ω p}) :=
    isClopen_biInter_finset fun p _ => (isClopen_discrete ({sig ω p}:Set (Fin 3))).preimage
      (show Continuous (fun w : World A D K => sig w p) by unfold sig; fun_prop)
  simpa only [Set.iInter_ofPred,Set.ofPred_and] using (h1.inter h2).isOpen

/-- Support of the limit law implies a *single* genuinely collared root
realizes any finite set of queries about the sample, arbitrarily late. This
is the only use of the safe-closed-tests conclusion of the limit extraction. -/
theorem occurs {A D K : Type*} [TopologicalSpace A] (n : ℕ → ℕ)
    (st : (j : ℕ) → Torus (n j) → World A D K) (ω : World A D K)
    (inner : ℕ → (j : ℕ) → Torus (n j) → Prop)
    (safe : ∀ F : Set (World A D K), IsClosed F →
      (∃ s N, ∀ j ≥ N, ∀ r, inner s j r → st j r ∈ F) → ω ∈ F)
    (U : Finset Rank) (T : Finset (Poly K)) (s N : ℕ) :
    ∃ j≥N, ∃ r, inner s j r ∧ (∀ x∈U, hot (st j r) x=hot ω x) ∧
      (∀ p∈T, sig (st j r) p=sig ω p) := by
  let V : Set (World A D K) := {w | (∀ x∈U, hot w x=hot ω x) ∧ (∀ p∈T, sig w p=sig ω p)}
  by_contra h
  have H : ω ∈ Vᶜ := safe Vᶜ (cylinder_open ω U T).isClosed_compl ⟨s,N,fun j hj r hr hv =>
    h ⟨j,hj,r,hr,hv⟩⟩
  exact H (show ω ∈ V by constructor <;> intros <;> rfl)

/-- Genuine finite planar cap realizations on every finite active diagram,
including all extra specified arithmetic sign tests, in the same world as
the rank-clock decoder. The finite charts need only ordinary collared
lifting, not a globally consistent nonperiodic choice of rank coordinates. -/
theorem admits {A D K F : Type*} [TopologicalSpace A] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (ax : Fin 4 → Fin 2 → K) (W : ℕ → Web) (n : ℕ → ℕ) (st : (j:ℕ) → Torus (n j) → World A D K)
    (raw : ∀ j r, Raw ax (W j) (n j) r (st j r))
    (ω : World A D K) (v : Rank × K → F) (hv : Agrees (sig ω) v)
    (inner : ℕ → (j:ℕ) → Torus (n j) → Prop)
    (lift : ∀ U : Finset Rank, ∃ s N, ∀ j≥N, ∀ r, inner s j r → Lifted (W j) (n j) r U)
    (safe : ∀ G : Set (World A D K), IsClosed G →
      (∃ s N, ∀ j≥N, ∀ r, inner s j r → st j r ∈ G) → ω ∈ G) :
    Admits {x | hot ω x=1} ax v := by
  classical
  intro U T hU
  obtain ⟨s,N,hL⟩ := lift U
  obtain ⟨j,hj,r,hr,hu,ht⟩ := occurs n st ω inner safe U T s N
  let L := raw j r
  have hl := hL j hj r hr
  have exists_node (x : U) : ∃ e : (W j).M, Location (W j) (n j) r x e :=
    (L.active x).mp ((hu x x.2).trans (hU x x.2))
  choose p hloc using exists_node
  have pinj : Function.Injective p := by
    intro x y h
    have hh := hl x x.2 y y.2 (p x) (p y) (hloc x) (hloc y)
    rw [h,sub_self,eq_comm,sub_eq_zero] at hh
    exact Subtype.ext hh.symm
  refine ⟨⟨W j,⟨p,pinj⟩,L.v,fun x i => L.raw x (p x) (hloc x) i,?_,?_⟩⟩
  · intro q h
    rw [←hv.zero,←L.realizes.zero,ht q h]
  · intro q h
    rw [←hv.neg,←L.realizes.neg,ht q h]

end Erdos101.PrimaryGeo12
