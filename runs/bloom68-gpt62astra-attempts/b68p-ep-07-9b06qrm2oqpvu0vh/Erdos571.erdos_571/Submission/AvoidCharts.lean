import Submission.Power

/-! Incidence matrices for a sample of copies disjoint off the roots.
Rows record an edge of the sample and a polynomial test; the tests use
independent coefficient blocks. Orientations order inputs left before right.
-/

namespace Power571.Avoid
open Function MvPolynomial AlgebraicLower571 BicliqueLower571
open scoped Matrix Sym2

abbrev Edge (b w : ℕ) := Fin w × Fin b
abbrev Slot (r a b w : ℕ) := PowerV r a w × Fin b
abbrev Row (a b w : ℕ) := Edge b w × Fin a

variable {r a b w d : ℕ}

private lemma copy_index_eq {j k : Fin w} {x y : BaseV r a}
    (hx : x.isRight) (h : liftV j x = liftV k y) : j = k := by
  cases x with
  | inl _ => cases hx
  | inr _ =>
    cases y with
    | inl _ => cases h
    | inr _ => exact congrArg Prod.fst (Sum.inr.inj h)

/-- A nonroot end recovers the copy index; within that copy `uniqueEdge`
recovers the edge index. This is injectivity for *unordered* edges. -/
private lemma edge_injective (P : Pattern r a b) : Injective fun e : Edge b w =>
    s(liftV e.1 (P.u e.2), liftV e.1 (P.v e.2)) := by
  rintro ⟨j,i⟩ ⟨k,l⟩ h
  have hj : j = k := by
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      rcases P.nonroot i with hu | hv
    · exact copy_index_eq hu h₁
    · exact copy_index_eq hv h₂
    · exact copy_index_eq hu h₁
    · exact copy_index_eq hv h₂
  subst k
  exact Prod.ext rfl (P.uniqueEdge (Sym2.map.injective (liftV_inj j) h))

private def orient {T : Type} : Bool → T → T → T × T
  | false, x, y => (x,y)
  | true, x, y => (y,x)

private def ends (P : Pattern r a b) (o : Edge b w → Bool) (e : Edge b w) :=
  orient (o e) (liftV e.1 (P.u e.2)) (liftV e.1 (P.v e.2))

private lemma ends_injective (P : Pattern r a b) (o : Edge b w → Bool) :
    Injective (ends P o) := by
  have he (e : Edge b w) : s((ends P o e).1, (ends P o e).2) =
      s(liftV e.1 (P.u e.2), liftV e.1 (P.v e.2)) := by
    unfold ends
    cases o e with
    | false => rfl
    | true => exact Sym2.eq_swap
  intro e e' h
  apply edge_injective P
  exact (he e).symm.trans ((congrArg (fun p : PowerV r a w × PowerV r a w => s(p.1,p.2)) h).trans (he e'))

private def point {A : Type} (P : Pattern r a b) (o : Edge b w → Bool)
    (u : Slot r a b w → A) (e : Edge b w) : XVar b → A :=
  Sum.elim (fun k => u ((ends P o e).1,k)) (fun k => u ((ends P o e).2,k))

/-- Block diagonal in the test index, with the same monomial evaluations in each block. -/
private noncomputable def blocks {A : Type} [CommRing A] (d : ℕ)
    (x : Edge b w → XVar b → A) : Matrix (Row a b w) (CoeffIdx a b d) A :=
  Matrix.of fun p q => if p.2 = q.1 then monValue q.2 (x p.1) else 0

/-- The chart matrix before evaluation of its scalar vertex slots. -/
noncomputable def chart (P : Pattern r a b) (d : ℕ) (o : Edge b w → Bool) :
    Matrix (Row a b w) (CoeffIdx a b d) (MvPolynomial (Slot r a b w) (ZMod 2)) :=
  blocks d (point P o X)

private lemma map_blocks {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (x : Edge b w → XVar b → A) :
    ((blocks (a := a) d x).map f) = blocks d (fun e => f ∘ x e) := by
  ext p q
  by_cases h : p.2 = q.1 <;> simp [blocks, h, map_monValue]

private lemma eval_chart {K : Type} [Field K] [Algebra (ZMod 2) K] (P : Pattern r a b)
    (o : Edge b w → Bool) (u : Slot r a b w → K) :
    (chart P d o).map (aeval u) = blocks d (point P o u) := by
  let f := (aeval u : MvPolynomial _ (ZMod 2) →ₐ[ZMod 2] K).toRingHom
  change (blocks d _).map f = _
  rw [map_blocks]
  congr 1
  funext e k
  cases k <;> simp [f, point]

private lemma blocks_mulVec {K : Type} [Field K] (x : Edge b w → XVar b → K)
    (c : CoeffIdx a b d → K) (p : Row a b w) :
    (blocks d x *ᵥ c) p = ∑ m, monValue m (x p.1) * c (p.2,m) := by
  classical
  change ∑ q, (if p.2 = q.1 then monValue q.2 (x p.1) else 0) * c q = _
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.2]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private lemma blocks_surjective {K : Type} [Field K] (x : Edge b w → XVar b → K)
    (hx : Injective x) (hd : Fintype.card (Edge b w) - 1 ≤ d) :
    Surjective (blocks (a := a) d x).mulVec := by
  intro y
  choose c hc using fun i : Fin a => interpolate_list x hx hd (fun e => y (e,i))
  refine ⟨fun q => c q.1 q.2, ?_⟩
  funext p
  rw [blocks_mulVec]
  exact hc p.2 p.1

/-- Forget the tag but retain the whole vector. -/
abbrev label {T : Type} : T ⊕ T → T := Sum.elim id id

def coords {K : Type} (F : PowerV r a w → (Fin b → K) ⊕ (Fin b → K))
    (p : Slot r a b w) : K := label (F p.1) p.2

private lemma orient_adj {T U : Type} {E : T → T → Prop} (F : U → T ⊕ T) (x y : U)
    (h : (host E).Adj (F x) (F y)) :
    let p := orient (F x).isRight x y
    F p.1 = Sum.inl (label (F p.1)) ∧ F p.2 = Sum.inr (label (F p.2)) ∧
      E (label (F p.1)) (label (F p.2)) := by
  cases hx : F x <;> cases hy : F y <;> simp_all [orient, host, label]

/-- Every injective, edge-preserving labeling of this sample realizes a
full-row-rank chart in whose kernel the host coefficients lie. Equal vectors
on *opposite* sides cause no issue: an ordered input recovers both tagged ends. -/
theorem sample_incidence {K : Type} [Field K] [Algebra (ZMod 2) K] (P : Pattern r a b)
    (c : CoeffIdx a b d → K) (F : PowerV r a w → (Fin b → K) ⊕ (Fin b → K))
    (hF : Injective F) (hadj : ∀ e : Edge b w,
      (host (tests c)).Adj (F (liftV e.1 (P.u e.2))) (F (liftV e.1 (P.v e.2))))
    (hd : Fintype.card (Edge b w) - 1 ≤ d) :
    ∃ o : Edge b w → Bool, Surjective (((chart P d o).map (aeval (coords F))).mulVec) ∧
      (chart P d o).map (aeval (coords F)) *ᵥ c = 0 := by
  let o (e : Edge b w) := (F (liftV e.1 (P.u e.2))).isRight
  have h (e : Edge b w) :
      F (ends P o e).1 = Sum.inl (label (F (ends P o e).1)) ∧
      F (ends P o e).2 = Sum.inr (label (F (ends P o e).2)) ∧
      tests c (label (F (ends P o e).1)) (label (F (ends P o e).2)) :=
    orient_adj F _ _ (hadj e)
  refine ⟨o, ?_⟩
  rw [eval_chart]
  constructor
  · apply blocks_surjective _ _ hd
    intro e e' he
    apply ends_injective P o
    apply Prod.ext
    · have hl : label (F (ends P o e).1) = label (F (ends P o e').1) :=
        funext fun k => congrFun he (.inl k)
      exact hF ((h e).1.trans ((congrArg Sum.inl hl).trans (h e').1.symm))
    · have hr : label (F (ends P o e).2) = label (F (ends P o e').2) :=
        funext fun k => congrFun he (.inr k)
      exact hF ((h e).2.1.trans ((congrArg Sum.inr hr).trans (h e').2.1.symm))
  · funext p
    rw [blocks_mulVec]
    exact (h p.1).2.2 p.2

end Power571.Avoid
