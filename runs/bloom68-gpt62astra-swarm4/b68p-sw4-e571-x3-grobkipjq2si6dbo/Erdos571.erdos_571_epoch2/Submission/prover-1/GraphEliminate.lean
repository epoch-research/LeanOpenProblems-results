import Submission.Eliminate
import Submission.Incidence

/-! Algebraic dependence of the coefficients and marked vertices of a graph copy. -/

namespace Erdos571

open SimpleGraph MvPolynomial
open scoped BigOperators

variable {a d : ℕ} {K : Type}

abbrev HostV (a d : ℕ) (K : Type) := IncidenceVertex (Fin (a+d)) (Fin a) (Fin d) K

/-- Forget the bipartition bit, retaining all `a+d` field coordinates. -/
def vertexCoords : HostV a d K → Fin (a+d) → K
  | .inl x => x
  | .inr (y,z) => Fin.append y z

/-- Remember the bipartition bit in an extra field coordinate. -/
def taggedCoords [Field K] (v : HostV a d K) : Fin (a+d+1) → K :=
  Fin.cons (if v.isRight then 1 else 0) (vertexCoords v)

private theorem appendPair_inj {m n : ℕ} : Function.Injective
    (fun yz : (Fin m → K) × (Fin n → K) => Fin.append yz.1 yz.2) := by
  intro ⟨y,z⟩ ⟨y',z'⟩ h
  exact Prod.ext (funext fun i => by simpa only [Fin.append_left] using congrFun h (Fin.castAdd n i))
    (funext fun j => by simpa only [Fin.append_right] using congrFun h (Fin.natAdd m j))

theorem taggedCoords_injective [Field K] : Function.Injective (taggedCoords (K := K) (a := a) (d := d)) := by
  intro u v huv
  have ht := congrFun huv 0
  have hc : vertexCoords u = vertexCoords v := funext fun i => by simpa [taggedCoords] using congrFun huv i.succ
  cases u with
  | inl x => cases v with
    | inl x' => exact congrArg Sum.inl hc
    | inr yz => simp [taggedCoords] at ht
  | inr yz => cases v with
    | inl _ => simp [taggedCoords] at ht
    | inr yz' => exact congrArg Sum.inr (appendPair_inj hc)

variable {k₀ : Type} [Field k₀] [Fintype k₀] {s e : ℕ} {V : Type}

noncomputable def interpolatingHost {K : Type} [Field K] [Algebra k₀ K]
    (c : CoeffIndex k₀ a e → K) (d : ℕ) : SimpleGraph (HostV a d K) :=
  incidenceHost (fun x z => chartPoly c (Fin.append x z))

private theorem oriented_ends {P : (Fin (a+d) → K) → (Fin d → K) → Fin a → K}
    {G : SimpleGraph V} (f : G.Copy (incidenceHost P)) (ed : G.edgeSet) :
    ∃ (u v : V) (x : Fin (a+d) → K) (t : (Fin a → K) × (Fin d → K)),
      G.Adj u v ∧ s(u,v) = ed.val ∧ f u = .inl x ∧ f v = .inr t := by
  have split (z : HostV a d K) : (∃ x, z = .inl x) ∨ (∃ t, z = .inr t) := by
    cases z <;> simp
  obtain ⟨E,hE⟩ := ed
  induction E using Sym2.inductionOn with
  | _ u v =>
    have h := f.toHom.map_adj (show G.Adj u v from hE)
    change (incidenceHost P).Adj (f u) (f v) at h
    obtain ⟨x,hx⟩ | ⟨z,hz⟩ := split (f u)
    · obtain ⟨x',hx'⟩ | ⟨z',hz'⟩ := split (f v)
      · simp [hx,hx'] at h
      · exact ⟨u,v,x,z',hE,rfl,hx,hz'⟩
    · obtain ⟨x',hx'⟩ | ⟨z',hz'⟩ := split (f v)
      · exact ⟨v,u,x',z,(show G.Adj u v from hE).symm,Sym2.eq_swap,hx',hz⟩
      · simp [hz,hz'] at h

/-- The polynomial relation is independent of the extension field and vertex assignment.
Taking a finite product removes any need for a canonical orientation of template edges. -/
theorem exists_graph_interpolation_relation [Fintype V] (G : SimpleGraph V)
    (ed : Fin e ↪ G.edgeSet) (mark : Fin s → V) (j : Fin (a+d+1))
    (hbase : (a+d+d)*(e*e) < Fintype.card k₀) (hsmall : Fintype.card V*(a+d)+1 < a*e+s) :
    ∃ Ψ : MvPolynomial (CoeffIndex k₀ a e ⊕ Fin s) k₀, Ψ ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k₀ K] (c : CoeffIndex k₀ a e → K)
        (f : G.Copy (interpolatingHost c d)),
        aeval (Sum.elim c (fun q => taggedCoords (f (mark q)) j)) Ψ = 0 := by
  classical
  let V' := V × Fin (a+d)
  let Ch := (Fin e → V) × (Fin e → V) × (Fin s → Bool)
  let inputs (u v : V) := Fin.append (fun i : Fin (a+d) => (u,i)) (fun z : Fin d => (v, Fin.natAdd a z))
  let yvar (v : V) (i : Fin a) : MvPolynomial V' k₀ := X (v, Fin.castAdd d i)
  let wvar (b : Bool) (v : V) : MvPolynomial V' k₀ := Fin.cons (α := fun _ => MvPolynomial V' k₀) (if b then 1 else 0)
      (fun i : Fin (a+d) => X (v,i)) j
  let Xs (ch : Ch) (t : Fin e) (i : Fin (a+d+d)) : MvPolynomial V' k₀ := X (inputs (ch.1 t) (ch.2.1 t) i)
  let Ys (ch : Ch) (t : Fin e) (i : Fin a) := yvar (ch.2.1 t) i
  let Ws (ch : Ch) (q : Fin s) := wvar (ch.2.2 q) (mark q)
  have hDim : Fintype.card V' + 1 < a*e+s := by simpa [V'] using hsmall
  choose P hPn hP using fun ch : Ch =>
    exists_interpolation_relation (Xs ch) (Ys ch) (Ws ch) hbase hDim
  refine ⟨∏ ch, P ch, Finset.prod_ne_zero_iff.mpr (fun ch _ => hPn ch), ?_⟩
  intro K _ _ c f
  choose l r L R hadj hedge hL hR using fun t => oriented_ends f (ed t)
  have hL' (t : Fin e) : f (l t) = Sum.inl (L t) := hL t
  have hR' (t : Fin e) : f (r t) = Sum.inr (R t) := hR t
  let b (q : Fin s) : Bool := (f (mark q)).isRight
  let ch : Ch := (l,r,b)
  let v : V' → K := fun x => vertexCoords (f x.1) x.2
  have hXs (t : Fin e) : (fun i => aeval v (Xs ch t i)) = Fin.append (L t) (R t).2 := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun z => ?_) i
    · simp only [Xs,ch,inputs,Fin.append_left,aeval_X]
      simp [v,hL',vertexCoords]
    · simp only [Xs,ch,inputs,Fin.append_right,aeval_X]
      simp [v,hR',vertexCoords]
  have hYs (t : Fin e) (i : Fin a) : aeval v (Ys ch t i) = chartPoly c (Fin.append (L t) (R t).2) i := by
    have h := f.toHom.map_adj (hadj t)
    change (interpolatingHost c d).Adj (f (l t)) (f (r t)) at h
    rw [hL',hR'] at h
    change (R t).1 = chartPoly c (Fin.append (L t) (R t).2) at h
    simpa [Ys,ch,yvar,v,hR',vertexCoords] using congrFun h i
  have hWs (q : Fin s) : aeval v (Ws ch q) = taggedCoords (f (mark q)) j := by
    dsimp [Ws,wvar,ch,b,taggedCoords]
    cases j using Fin.cases with
    | zero => simp [apply_ite]
    | succ i => simp [v]
  have hinput (t : Fin e) : incidenceCopy_edgeInputs f (ed t) = (L t, (R t).2) := by
    convert incidenceCopy_edgeInputs_apply f (hadj t) (hL t) (hR t) using 2
    exact Subtype.ext (hedge t).symm
  have hi : Function.Injective (fun t i => aeval v (Xs ch t i)) := by
    intro t t' h
    have h' := @appendPair_inj K (a+d) d (L t,(R t).2) (L t',(R t').2)
        ((hXs t).symm.trans (h.trans (hXs t')))
    apply ed.injective
    apply (incidenceCopy_edgeInputs f).injective
    exact (hinput t).trans (h'.trans (hinput t').symm)
  have hz := hP ch K v c hi (fun t i => by rw [hXs]; exact hYs t i)
  simp only [hWs] at hz
  rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ ch) hz]

end Erdos571
