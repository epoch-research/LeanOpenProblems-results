import Submission.PolyGerm

/-! A generic polynomial family and a continuum-sized clean power in a single field. -/
namespace TurEx.Poly
open Filter MvPolynomial
noncomputable section

abbrev Vert (T : Seed) (ι : Type) := T.R ⊕ (ι × T.U)

def atCopy {T : Seed} {ι : Type} (j : ι) (v : T.V) : Vert T ι :=
  if h : T.root v = true then .inl ⟨v,h⟩ else .inr (j,⟨v, by simpa using h⟩)

def relabel {T : Seed} {ι κ : Type} (f : ι → κ) : Vert T ι → Vert T κ :=
  Sum.map id (Prod.map f id)

@[simp] lemma relabel_copy {T : Seed} {ι κ : Type} (f : ι → κ) (j : ι) (v : T.V) :
    relabel (T := T) f (atCopy j v) = atCopy (f j) v := by
  unfold atCopy; split <;> rfl

private abbrev Test (C : Type) := {p : MvPolynomial C Over2 // p ≠ 0}

private lemma finite_generic {C : Type} (s : Finset (Test C)) :
    ∃ c : C → Over2, ∀ p ∈ s, eval c p.val ≠ 0 := by
  classical
  let P := ∏ p ∈ s, p.val
  have hn : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦ p.2
  obtain ⟨c,hc⟩ : ∃ c : C → Over2, eval c P ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun c ↦ by simp [h])
  refine ⟨c, ?_⟩
  simpa only [P, map_prod, Finset.prod_ne_zero_iff] using hc

private def label (s : Finset ℝ) (r : ℝ) : Fin (s.card+1) :=
  if h : r ∈ s then ((Fintype.equivFinOfCardEq (Fintype.card_coe s)) ⟨r,h⟩).castSucc
  else Fin.last _

private lemma label_ne {s : Finset ℝ} {r q : ℝ} (hr : r ∈ s) (hq : q ∈ s) (hn : r ≠ q) :
    label s r ≠ label s q := by simp [label, hr, hq, hn]

private lemma relabel_sep {T : Seed} {I : Type} {l : Filter I} {n : I → ℕ}
    (f : (i : I) → ℝ → Fin (n i))
    (h : ∀ r q, r ≠ q → ∀ᶠ i in l, f i r ≠ f i q)
    {x y : Vert T ℝ} (hxy : x ≠ y) : ∀ᶠ i in l, relabel (f i) x ≠ relabel (f i) y := by
  rcases x with x | ⟨r,x⟩ <;> rcases y with y | ⟨q,y⟩
  · exact .of_forall fun _ he ↦ hxy (by simpa [relabel] using he)
  · exact .of_forall fun _ ↦ Sum.inl_ne_inr
  · exact .of_forall fun _ ↦ Sum.inr_ne_inl
  · by_cases hrq : r = q
    · subst q; exact .of_forall fun i he ↦ hxy (by simpa [relabel] using he)
    · filter_upwards [h r q hrq] with i hi; simp [relabel, hi]

/-- Compactness for just the equations, inequalities and coefficient tests used here.
Each index requests finitely many nonzero coefficient tests and finitely many copy labels. -/
theorem wide_model (T : Seed) {C : Type} (p : Family C T.b T.a)
    (all : ∀ t : ℕ, 0 < t → ∀ c : C → Over2, (T.power t).Occ (incGraph (specialize p c))) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra Over2 K) (c : C → K)
      (v : Vert T ℝ ↪ IncV K T.b T.a), AlgebraicIndependent Over2 c ∧ ∀ r e,
      (incGraph (specialize p c)).Adj (v (atCopy r (T.left e))) (v (atCopy r (T.right e))) := by
  classical
  let I := Finset (Test C ⊕ ℝ)
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop : Filter I)
  have mem (j : Test C ⊕ ℝ) : ∀ᶠ i in (u : Filter I), j ∈ i :=
    (eventually_finset_mem_atTop j).filter_mono hu
  let c (i : I) : C → Over2 := (finite_generic i.toLeft).choose
  let t (i : I) := i.toRight.card + 1
  choose emb hed using fun i : I ↦ all (t i) (Nat.succ_pos _) (c i)
  let g (x : Vert T ℝ) (i : I) := emb i (relabel (label i.toRight) x)
  choose v hv using fun x ↦ exists_vertex u (g x)
  have vinj : Function.Injective v := by
    intro x y he
    by_contra hn
    have hsep := relabel_sep (T := T) (l := (u : Filter I)) (n := t) (fun i ↦ label i.toRight)
      (fun r q hrq ↦ by
        filter_upwards [mem (.inr r), mem (.inr q)] with i hr hq
        exact label_ne (by simpa using hr) (by simpa using hq) hrq) hn
    obtain ⟨i,hi,hx,hy⟩ := (hsep.and ((hv x).and (hv y))).exists
    exact hi ((emb i).injective (hx.symm.trans (he ▸ hy)))
  refine ⟨GermK u, inferInstance, germAlgebra u, (fun j ↦ germ u (c · j)), ⟨v,vinj⟩, ?_, ?_⟩
  · apply algebraicIndependent_iff.mpr
    intro q hq
    by_contra hn
    let z : Test C := ⟨q,hn⟩
    rw [germ_eval] at hq
    obtain ⟨i,hi,he⟩ := ((mem (.inl z)).and (Germ.coe_eq.mp hq)).exists
    exact (finite_generic i.toLeft).choose_spec z (by simpa using hi) he
  · intro r e
    apply transfer_adj u p (fun j i ↦ c i j)
    filter_upwards [hv (atCopy r (T.left e)), hv (atCopy r (T.right e))] with i hl hr
    simp only [Function.Embedding.coeFn_mk] at *
    rw [hl,hr]
    simp only [g, relabel_copy]
    have he := hed i (label i.toRight r, e)
    simpa [Seed.power, pin, atCopy] using he
end
end TurEx.Poly
