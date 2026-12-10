import Submission.Incidence

/-! Transport finite systems of incidence equations to an ultraproduct of fields. -/
namespace TurEx.Poly
noncomputable section
open Filter MvPolynomial

/-- Treat the parameters and the input variables of a polynomial on equal terms. -/
abbrev Family (C : Type) (b a : ℕ) := Fin a → MvPolynomial (C ⊕ XY b a) Over2

def specialize {C K : Type} [Field K] [Algebra Over2 K] {b a : ℕ}
    (p : Family C b a) (c : C → K) : Polys K b a := fun i ↦
  eval₂Hom (MvPolynomial.C.comp (algebraMap Over2 K))
    (Sum.elim (MvPolynomial.C ∘ c) MvPolynomial.X) (p i)

theorem eval_specialize {C K : Type} [Field K] [Algebra Over2 K] {b a : ℕ}
    (p : Family C b a) (c : C → K) (i : Fin a) (x : XY b a → K) :
    eval x (specialize p c i) = aeval (Sum.elim c x) (p i) := by
  unfold specialize
  rw [MvPolynomial.map_eval₂Hom, aeval_eq_eval₂Hom]
  congr 2
  · ext; simp
  · funext z; cases z <;> simp

variable {I : Type} (u : Ultrafilter I)
abbrev GermK := Germ (u : Filter I) Over2

instance germAlgebra : Algebra Over2 (GermK u) :=
  ((Germ.coeRingHom (u : Filter I)).comp (Pi.constRingHom I Over2)).toAlgebra

abbrev germ (g : I → Over2) : GermK u := Germ.ofFun g

lemma germ_eval {σ : Type} (g : σ → I → Over2) (p : MvPolynomial σ Over2) :
    aeval (fun j ↦ germ u (g j)) p = germ u (fun i ↦ eval (fun j ↦ g j i) p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp only [aeval_C, eval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p j hp => simp only [map_mul, hp, aeval_X, eval_X]; rfl

private lemma exists_rep (x : GermK u) : ∃ f : I → Over2, germ u f = x := Quot.exists_rep x
private def rep (x : GermK u) : I → Over2 := (exists_rep u x).choose
@[simp] private lemma germ_rep (x : GermK u) : germ u (rep u x) = x := (exists_rep u x).choose_spec

private lemma rep_germ (x : I → Over2) : rep u (germ u x) =ᶠ[(u : Filter I)] x :=
  Germ.coe_eq.mp (germ_rep u _)

/-- A representative of a vertex, including its side. -/
def repV {b a : ℕ} : IncV (GermK u) b a → I → IncV Over2 b a
  | .inl x, i => .inl (fun j ↦ rep u (x j) i)
  | .inr (z,w), i => .inr ((fun j ↦ rep u (z j) i), (fun j ↦ rep u (w j) i))

lemma exists_vertex {b a : ℕ} (g : I → IncV Over2 b a) :
    ∃ x : IncV (GermK u) b a, repV u x =ᶠ[(u : Filter I)] g := by
  classical
  let l : I → Fin b → Over2 := fun i ↦ (g i).elim id (fun _ ↦ 0)
  let r : I → (Fin (b-a) → Over2) × (Fin a → Over2) := fun i ↦ (g i).elim (fun _ ↦ 0) id
  rcases u.em (fun i ↦ (g i).isLeft = true) with h | h
  · refine ⟨.inl (fun j ↦ germ u (l · j)), ?_⟩
    have he := Filter.eventually_all.mpr (fun j ↦ rep_germ u (l · j))
    filter_upwards [h, he] with i hi he
    change Sum.inl _ = _
    rw [show (fun j ↦ rep u (germ u (l · j)) i) = l i from funext he]
    dsimp [l]; cases hgi : g i <;> simp_all
  · refine ⟨.inr ((fun j ↦ germ u (fun i ↦ (r i).1 j)),
                    (fun j ↦ germ u (fun i ↦ (r i).2 j))), ?_⟩
    have hz := Filter.eventually_all.mpr (fun j ↦ rep_germ u (fun i ↦ (r i).1 j))
    have hw := Filter.eventually_all.mpr (fun j ↦ rep_germ u (fun i ↦ (r i).2 j))
    filter_upwards [h, hz, hw] with i hi hz hw
    change Sum.inr (_,_) = _
    rw [show (fun j ↦ rep u (germ u (fun i ↦ (r i).1 j)) i) = (r i).1 from funext hz,
        show (fun j ↦ rep u (germ u (fun i ↦ (r i).2 j)) i) = (r i).2 from funext hw]
    dsimp [r]; cases hgi : g i <;> simp_all

private lemma transfer_cross {C : Type} {b a : ℕ} (p : Family C b a) (c : C → I → Over2)
    (x : Fin b → GermK u) (z : Fin (b-a) → GermK u) (w : Fin a → GermK u)
    (h : ∀ᶠ i in (u : Filter I), (incGraph (specialize p (c · i))).Adj
      (repV u (.inl x) i) (repV u (.inr (z,w)) i)) :
    (incGraph (specialize p (fun j ↦ germ u (c j)))).Adj (.inl x) (.inr (z,w)) := by
  intro k
  rw [eval_specialize]
  let g := Sum.elim c (Sum.elim (rep u ∘ x) (rep u ∘ z))
  have hg : Sum.elim (fun j ↦ germ u (c j)) (Sum.elim x z) = (fun j ↦ germ u (g j)) := by
    funext j; rcases j with _ | (_ | _) <;> simp [g]
  rw [hg, germ_eval, ← germ_rep u (w k)]
  apply Germ.coe_eq.mpr
  filter_upwards [h] with i hi
  have hi' := hi k
  rw [eval_specialize] at hi'
  rw [MvPolynomial.aeval_eq_eval] at hi'
  convert hi' using 3
  funext j; rcases j with _ | (_ | _) <;> rfl

lemma transfer_adj {C : Type} {b a : ℕ} (p : Family C b a) (c : C → I → Over2)
    (x y : IncV (GermK u) b a) (h : ∀ᶠ i in (u : Filter I),
      (incGraph (specialize p (c · i))).Adj (repV u x i) (repV u y i)) :
    (incGraph (specialize p (fun j ↦ germ u (c j)))).Adj x y := by
  rcases x with x | ⟨z,w⟩ <;> rcases y with y | ⟨z',w'⟩
  · exact h.exists.choose_spec.elim
  · exact transfer_cross u p c x z' w' h
  · exact (transfer_cross u p c y z w (h.mono fun _ hi ↦ hi.symm)).symm
  · exact h.exists.choose_spec.elim
end
end TurEx.Poly
