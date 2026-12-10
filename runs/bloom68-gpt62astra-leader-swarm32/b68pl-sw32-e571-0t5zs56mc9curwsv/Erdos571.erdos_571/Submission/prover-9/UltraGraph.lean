import Submission.Ultra
import Submission.LowerFuncGraph

/-! Products of function graphs agree with the function graph of an induced ultraproduct operator. -/

open Filter Set Function SimpleGraph

namespace Erdos571.Ultra

noncomputable section
variable {B Z W : Type} [Finite B] [Finite Z] [Finite W]

abbrev Vertex (K B Z W : Type) := (B → K) ⊕ ((Z → K) × (W → K))
abbrev Op (K B Z W : Type) := (B → K) → (Z → K) → W → K

variable (K : ℕ → Type) [∀ i, Field (K i)]

/-- Semantic representative. -/
def rep (x : FieldProd K) : (i : ℕ) → K i := (mk_surjective K x).choose

@[simp] lemma mk_rep (x : FieldProd K) : mk K (rep K x) = x := (mk_surjective K x).choose_spec

/-- Coordinatewise ultraproduct of a sequence of vectors. -/
def vecMk {T : Type} (x : (i : ℕ) → T → K i) : T → FieldProd K := fun t ↦ mk K (fun i ↦ x i t)

def vecRep {T : Type} (x : T → FieldProd K) (i : ℕ) : T → K i := fun t ↦ rep K (x t) i

@[simp] lemma vecMk_rep {T : Type} (x : T → FieldProd K) : vecMk K (vecRep K x) = x := by
  funext t
  exact mk_rep _ _

@[simp] lemma vecMk_eq_vecMk {T : Type} [Finite T] {x y : (i : ℕ) → T → K i} :
    vecMk K x = vecMk K y ↔ ∀ᶠ i in (U : Filter ℕ), x i = y i := by
  simp only [vecMk, funext_iff, mk_eq_mk, eventually_all]

lemma vecRep_spec {T : Type} [Finite T] (x : (i : ℕ) → T → K i) :
    ∀ᶠ i in (U : Filter ℕ), vecRep K (vecMk K x) i = x i :=
  (vecMk_eq_vecMk _).1 (vecMk_rep _ _)

/-- Representative of a vertex, with the same tag across all indices. -/
def vRep : Vertex (FieldProd K) B Z W → (i : ℕ) → Vertex (K i) B Z W
  | .inl x, i => .inl (vecRep K x i)
  | .inr (z,w), i => .inr (vecRep K z i, vecRep K w i)

lemma exists_vRep (u : (i : ℕ) → Vertex (K i) B Z W) :
    ∃ v, ∀ᶠ i in (U : Filter ℕ), vRep K v i = u i := by
  classical
  rcases U.em (fun i ↦ (u i).isLeft = true) with hl | hr
  · let x (i : ℕ) : B → K i := (u i).elim id (fun _ ↦ 0)
    refine ⟨.inl (vecMk K x), ?_⟩
    filter_upwards [hl, vecRep_spec K x] with i hi h
    change Sum.inl (vecRep K (vecMk K x) i) = _
    rw [h]
    simp only [x]
    cases hu : u i <;> simp_all
  · let z (i : ℕ) : Z → K i := (u i).elim (fun _ ↦ 0) Prod.fst
    let w (i : ℕ) : W → K i := (u i).elim (fun _ ↦ 0) Prod.snd
    refine ⟨.inr (vecMk K z,vecMk K w), ?_⟩
    filter_upwards [hr, vecRep_spec K z, vecRep_spec K w] with i hi hz hw
    change Sum.inr (vecRep K (vecMk K z) i,vecRep K (vecMk K w) i) = _
    rw [hz,hw]
    simp only [z,w]
    cases hu : u i <;> simp_all

def vMk (u : (i : ℕ) → Vertex (K i) B Z W) : Vertex (FieldProd K) B Z W := (exists_vRep K u).choose

lemma vMk_spec (u : (i : ℕ) → Vertex (K i) B Z W) :
    ∀ᶠ i in (U : Filter ℕ), vRep K (vMk K u) i = u i := (exists_vRep K u).choose_spec

lemma vMk_ne_of {u v : (i : ℕ) → Vertex (K i) B Z W}
    (h : ∀ᶠ i in (U : Filter ℕ), u i ≠ v i) : vMk K u ≠ vMk K v := by
  intro e
  obtain ⟨i,h₁,h₂,h₃⟩ := (h.and ((vMk_spec K u).and (vMk_spec K v))).exists
  exact h₁ (h₂.symm.trans ((congr_fun (congr_arg (vRep K) e) i).trans h₃))

/-- Finite sums of monomials in finitely many coefficients induce a well-defined
operation on the ultraproduct fields, satisfying this compatibility property. -/
def Compatible (f : ∀ i, Op (K i) B Z W) (F : Op (FieldProd K) B Z W) : Prop :=
  ∀ x z, F (vecMk K x) (vecMk K z) = vecMk K (fun i ↦ f i (x i) (z i))

lemma vMk_adj_of {f : ∀ i, Op (K i) B Z W} {F : Op (FieldProd K) B Z W} (hf : Compatible K f F)
    {u v : (i : ℕ) → Vertex (K i) B Z W}
    (h : ∀ᶠ i in (U : Filter ℕ), (funcGraph (f i)).Adj (u i) (v i)) :
    (funcGraph F).Adj (vMk K u) (vMk K v) := by
  have H : ∀ᶠ i in (U : Filter ℕ), (funcGraph (f i)).Adj (vRep K (vMk K u) i) (vRep K (vMk K v) i) := by
    filter_upwards [vMk_spec K u, vMk_spec K v, h] with i hu hv hi
    rwa [hu,hv]
  have hs {x : B → FieldProd K} {z : Z → FieldProd K} {w : W → FieldProd K}
      (hh : ∀ᶠ i in (U : Filter ℕ), f i (vecRep K x i) (vecRep K z i) = vecRep K w i) : F x z = w := by
    simpa using (hf (vecRep K x) (vecRep K z)).trans ((vecMk_eq_vecMk K).2 hh)
  generalize hu : vMk K u = u' at H ⊢
  generalize hv : vMk K v = v' at H ⊢
  cases u' with
  | inl x => cases v' with
    | inl y => exact H.exists.elim fun i hi ↦ hi.elim
    | inr q => exact hs H
  | inr q => cases v' with
    | inl x => exact hs H
    | inr r => exact H.exists.elim fun i hi ↦ hi.elim

/-- Lifting a family of finite embeddings of approximating domains gives an
embedding of the limiting graph, provided distinctness and adjacency hold eventually. -/
def copyOfEventually {A : Type} (T : SimpleGraph A) {f : ∀ i, Op (K i) B Z W}
    {F : Op (FieldProd K) B Z W} (hf : Compatible K f F)
    (g : ∀ _a : A, (i : ℕ) → Vertex (K i) B Z W)
    (h_ne : ∀ a a' : A, a ≠ a' → ∀ᶠ i in (U : Filter ℕ), g a i ≠ g a' i)
    (h_adj : ∀ a a' : A, T.Adj a a' → ∀ᶠ i in (U : Filter ℕ), (funcGraph (f i)).Adj (g a i) (g a' i)) :
    T.Copy (funcGraph F) where
  toHom := { toFun := fun a ↦ vMk K (g a), map_rel' := fun {a a'} h ↦ vMk_adj_of _ hf (h_adj a a' h) }
  injective' a a' h := by_contra fun n ↦ vMk_ne_of _ (h_ne a a' n) h
end

end Erdos571.Ultra

namespace Erdos571.Ultra
open Filter Function SimpleGraph
noncomputable section
variable {R I B Z W : Type} [Finite B] [Finite Z] [Finite W]

/-- Reindex the nonroots of a blowup. -/
abbrev relabel {J J' : Type} (f : J → J') : R ⊕ J × I → R ⊕ J' × I := Sum.map id (Prod.map f id)

lemma relabel_pre_eventually_ne {u v : R ⊕ Cantor × I} (h : u ≠ v) :
    ∀ᶠ i in (U : Filter ℕ), relabel (pre i) u ≠ relabel (pre i) v := by
  cases u with
  | inl r => cases v <;> simpa using h
  | inr q =>
    cases v with
    | inl => simp
    | inr p =>
      by_cases hqp : q.2 = p.2
      · have hj : q.1 ≠ p.1 := fun e ↦ h (congrArg Sum.inr (Prod.ext e hqp))
        exact (pre_ne hj).mono fun i hi he ↦ hi (congrArg Prod.fst (Sum.inr.inj he))
      · exact .of_forall fun i he ↦ hqp (congrArg (fun z : Pref i × I ↦ z.2) (Sum.inr.inj he))

/-- If every field ultraproduct admits a function graph (induced from finite function
graphs) excluding the uncountable blowup `H Cantor`, then a fixed finite blowup
is avoided by a function graph over each sufficiently large binary extension. -/
theorem eventual_free_of_ultra (H : (J : Type) → SimpleGraph (R ⊕ J × I))
    (hmap : ∀ {J J' : Type} (g : J → J') {u v}, (H J).Adj u v → (H J').Adj (relabel g u) (relabel g v))
    (hf : ∀ (K : ℕ → Type) [∀ i, Field (K i)] [∀ i, CharP (K i) 2] [Uncountable (FieldProd K)],
      ∃ (f : (i : ℕ) → Op (K i) B Z W) (F : Op (FieldProd K) B Z W),
        Compatible K f F ∧ (H Cantor).Free (funcGraph F)) :
    ∃ t : ℕ, ∀ᶠ k in atTop, ∃ f : Op (GaloisField 2 (k+1)) B Z W,
      (H (Fin t)).Free (funcGraph f) := by
  classical
  by_contra! h
  have bad (i : ℕ) : ∃ k ≥ i, ∀ f : Op (GaloisField 2 (k+1)) B Z W,
      (H (Fin (Fintype.card (Pref i)))) ⊑ funcGraph f := by
    obtain ⟨k,hk,hb⟩ := frequently_atTop.mp (h (Fintype.card (Pref i))) i
    exact ⟨k,hk,by simpa only [Free, not_not] using hb⟩
  choose k hk hb using bad
  let K i := GaloisField 2 (k i + 1)
  let : (i : ℕ) → Field (K i) := fun i ↦ inferInstanceAs (Field (GaloisField 2 (k i + 1)))
  let : (i : ℕ) → CharP (K i) 2 := fun i ↦ inferInstanceAs (CharP (GaloisField 2 (k i + 1)) 2)
  let : (i : ℕ) → Fintype (K i) := fun _ ↦ Fintype.ofFinite _
  have : Uncountable (FieldProd K) := uncountable_of_card K (fun i ↦ by
    rw [← Nat.card_eq_fintype_card, GaloisField.card (n := k i + 1) 2 (by omega)]
    exact Nat.pow_le_pow_right (by decide) ((hk i).trans (Nat.le_succ _)))
  obtain ⟨f,F,hf,hFree⟩ := hf K
  let g i := Classical.choice (hb i (f i))
  let e i := Fintype.equivFin (Pref i)
  let p i := fun c : Cantor ↦ e i (pre i c)
  apply hFree
  apply Nonempty.intro
  refine copyOfEventually K (H Cantor) hf (fun a i ↦ g i (relabel (p i) a)) ?_ ?_
  · intro a a' h
    refine (relabel_pre_eventually_ne h).mono fun i hi e' ↦ hi ?_
    have ee := (g i).injective e'
    let inv : Fin (Fintype.card (Pref i)) → Pref i := (e i).symm
    have hleft (v : R ⊕ Cantor × I) : relabel inv (relabel (p i) v) = relabel (pre i) v := by
      cases v with
      | inl => rfl
      | inr q => cases q; simp [relabel, p, inv, e]
    exact (hleft a).symm.trans ((congrArg (relabel inv) ee).trans (hleft a'))
  · intro a a' ha
    exact .of_forall fun i ↦ (g i).toHom.map_adj (hmap (p i) ha)

end

end Erdos571.Ultra
