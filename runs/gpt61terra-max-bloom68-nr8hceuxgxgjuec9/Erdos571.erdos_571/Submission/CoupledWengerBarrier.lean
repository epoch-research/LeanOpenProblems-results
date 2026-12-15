import Mathlib

/-!
# A subdivision obstruction for one-sided linear incidence graphs

Let `Φ x` be any linear map from `U` to `V`, depending arbitrarily on `x`.
The bipartite incidence relation is `p.2 + l.2 = Φ p.1 l.1`.
If two maps differ, the graph contains the 1-subdivision of the complete
bipartite graph whose parts are both the scalar field.  This is a non-induced
copy, and all distinctness claims are proved over an arbitrary field, including
characteristic two.  The theorem does not claim that every polynomial incidence
relation has this form.
-/

namespace E571CoupledWenger

variable {K X U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

/-- Point/line incidence with completely arbitrary dependence on the point parameter. -/
def incidence (Φ : X → U →ₗ[K] V) (p : X × V) (l : U × V) : Prop :=
  p.2 + l.2 = Φ p.1 l.1

def hostRel (Φ : X → U →ₗ[K] V) : ((X × V) ⊕ (U × V)) → ((X × V) ⊕ (U × V)) → Prop
  | .inl p, .inr l => incidence Φ p l
  | .inr l, .inl p => incidence Φ p l
  | _, _ => False

def hostGraph (Φ : X → U →ₗ[K] V) : SimpleGraph ((X × V) ⊕ (U × V)) where
  Adj := hostRel Φ
  symm.symm := by intro a b h; cases a <;> cases b <;> exact h
  loopless.irrefl := by intro a; cases a <;> simp [hostRel]

/-- Vertices of the 1-subdivision of the complete bipartite graph on two copies of `K`. -/
abbrev SubVertices (K : Type*) := (K ⊕ K) ⊕ (K × K)

def subdivRel : SubVertices K → SubVertices K → Prop
  | .inl (.inl t), .inr (t', _) => t = t'
  | .inl (.inr s), .inr (_, s') => s = s'
  | .inr (t', _), .inl (.inl t) => t = t'
  | .inr (_, s'), .inl (.inr s) => s = s'
  | _, _ => False

def subdivGraph (K : Type*) : SimpleGraph (SubVertices K) where
  Adj := subdivRel
  symm.symm := by
    rintro (((t | s) | ⟨t, s⟩)) (((t' | s') | ⟨t', s'⟩)) h <;> exact h
  loopless.irrefl := by intro a; cases a with
    | inl a => cases a <;> simp [subdivRel]
    | inr a => simp [subdivRel]

variable (Φ : X → U →ₗ[K] V) (x₀ x₁ : X) (h : U)

def delta : V := Φ x₁ h - Φ x₀ h

def firstPoint (t : K) : X × V := (x₀, t • delta Φ x₀ x₁ h)

def secondPoint (s : K) : X × V := (x₁, s • delta Φ x₀ x₁ h)

def connectingLine (ts : K × K) : U × V :=
  ((ts.2 - ts.1) • h,
    Φ x₀ ((ts.2 - ts.1) • h) - ts.1 • delta Φ x₀ x₁ h)

lemma incident_first (t s : K) :
    incidence Φ (firstPoint Φ x₀ x₁ h t) (connectingLine Φ x₀ x₁ h (t, s)) := by
  simp [incidence, firstPoint, connectingLine]

lemma incident_second (t s : K) :
    incidence Φ (secondPoint Φ x₀ x₁ h s) (connectingLine Φ x₀ x₁ h (t, s)) := by
  dsimp [incidence, secondPoint, connectingLine, delta]
  simp only [map_sub, map_smul, sub_smul, smul_sub]
  abel

/-- A line has at most one incident point with any prescribed point parameter. -/
lemma point_unique (p p' : X × V) (l : U × V)
    (hp : incidence Φ p l) (hp' : incidence Φ p' l) (hx : p.1 = p'.1) : p = p' := by
  apply Prod.ext hx
  apply add_right_cancel (b := l.2)
  calc
    p.2 + l.2 = Φ p.1 l.1 := hp
    _ = Φ p'.1 l.1 := by rw [hx]
    _ = p'.2 + l.2 := hp'.symm

lemma parameter_ne (hd : delta Φ x₀ x₁ h ≠ 0) : x₀ ≠ x₁ := by
  intro he
  apply hd
  simp [delta, he]

lemma firstPoint_injective (hd : delta Φ x₀ x₁ h ≠ 0) :
    Function.Injective (firstPoint Φ x₀ x₁ h) := by
  intro t t' he
  apply smul_left_injective K hd
  exact congrArg Prod.snd he

lemma secondPoint_injective (hd : delta Φ x₀ x₁ h ≠ 0) :
    Function.Injective (secondPoint Φ x₀ x₁ h) := by
  intro s s' he
  apply smul_left_injective K hd
  exact congrArg Prod.snd he

lemma points_disjoint (hd : delta Φ x₀ x₁ h ≠ 0) (t s : K) :
    firstPoint Φ x₀ x₁ h t ≠ secondPoint Φ x₀ x₁ h s := by
  intro he
  apply parameter_ne Φ x₀ x₁ h hd
  exact congrArg Prod.fst he

lemma connectingLine_injective (hd : delta Φ x₀ x₁ h ≠ 0) :
    Function.Injective (connectingLine Φ x₀ x₁ h) := by
  rintro ⟨t, s⟩ ⟨t', s'⟩ he
  have he₀ : firstPoint Φ x₀ x₁ h t = firstPoint Φ x₀ x₁ h t' := by
    apply point_unique Φ _ _ (connectingLine Φ x₀ x₁ h (t, s))
      (incident_first Φ x₀ x₁ h t s)
    · rw [he]
      exact incident_first Φ x₀ x₁ h t' s'
    · rfl
  have he₁ : secondPoint Φ x₀ x₁ h s = secondPoint Φ x₀ x₁ h s' := by
    apply point_unique Φ _ _ (connectingLine Φ x₀ x₁ h (t, s))
      (incident_second Φ x₀ x₁ h t s)
    · rw [he]
      exact incident_second Φ x₀ x₁ h t' s'
    · rfl
  exact Prod.ext (firstPoint_injective Φ x₀ x₁ h hd he₀)
    (secondPoint_injective Φ x₀ x₁ h hd he₁)

def branchMap : K ⊕ K → X × V :=
  Sum.elim (firstPoint Φ x₀ x₁ h) (secondPoint Φ x₀ x₁ h)

def subdivisionMap : SubVertices K → ((X × V) ⊕ (U × V)) :=
  Sum.map (branchMap Φ x₀ x₁ h) (connectingLine Φ x₀ x₁ h)

lemma subdivisionMap_injective (hd : delta Φ x₀ x₁ h ≠ 0) :
    Function.Injective (subdivisionMap Φ x₀ x₁ h) := by
  apply Function.Injective.sumMap
  · exact (firstPoint_injective Φ x₀ x₁ h hd).sumElim
      (secondPoint_injective Φ x₀ x₁ h hd) (points_disjoint Φ x₀ x₁ h hd)
  · exact connectingLine_injective Φ x₀ x₁ h hd

/-- A literal injective homomorphism from the single subdivided complete bipartite graph. -/
def subdivision_copy (hd : delta Φ x₀ x₁ h ≠ 0) :
    SimpleGraph.Copy (subdivGraph K) (hostGraph Φ) := by
  refine ⟨⟨subdivisionMap Φ x₀ x₁ h, ?_⟩, subdivisionMap_injective Φ x₀ x₁ h hd⟩
  intro a b hab
  rcases a with ((t | s) | ⟨t, s⟩) <;> rcases b with ((t' | s') | ⟨t', s'⟩)
  all_goals simp only [subdivGraph, subdivRel] at hab
  all_goals dsimp [subdivisionMap, branchMap, hostGraph, hostRel]
  all_goals first | (subst t'; exact incident_first Φ x₀ x₁ h _ _)
                  | (subst s'; exact incident_second Φ x₀ x₁ h _ _)

/-- The two maps need only be different; no polynomial degree hypothesis is used. -/
theorem contains_subdivision_of_maps_ne (hne : Φ x₀ ≠ Φ x₁) :
    Nonempty (SimpleGraph.Copy (subdivGraph K) (hostGraph Φ)) := by
  have hex : ∃ h : U, Φ x₁ h ≠ Φ x₀ h := by
    by_contra hn
    push Not at hn
    apply hne
    ext h
    exact (hn h).symm
  obtain ⟨h, hh⟩ := hex
  exact ⟨subdivision_copy Φ x₀ x₁ h (sub_ne_zero.mpr hh)⟩

/-- When all maps agree, a full complete bipartite graph occurs instead. -/
def constant_biclique_copy (hc : ∀ x : X, Φ x = Φ x₀) :
    SimpleGraph.Copy (completeBipartiteGraph X U) (hostGraph Φ) := by
  let f : X ⊕ U → (X × V) ⊕ (U × V) :=
    Sum.map (fun x => (x, 0)) (fun u => (u, Φ x₀ u))
  have hf : Function.Injective f := by
    apply Function.Injective.sumMap
    · intro x y he
      exact congrArg Prod.fst he
    · intro u v he
      exact congrArg Prod.fst he
  refine ⟨⟨f, ?_⟩, hf⟩
  intro a b hab
  cases a with
  | inl x =>
    cases b with
    | inl x' => simp at hab
    | inr u =>
      change incidence Φ (x, 0) (u, Φ x₀ u)
      simp [incidence, hc x]
  | inr u =>
    cases b with
    | inl x =>
      change incidence Φ (x, 0) (u, Φ x₀ u)
      simp [incidence, hc x]
    | inr u' => simp at hab


#print axioms E571CoupledWenger.subdivision_copy
#print axioms E571CoupledWenger.contains_subdivision_of_maps_ne
#print axioms E571CoupledWenger.constant_biclique_copy

end E571CoupledWenger
