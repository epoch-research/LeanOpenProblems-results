import Submission.CoupledWengerBarrier

/-!
# Explicit certificates for additive incidence graphs

The line parameter group and the coordinate group may be arbitrary abelian
additive groups.  The first construction embeds a subdivided complete bipartite
graph from any set of representatives on which two additive maps differ
injectively.  The second embeds a complete bipartite graph on a common-kernel
coset, even when line parameters are restricted to an arbitrary set.

These are certificates for two algebraic steps in the mathematical
finite-group obstruction; this file does not formalize its asymptotic counting
or the general rooted-tree theorem.
-/

namespace E571AdditiveBarrier

open E571CoupledWenger (SubVertices subdivGraph subdivRel)

variable {X U V : Type*} [AddCommGroup U] [AddCommGroup V]

/-- One-sided additive incidence, with line parameters restricted to `Allowed`. -/
def incidence (Φ : X → U →+ V) (Allowed : Set U)
    (p : X × V) (l : Allowed × V) : Prop :=
  p.2 + l.2 = Φ p.1 l.1.1

def hostRel (Φ : X → U →+ V) (Allowed : Set U) :
    ((X × V) ⊕ (Allowed × V)) → ((X × V) ⊕ (Allowed × V)) → Prop
  | .inl p, .inr l => incidence Φ Allowed p l
  | .inr l, .inl p => incidence Φ Allowed p l
  | _, _ => False

def hostGraph (Φ : X → U →+ V) (Allowed : Set U) :
    SimpleGraph ((X × V) ⊕ (Allowed × V)) where
  Adj := hostRel Φ Allowed
  symm.symm := by intro a b hab; cases a <;> cases b <;> exact hab
  loopless.irrefl := by intro a; cases a <;> simp [hostRel]

/-- A line has at most one incident point with a prescribed point parameter. -/
lemma point_unique (Φ : X → U →+ V) (Allowed : Set U)
    (p p' : X × V) (l : Allowed × V)
    (hp : incidence Φ Allowed p l) (hp' : incidence Φ Allowed p' l)
    (hx : p.1 = p'.1) : p = p' := by
  apply Prod.ext hx
  apply add_right_cancel (b := l.2)
  calc
    p.2 + l.2 = Φ p.1 l.1.1 := hp
    _ = Φ p'.1 l.1.1 := by rw [hx]
    _ = p'.2 + l.2 := hp'.symm

section Subdivision

variable {ι : Type*} (Φ : X → U →+ V) (Allowed : Set U)
  (x₀ x₁ : X) (h : ι → U)

def delta (u : U) : V := Φ x₁ u - Φ x₀ u

def firstPoint (t : ι) : X × V := (x₀, delta Φ x₀ x₁ (h t))

def secondPoint (s : ι) : X × V := (x₁, delta Φ x₀ x₁ (h s))

def connectingLine (hm : ∀ t s, h s - h t ∈ Allowed) (ts : ι × ι) : Allowed × V :=
  (⟨h ts.2 - h ts.1, hm ts.1 ts.2⟩,
    Φ x₀ (h ts.2 - h ts.1) - delta Φ x₀ x₁ (h ts.1))

lemma incident_first (hm : ∀ t s, h s - h t ∈ Allowed) (t s : ι) :
    incidence Φ Allowed (firstPoint Φ x₀ x₁ h t)
      (connectingLine Φ Allowed x₀ x₁ h hm (t, s)) := by
  simp [incidence, firstPoint, connectingLine]

lemma incident_second (hm : ∀ t s, h s - h t ∈ Allowed) (t s : ι) :
    incidence Φ Allowed (secondPoint Φ x₀ x₁ h s)
      (connectingLine Φ Allowed x₀ x₁ h hm (t, s)) := by
  dsimp [incidence, secondPoint, connectingLine, delta]
  simp only [map_sub]
  abel

lemma firstPoint_injective
    (hd : Function.Injective (fun t => delta Φ x₀ x₁ (h t))) :
    Function.Injective (firstPoint Φ x₀ x₁ h) := by
  intro t t' he
  apply hd
  exact congrArg Prod.snd he

lemma secondPoint_injective
    (hd : Function.Injective (fun t => delta Φ x₀ x₁ (h t))) :
    Function.Injective (secondPoint Φ x₀ x₁ h) := by
  intro s s' he
  apply hd
  exact congrArg Prod.snd he

lemma points_disjoint (hx : x₀ ≠ x₁) (t s : ι) :
    firstPoint Φ x₀ x₁ h t ≠ secondPoint Φ x₀ x₁ h s := by
  intro he
  apply hx
  exact congrArg Prod.fst he

lemma connectingLine_injective (hm : ∀ t s, h s - h t ∈ Allowed)
    (hd : Function.Injective (fun t => delta Φ x₀ x₁ (h t))) :
    Function.Injective (connectingLine Φ Allowed x₀ x₁ h hm) := by
  rintro ⟨t, s⟩ ⟨t', s'⟩ he
  have he₀ : firstPoint Φ x₀ x₁ h t = firstPoint Φ x₀ x₁ h t' := by
    apply point_unique Φ Allowed _ _ (connectingLine Φ Allowed x₀ x₁ h hm (t, s))
      (incident_first Φ Allowed x₀ x₁ h hm t s)
    · rw [he]
      exact incident_first Φ Allowed x₀ x₁ h hm t' s'
    · rfl
  have he₁ : secondPoint Φ x₀ x₁ h s = secondPoint Φ x₀ x₁ h s' := by
    apply point_unique Φ Allowed _ _ (connectingLine Φ Allowed x₀ x₁ h hm (t, s))
      (incident_second Φ Allowed x₀ x₁ h hm t s)
    · rw [he]
      exact incident_second Φ Allowed x₀ x₁ h hm t' s'
    · rfl
  exact Prod.ext (firstPoint_injective Φ x₀ x₁ h hd he₀)
    (secondPoint_injective Φ x₀ x₁ h hd he₁)

def branchMap : ι ⊕ ι → X × V :=
  Sum.elim (firstPoint Φ x₀ x₁ h) (secondPoint Φ x₀ x₁ h)

def subdivisionMap (hm : ∀ t s, h s - h t ∈ Allowed) :
    SubVertices ι → ((X × V) ⊕ (Allowed × V)) :=
  Sum.map (branchMap Φ x₀ x₁ h) (connectingLine Φ Allowed x₀ x₁ h hm)

lemma subdivisionMap_injective (hx : x₀ ≠ x₁)
    (hm : ∀ t s, h s - h t ∈ Allowed)
    (hd : Function.Injective (fun t => delta Φ x₀ x₁ (h t))) :
    Function.Injective (subdivisionMap Φ Allowed x₀ x₁ h hm) := by
  apply Function.Injective.sumMap
  · exact (firstPoint_injective Φ x₀ x₁ h hd).sumElim
      (secondPoint_injective Φ x₀ x₁ h hd) (points_disjoint Φ x₀ x₁ h hx)
  · exact connectingLine_injective Φ Allowed x₀ x₁ h hm hd

/-- Large-image certificate, with no field, characteristic, or finiteness assumptions. -/
def additive_subdivision_copy (hx : x₀ ≠ x₁)
    (hm : ∀ t s, h s - h t ∈ Allowed)
    (hd : Function.Injective (fun t => delta Φ x₀ x₁ (h t))) :
    SimpleGraph.Copy (subdivGraph ι) (hostGraph Φ Allowed) := by
  refine ⟨⟨subdivisionMap Φ Allowed x₀ x₁ h hm, ?_⟩,
    subdivisionMap_injective Φ Allowed x₀ x₁ h hx hm hd⟩
  intro a b hab
  rcases a with ((t | s) | ⟨t, s⟩) <;> rcases b with ((t' | s') | ⟨t', s'⟩)
  all_goals simp only [subdivGraph, subdivRel] at hab
  all_goals dsimp [subdivisionMap, branchMap, hostGraph, hostRel]
  all_goals first | (subst t'; exact incident_first Φ Allowed x₀ x₁ h hm _ _)
                  | (subst s'; exact incident_second Φ Allowed x₀ x₁ h hm _ _)

end Subdivision

section Coset

variable {A B : Type*} (Φ : X → U →+ V) (Allowed : Set U)
  (x : A → X) (k : B → U) (Ψ : U →+ V) (u₀ : U)

def cosetPoint (a : A) : X × V := (x a, Φ (x a) u₀)

def cosetLine (hm : ∀ b, u₀ + k b ∈ Allowed) (b : B) : Allowed × V :=
  (⟨u₀ + k b, hm b⟩, Ψ (k b))

lemma coset_incidence (hm : ∀ b, u₀ + k b ∈ Allowed)
    (ha : ∀ a b, Φ (x a) (k b) = Ψ (k b)) (a : A) (b : B) :
    incidence Φ Allowed (cosetPoint Φ x u₀ a) (cosetLine Allowed k Ψ u₀ hm b) := by
  dsimp [incidence, cosetPoint, cosetLine]
  rw [map_add, ha a b]

def cosetMap (hm : ∀ b, u₀ + k b ∈ Allowed) :
    A ⊕ B → ((X × V) ⊕ (Allowed × V)) :=
  Sum.map (cosetPoint Φ x u₀) (cosetLine Allowed k Ψ u₀ hm)

lemma cosetMap_injective (hm : ∀ b, u₀ + k b ∈ Allowed)
    (hx : Function.Injective x) (hk : Function.Injective k) :
    Function.Injective (cosetMap Φ Allowed x k Ψ u₀ hm) := by
  apply Function.Injective.sumMap
  · intro a a' he
    apply hx
    exact congrArg Prod.fst he
  · intro b b' he
    apply hk
    have hh := congrArg (fun l : Allowed × V => (l.1 : U)) he
    exact add_left_cancel hh

/-- Common-kernel coset certificate; line parameters may be restricted. -/
def coset_biclique_copy (hm : ∀ b, u₀ + k b ∈ Allowed)
    (hx : Function.Injective x) (hk : Function.Injective k)
    (ha : ∀ a b, Φ (x a) (k b) = Ψ (k b)) :
    SimpleGraph.Copy (completeBipartiteGraph A B) (hostGraph Φ Allowed) := by
  refine ⟨⟨cosetMap Φ Allowed x k Ψ u₀ hm, ?_⟩,
    cosetMap_injective Φ Allowed x k Ψ u₀ hm hx hk⟩
  intro i j hab
  cases i with
  | inl a =>
    cases j with
    | inl a' => simp at hab
    | inr b =>
      change incidence Φ Allowed (cosetPoint Φ x u₀ a) (cosetLine Allowed k Ψ u₀ hm b)
      exact coset_incidence Φ Allowed x k Ψ u₀ hm ha a b
  | inr b =>
    cases j with
    | inl a =>
      change incidence Φ Allowed (cosetPoint Φ x u₀ a) (cosetLine Allowed k Ψ u₀ hm b)
      exact coset_incidence Φ Allowed x k Ψ u₀ hm ha a b
    | inr b' => simp at hab

end Coset

#print axioms E571AdditiveBarrier.additive_subdivision_copy
#print axioms E571AdditiveBarrier.coset_biclique_copy

end E571AdditiveBarrier
