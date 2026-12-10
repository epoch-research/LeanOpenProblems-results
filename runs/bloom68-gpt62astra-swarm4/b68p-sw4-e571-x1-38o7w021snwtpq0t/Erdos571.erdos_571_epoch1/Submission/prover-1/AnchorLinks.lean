import Submission.Anchored
import Submission.ShortPath

/-!
# Embedding an anchored power by disjoint paths

The vertices needed before routing any links are the shared roots `R ⊕ U` and the
copies `Fin t × U` of the nonterminal shadow vertices. The other vertices are private
to a single `(layer, edge)` and a single interior position along its path. Thus links
may share either or both endpoints; only their interiors must be fresh and separated.
-/

namespace Erdos571.Pattern

open SimpleGraph

variable {R U E V : Type*} {G : SimpleGraph V} {m t : ℕ}

/-- An injective placement of all power vertices is a graph copy as soon as it preserves
one direction of every edge in each layer. -/
def powerCopy_of_packAdj (J : Pattern R U E) (g : (R ⊕ (Fin t × U)) ↪ V)
    (adj : ∀ (l : Fin t) (e : E),
      G.Adj (g (atCopy l (J.endpt e false))) (g (atCopy l (J.endpt e true)))) :
    Copy (J.power t) G where
  toHom := {
    toFun := g
    map_rel' := by
      rintro _ _ ⟨_, l, e, b, rfl, rfl⟩
      cases b
      · exact adj l e
      · exact (adj l e).symm }
  injective' := g.injective

/-- The vertices of the anchored power before filling in link interiors. -/
abbrev LinkVertex (R U : Type*) (t : ℕ) := (R ⊕ U) ⊕ (Fin t × U)

/-- A naked terminal is shared; a nonterminal shadow gets a separate copy in each layer. -/
def linkShadow (l : Fin t) : R ⊕ U → LinkVertex R U t
  | .inl r => .inl (.inl r)
  | .inr u => .inr (l, u)

/-- Endpoint `b` of the indicated link in the compressed vertex set. -/
def linkEnd (J : Pattern R U E) (a : Fin t × E) (b : Bool) : LinkVertex R U t :=
  linkShadow a.1 (J.endpt a.2 b)

/-- The `false` endpoint of a link. -/
abbrev linkSrc (J : Pattern R U E) (a : Fin t × E) := J.linkEnd a false

/-- The `true` endpoint of a link. -/
abbrev linkDst (J : Pattern R U E) (a : Fin t × E) := J.linkEnd a true

/-- In one layer the compression never identifies two shadow vertices. -/
theorem linkShadow_injective (l : Fin t) : Function.Injective (linkShadow (R := R) (U := U) l) := by
  rintro (r | u) (s | v) h <;> simp_all [linkShadow]

/-- Distinct ends, also after reversing a link. This discharges the endpoint inequality
used when assembling paths for a loopless shadow pattern. -/
theorem linkEnd_ne (J : Pattern R U E) (h : J.NoLoops) (a : Fin t × E) (b : Bool) :
    J.linkEnd a b ≠ J.linkEnd a (!b) := by
  apply (linkShadow_injective a.1).ne
  cases b
  · exact h a.2
  · exact (h a.2).symm

private def linkSplit : ((R ⊕ U) ⊕ (Fin t × (U ⊕ (E × Fin m)))) ≃
    LinkVertex R U t ⊕ ((Fin t × E) × Fin m) where
  toFun
    | .inl x => .inl (.inl x)
    | .inr (l, .inl u) => .inl (.inr (l, u))
    | .inr (l, .inr (e, i)) => .inr ((l, e), i)
  invFun
    | .inl (.inl x) => .inl x
    | .inl (.inr (l, u)) => .inr (l, .inl u)
    | .inr ((l, e), i) => .inr (l, .inr (e, i))
  left_inv := by rintro (x | ⟨l, u | ⟨e, i⟩⟩) <;> rfl
  right_inv := by rintro ((x | ⟨l, u⟩) | ⟨⟨l, e⟩, i⟩) <;> rfl

section Routing

variable (J : Pattern R U E) (g : LinkVertex R U t ↪ V)
variable (anchor : ∀ (l : Fin t) (u : U), G.Adj (g (.inl (.inr u))) (g (.inr (l, u))))
variable (p : Fin t × E → SP.Path G (m+1))
variable (start : ∀ a, (p a).start = g (J.linkSrc a))
variable (finish : ∀ a, (p a).finish = g (J.linkDst a))
variable (fresh : ∀ a (i : Fin (m+2)), 0 < i.val → i.val < m+1 →
  ∀ w, (p a).val i ≠ g w)
variable (sep : ∀ ⦃a b : Fin t × E⦄, a ≠ b → ∀ (i j : Fin (m+2)),
  0 < i.val → i.val < m+1 → 0 < j.val → j.val < m+1 → (p a).val i ≠ (p b).val j)

private def linkInner (z : (Fin t × E) × Fin m) : V := (p z.1).val z.2.castSucc.succ

private def linkPack : (R ⊕ U) ⊕ (Fin t × (U ⊕ (E × Fin m))) → V :=
  (Sum.elim g (linkInner p)) ∘ linkSplit

include sep in
private theorem linkInner_injective : Function.Injective (linkInner p) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ he
  by_cases hab : a = b
  · subst b
    have hij : i.castSucc.succ = j.castSucc.succ := (p a).val.injective he
    have : i = j := Fin.ext (Nat.succ.inj (congrArg Fin.val hij))
    cases this
    rfl
  · exact (sep hab _ _ (Nat.succ_pos _) (Nat.succ_lt_succ i.isLt)
      (Nat.succ_pos _) (Nat.succ_lt_succ j.isLt) he).elim

include fresh sep in
private theorem linkPack_injective : Function.Injective (linkPack g p) :=
  (g.injective.sumElim (linkInner_injective p sep) (fun w z =>
    (fresh z.1 z.2.castSucc.succ (Nat.succ_pos _) (Nat.succ_lt_succ z.2.isLt) w).symm)).comp
    linkSplit.injective

private theorem linkPack_shadow (l : Fin t) (v : R ⊕ U) :
    linkPack g p (atCopy l (shadowVertex m E v)) = g (linkShadow l v) := by
  cases v <;> rfl

include start finish in
private theorem linkPack_chain (a : Fin t × E) (i : Fin (m+2)) :
    linkPack g p (atCopy a.1 (J.chainVertex m a.2 i)) = (p a).val i := by
  cases i using Fin.cases with
  | zero => rw [chainVertex_zero, linkPack_shadow]; exact (start a).symm
  | succ i =>
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, chainVertex_last, linkPack_shadow]; exact (finish a).symm
    | cast i => rw [chainVertex_inner]; rfl

include anchor start finish fresh sep

/-- The explicit copy from ordered links, retaining the given placement and every path
coordinate. No finiteness, bipartiteness, or positive-length-interior assumptions. -/
def anchoredPowerCopy_of_paths : Copy ((J.anchored m).power t) G :=
  (J.anchored m).powerCopy_of_packAdj ⟨linkPack g p, linkPack_injective g p fresh sep⟩ (by
    rintro l (u | ⟨e, i⟩)
    · exact anchor l u
    · change G.Adj (linkPack g p (atCopy l (J.chainVertex m e i.castSucc)))
        (linkPack g p (atCopy l (J.chainVertex m e i.succ)))
      rw [linkPack_chain J g p start finish (l, e) i.castSucc,
        linkPack_chain J g p start finish (l, e) i.succ]
      exact (p (l, e)).property i)

/-- The compressed-vertex / disjoint-path bridge for an anchored power. -/
theorem anchoredPower_of_paths : (J.anchored m).power t ⊑ G :=
  ⟨J.anchoredPowerCopy_of_paths g anchor p start finish fresh sep⟩

@[simp] theorem anchoredPowerCopy_of_paths_root (x : R ⊕ U) :
    J.anchoredPowerCopy_of_paths g anchor p start finish fresh sep (.inl x) = g (.inl x) := rfl

@[simp] theorem anchoredPowerCopy_of_paths_shadow (l : Fin t) (u : U) :
    J.anchoredPowerCopy_of_paths g anchor p start finish fresh sep (.inr (l, .inl u)) =
      g (.inr (l, u)) := rfl

@[simp] theorem anchoredPowerCopy_of_paths_chain (a : Fin t × E) (i : Fin (m+2)) :
    J.anchoredPowerCopy_of_paths g anchor p start finish fresh sep
      (atCopy a.1 (J.chainVertex m a.2 i)) = (p a).val i :=
  linkPack_chain J g p start finish a i

end Routing

/- Links presented in either direction. -/

private def readPos {n : ℕ} (b : Bool) : Fin n ↪ Fin n :=
  if b then Fin.revPerm.toEmbedding else .refl _

private def readPath {k : ℕ} (b : Bool) (p : SP.Path G k) : SP.Path G k :=
  ⟨(readPos b).trans p.val, fun i => by
    cases b
    · exact p.property i
    · change G.Adj (p.val i.castSucc.rev) (p.val i.succ.rev)
      rw [Fin.rev_castSucc, Fin.rev_succ]
      exact (p.property i.rev).symm⟩

private theorem readPath_start {k : ℕ} (b : Bool) (p : SP.Path G k) :
    (readPath b p).start = if b then p.finish else p.start := by
  cases b
  · rfl
  · exact congrArg p.val (Fin.rev_zero k)

private theorem readPath_finish {k : ℕ} (b : Bool) (p : SP.Path G k) :
    (readPath b p).finish = if b then p.start else p.finish := by
  cases b
  · rfl
  · exact congrArg p.val (Fin.rev_last k)

private theorem readPos_interior {k : ℕ} (b : Bool) (i : Fin (k+1))
    (h₀ : 0 < i.val) (h₁ : i.val < k) : 0 < (readPos b i).val ∧ (readPos b i).val < k := by
  cases b
  · exact ⟨h₀, h₁⟩
  · change 0 < i.rev.val ∧ i.rev.val < k
    simp only [Fin.val_rev]
    omega

section Reorientation

variable (J : Pattern R U E) (g : LinkVertex R U t ↪ V)
variable (anchor : ∀ (l : Fin t) (u : U), G.Adj (g (.inl (.inr u))) (g (.inr (l, u))))
variable (p : Fin t × E → SP.Path G (m+1)) (o : Fin t × E → Bool)
variable (start : ∀ a, (p a).start = g (J.linkEnd a (o a)))
variable (finish : ∀ a, (p a).finish = g (J.linkEnd a (!(o a))))
variable (ends : ∀ a,
  ((p a).start = g (J.linkSrc a) ∧ (p a).finish = g (J.linkDst a)) ∨
  ((p a).start = g (J.linkDst a) ∧ (p a).finish = g (J.linkSrc a)))
variable (fresh : ∀ a (i : Fin (m+2)), 0 < i.val → i.val < m+1 →
  ∀ w, (p a).val i ≠ g w)
variable (sep : ∀ ⦃a b : Fin t × E⦄, a ≠ b → ∀ (i j : Fin (m+2)),
  0 < i.val → i.val < m+1 → 0 < j.val → j.val < m+1 → (p a).val i ≠ (p b).val j)

include anchor start finish fresh sep in
/-- Each supplied path may run either way: `o a = true` reads link `a` in reverse.
The decision may depend on the edge, its layer, or both, with no parity restriction. -/
theorem anchoredPower_of_orientedPaths : (J.anchored m).power t ⊑ G := by
  let q a := readPath (o a) (p a)
  apply J.anchoredPower_of_paths g anchor q
  · intro a
    cases ha : o a
    · simpa [q, readPath_start, ha] using start a
    · simpa [q, readPath_start, ha] using finish a
  · intro a
    cases ha : o a
    · simpa [q, readPath_finish, ha] using finish a
    · simpa [q, readPath_finish, ha] using start a
  · intro a i hi hi' w
    obtain ⟨h₀, h₁⟩ := readPos_interior (o a) i hi hi'
    exact fresh a _ h₀ h₁ w
  · intro a b hab i j hi hi' hj hj'
    obtain ⟨h₀, h₁⟩ := readPos_interior (o a) i hi hi'
    obtain ⟨k₀, k₁⟩ := readPos_interior (o b) j hj hj'
    exact sep hab _ _ h₀ h₁ k₀ k₁

include anchor ends fresh sep in
/-- Unordered-endpoint version: no orientation function needs to be supplied. -/
theorem anchoredPower_of_unorderedPaths : (J.anchored m).power t ⊑ G := by
  have he : ∀ a, ∃ b : Bool,
      (p a).start = g (J.linkEnd a b) ∧ (p a).finish = g (J.linkEnd a (!b)) :=
    fun a => (ends a).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  choose o hs hf using he
  exact J.anchoredPower_of_orientedPaths g anchor p o hs hf fresh sep

end Reorientation

end Erdos571.Pattern
