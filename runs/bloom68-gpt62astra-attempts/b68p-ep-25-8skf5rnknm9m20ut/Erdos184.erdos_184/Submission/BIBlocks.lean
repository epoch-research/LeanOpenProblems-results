import Submission.BipInterface

/-! Local coordinates for edges at a vertex: the index of its sorted pair and a bit. -/
namespace EG184.BI

/-- The sorting property compares *different* pairs; renumbering the two
members of any pair does not change it. -/
structure Blocks {D I : Type*} (site : D → I) (other : D → ℕ) where
  n : I → ℕ
  edge : ((Σ x, Fin (n x)) × Bool) ≃ D
  site_eq : ∀ x j b, site (edge (⟨x,j⟩,b)) = x
  sorted : ∀ x (i j : Fin (n x)), i < j → ∀ b c,
    other (edge (⟨x,i⟩,b)) ≤ other (edge (⟨x,j⟩,c))

namespace Blocks
variable {D I : Type*} {site : D → I} {other : D → ℕ}

noncomputable def ofEven [Fintype D] [DecidableEq I]
    (hinj : ∀ a b, site a = site b → other a = other b → a = b)
    (heven : ∀ x, Even (Fintype.card {e // site e = x})) : Blocks site other := by
  classical
  choose n hn using heven
  let fiber x := {e // site e = x}
  letI (x : I) : LinearOrder (fiber x) := LinearOrder.lift' (fun e => other e.val) (by
    intro a b h; exact Subtype.ext (hinj _ _ (a.2.trans b.2.symm) h))
  let enum (x : I) : Fin (n x * 2) ≃o fiber x := Fintype.orderIsoFinOfCardEq _ (by
    simpa only [Nat.mul_two] using hn x)
  let k (x : I) : Fin (n x) × Bool ≃ Fin (n x * 2) :=
    ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let atVertex (x : I) := (k x).trans (enum x).toEquiv
  let e := (Equiv.sigmaProdDistrib (fun x => Fin (n x)) Bool).trans
    ((Equiv.sigmaCongrRight atVertex).trans (Equiv.sigmaFiberEquiv site))
  refine ⟨n, e, fun x j b => (atVertex x (j,b)).property, ?_⟩
  intro x i j hij b c
  change enum x (k x (i,b)) ≤ enum x (k x (j,c))
  apply (enum x).monotone
  change (finTwoEquiv.symm b).val + 2 * i.val ≤ (finTwoEquiv.symm c).val + 2 * j.val
  have hb := (finTwoEquiv.symm b).isLt
  change i.val < j.val at hij
  omega

/-- Reindex each pair by its two different colors. -/
theorem recolor (B : Blocks site other) (col : D → Bool)
    (hc : ∀ i, Function.Injective (fun b => col (B.edge (i,b)))) :
    ∃ B' : Blocks site other, ∀ i b, col (B'.edge (i,b)) = b := by
  let h (i) : Equiv.Perm Bool := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hc i))
  let e := (Equiv.prodCongrRight (fun i => (h i).symm)).trans B.edge
  let B' : Blocks site other := ⟨B.n, e, fun x j b => B.site_eq x j _,
    fun x i j hij b c => B.sorted x i j hij _ _⟩
  exact ⟨B', fun i b => (h i).apply_symm_apply b⟩

/-- Shift to the next pair at this site and switch colors. -/
def shift (B : Blocks site other) : Equiv.Perm D :=
  B.edge.symm.trans (((Equiv.sigmaCongrRight fun x => finRotate (B.n x)).prodCongr
    Equiv.boolNot).trans B.edge)

theorem shift_edge (B : Blocks site other) (x : I) (j : Fin (B.n x)) (b : Bool) :
    B.shift (B.edge (⟨x,j⟩,b)) = B.edge (⟨x,finRotate _ j⟩,!b) := by
  simp [shift]

theorem shift_site (B : Blocks site other) (e : D) : site (B.shift e) = site e := by
  obtain ⟨⟨⟨x,j⟩,b⟩, rfl⟩ := B.edge.surjective e
  simp only [B.shift_edge, B.site_eq]

theorem shift_color (B : Blocks site other) {col : D → Bool}
    (hc : ∀ i b, col (B.edge (i,b)) = b) (e : D) : col (B.shift e) = !(col e) := by
  obtain ⟨⟨⟨x,j⟩,b⟩, rfl⟩ := B.edge.surjective e
  simp only [B.shift_edge, hc]

private theorem last_of_not_lt {n : ℕ} (i : Fin n) (h : ¬i < finRotate n i) : i.val+1 = n := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have := (lt_finRotate_iff_ne_last i).not.mp h
    exact congrArg (fun j : Fin (n+1) => j.val+1) (not_not.mp this)

private theorem last_of_descent (B : Blocks site other) (x : I) (i : Fin (B.n x)) (b : Bool)
    (h : other (B.shift (B.edge (⟨x,i⟩,b))) < other (B.edge (⟨x,i⟩,b))) :
    i.val+1 = B.n x := by
  rw [B.shift_edge] at h
  exact last_of_not_lt i fun hi => h.not_ge (B.sorted _ _ _ hi _ _)

/-- At a given site and for a given incoming color, only the final pair can wrap. -/
theorem eq_of_descents (B : Blocks site other) {col : D → Bool}
    (hc : ∀ i b, col (B.edge (i,b)) = b) {a b : D} (hs : site a = site b)
    (he : col a = col b) (ha : other (B.shift a) < other a)
    (hb : other (B.shift b) < other b) : a = b := by
  obtain ⟨⟨⟨x,i⟩,c⟩, rfl⟩ := B.edge.surjective a
  obtain ⟨⟨⟨y,j⟩,d⟩, rfl⟩ := B.edge.surjective b
  simp only [B.site_eq] at hs
  simp only [hc] at he
  subst y; subst d
  have h1 := B.last_of_descent _ _ _ ha
  have h2 := B.last_of_descent _ _ _ hb
  obtain rfl : i = j := Fin.ext (by omega)
  rfl

end Blocks
end EG184.BI
