import FormalConjecturesUtil

/-! Data supplied by preprocessing between distinct parts of a vertex partition. -/
set_option linter.style.openClassical false
open scoped Classical BigOperators

namespace EG.Pools

universe u v
variable {V : Type u} {K : Type v}

noncomputable def undir (E : Finset (V × V)) : Finset (Sym2 V) :=
  E.image fun e ↦ s(e.1, e.2)

noncomputable def pairTypes (L : Finset K) : Finset (Sym2 K) := L.sym2.filter (¬ ·.IsDiag)

@[simp] theorem mem_pairTypes_mk (x z : K) (L : Finset K) : s(x,z) ∈ pairTypes L ↔
    (x ∈ L ∧ z ∈ L) ∧ x ≠ z := by simp [pairTypes]

/-- `ord t` consists of oriented edges in the canonical direction attached to label pair `t`.
Each trimmed edge belongs to exactly one `star Q` (target label) and touches a center in
`center Q` (of a *different* label). The final budget counts records, not distinct vertices. -/
structure Data (G : SimpleGraph V) (lab : V → K) (L : Finset K) (k Z : ℕ) where
  ord : Sym2 K → Finset (V × V)
  star : K → Finset (Sym2 V)
  center : K → Finset V
  count : (∑ Q ∈ L, (center Q).card) ≤ Z
  oriented : ∀ t e, e ∈ ord t → t ∈ pairTypes L ∧
    G.Adj e.1 e.2 ∧ lab e.1 = t.out.1 ∧ lab e.2 = t.out.2
  bal_fst : ∀ t x, ((ord t).filter (fun e ↦ e.1 = x)).card * k ≤ (ord t).card
  bal_snd : ∀ t x, ((ord t).filter (fun e ↦ e.2 = x)).card * k ≤ (ord t).card
  star_ends : ∀ Q e, e ∈ star Q → Q ∈ L ∧ ∃ c ∈ center Q, ∃ y,
    lab c ∈ L ∧ lab c ≠ Q ∧ lab y = Q ∧ G.Adj c y ∧ e = s(c,y)
  centers_out : ∀ Q c, c ∈ center Q → lab c ∈ L ∧ lab c ≠ Q
  star_disj : ∀ {Q R}, Q ≠ R → Disjoint (star Q) (star R)
  star_not_ord : ∀ t Q, Disjoint (star Q) (undir (ord t))
  cover : ∀ ⦃x y⦄, G.Adj x y → lab x ∈ L → lab y ∈ L → lab x ≠ lab y →
    s(x,y) ∈ undir (ord s(lab x,lab y)) ∨ ∃ Q ∈ L, s(x,y) ∈ star Q

end EG.Pools
