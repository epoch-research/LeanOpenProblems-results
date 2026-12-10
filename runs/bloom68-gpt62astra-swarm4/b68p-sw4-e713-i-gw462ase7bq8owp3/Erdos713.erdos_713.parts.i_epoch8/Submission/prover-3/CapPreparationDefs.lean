import Submission.CapTemplate

/-! Local witnesses and sampled root-screen API for the characteristic-selector graph. -/

namespace Cap713.Sample

open SimpleGraph Finset
open scoped Classical

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
noncomputable def pool {n : ℕ} (G : Graph n) (x y : Fin n) := G.neighborFinset x ∩ G.neighborFinset y
noncomputable def code {n : ℕ} (G : Graph n) (x y : Fin n) := if x=y then 0 else (pool G x y).card
abbrev evenPos (v : Pos) : Prop := v.2.val % 2 = 0

/-- Local certificate for an injective E test. `label` indexes the pure columns by `.inl`,
then the full, left, right and auxiliary vertex at 0,1,2,3 of the right summand. -/
abbrev LocalIdx := Fin (t-1) ⊕ Fin 4
structure Local {n : ℕ} (G : Graph n) (p q : Fin n) where
  label : LocalIdx ↪ Fin n
  pureP : ∀ i, G.Adj p (label (.inl i))
  pureQ : ∀ i, G.Adj q (label (.inl i))
  fullP : G.Adj p (label (.inr 0))
  fullQ : G.Adj q (label (.inr 0))
  leftP : G.Adj p (label (.inr 1))
  rightQ : G.Adj q (label (.inr 2))
  auxF : G.Adj (label (.inr 3)) (label (.inr 0))
  auxL : G.Adj (label (.inr 3)) (label (.inr 1))
  auxR : G.Adj (label (.inr 3)) (label (.inr 2))
  freshP : ∀ i, label i ≠ p
  freshQ : ∀ i, label i ≠ q

noncomputable def validAux {n : ℕ} (G : Graph n) (p q l : Fin n) : Finset (Fin n) :=
  univ.filter fun r => ∃ w : Local G p q, w.label (.inr 0) = l ∧ w.label (.inr 3) = r

noncomputable def hot {n : ℕ} (G : Graph n) (τ : ℝ) (v : Fin n) : Finset (Fin n) :=
  insert v (univ.filter (fun u => τ*Real.sqrt n ≤ (code G v u : ℝ)))

noncomputable def poolHot {n : ℕ} (G : Graph n) (τ : ℝ) (x y : Fin n) : Finset (Fin n) :=
  (pool G x y).biUnion (hot G τ)

/-- Even and odd index of a cross-pair in canonical order. -/
abbrev Ev := {v : Pos // evenPos v}
abbrev Od := {v : Pos // ¬ evenPos v}

/-- The clean sampling assertion only puts screened pools on truly different unordered root pairs. -/
structure Screen {n : ℕ} (G : Graph n) (R : Fin n → Fin n → Prop) (τ : ℝ)
    (assist : Fin n → Finset (Fin n)) where
  pos : Pos ↪ Fin n
  star : Fin 6 ↪ Fin n
  star_ne : ∀ j a, star j ≠ pos a
  star_adj : ∀ j p, p ∈ block ⟨j.val,by omega⟩ → G.Adj (pos (starPos j p)) (star j)
  badAdj : ∀ i j, ¬G.Adj (pos i) (pos j)
  allRel : ∀ i : Ev, ∀ j : Od, R (pos i.val) (pos j.val)
  sep : ∀ (i k : Ev) (j l : Od), (i,j) ≠ (k,l) →
    Disjoint (poolHot G τ (pos i.val) (pos j.val)) (poolHot G τ (pos k.val) (pos l.val))
  outside : ∀ (i : Ev) (j : Od) s, star s ∉ poolHot G τ (pos i.val) (pos j.val)
  helper_sep : ∀ i k : Ev, i ≠ k → Disjoint (assist (pos i.val)) (assist (pos k.val))
  helper_pts : ∀ i : Ev, ∀ k, pos k ∉ assist (pos i.val)
  helper_star : ∀ i : Ev, ∀ j, star j ∉ assist (pos i.val)
  helper_nbr : ∀ i : Ev, ∀ j : Od, ∀ z ∈ assist (pos i.val), ¬ G.Adj (pos j.val) z

end Cap713.Sample
