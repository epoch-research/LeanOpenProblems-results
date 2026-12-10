import Submission.Algebraic.BCSystems
import Submission.Algebraic.BCMonomials

/-! # Finite incidence patterns and realization by affine points

We use every pattern below fixed vertex and edge cutoffs (not a Hilbert scheme
or an abstract family of fibers). Only the vertex/edge budget matters. Distinct
vertices on opposite sides may have *identical* affine coordinates; the
interpolation hypothesis concerns distinct ordered **edge** points instead.
-/
namespace BC
open MvPolynomial Matrix Finset Fintype
open scoped Matrix
noncomputable section

abbrev Point (b : ℕ) (K : Type) := Fin b → K
abbrev Mons (b s : ℕ) := Box (Fin b ⊕ Fin b) (s*b)

def edgeValue {b s a : ℕ} {K : Type} [Field K] (c : Fin a × Mons b s → K)
    (x y : Point b K) (i : Fin a) : K :=
  ∑ m : Mons b s, aeval (Sum.elim x y) (feature m) * c (i,m)

/-- `v` host vertex slots, `e` distinct edge slots, ordered endpoint labels in
each row and one scalar coordinate label per copy. -/
abbrev Shapes (b s vmax emax : ℕ) := Σ v : Fin (vmax+1), Σ e : Fin (emax+1),
  (Fin e → Fin v × Fin v) × (Fin s → Fin v × Fin b)

abbrev Patterns (a b r s : ℕ) := {j : Shapes b s (s*(r+a)) (s*b) //
  b*j.1 ≤ b*r + a*j.2.1 ∧ j.2.1.val ≤ Fintype.card (Mons b s)}

abbrev vars {a b r s : ℕ} (j : Patterns a b r s) := Fin j.val.1 × Fin b
abbrev rows {a b r s : ℕ} (j : Patterns a b r s) := Fin j.val.2.1

def patternSystem {a b r s : ℕ} (j : Patterns a b r s) : MarkedSystem (vars j) (rows j) (Mons b s) s where
  mat e m := rename (Sum.elim (fun i ↦ ((j.val.2.2.1 e).1,i)) (fun i ↦ ((j.val.2.2.1 e).2,i))) (feature m)
  marks i := X (j.val.2.2.2 i)

/-- An actual finite configuration. We relabel its vertices and edges with
`Fin` only when exhibiting one of the fixed patterns. -/
structure Config (b s : ℕ) (K : Type) where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  pos : V → Point b K
  edge : E → V × V
  mark : Fin s → V × Fin b

attribute [instance] Config.fv Config.fe

def Config.input {b s : ℕ} {K : Type} (W : Config b s K) (e : W.E) :=
  Sum.elim (W.pos (W.edge e).1) (W.pos (W.edge e).2)

/-- Concrete data sufficient to realize a marked tuple. In particular, the
count of used vertices includes the roots, not just the nonroots. -/
def Config.Good {a b s : ℕ} {K : Type} [Field K] (W : Config b s K) (r : ℕ)
    (c : Fin a × Mons b s → K) (z : Fin s → K) : Prop :=
  card W.V ≤ s*(r+a) ∧ card W.E ≤ s*b ∧ b*card W.V ≤ b*r + a*card W.E ∧
  Function.Injective W.input ∧ (∀ i, W.pos (W.mark i).1 (W.mark i).2 = z i) ∧
  ∃ l : Fin a → K, ∀ e, edgeValue c (W.pos (W.edge e).1) (W.pos (W.edge e).2) = l

/-- From a marked tuple in an actual finite incidence to a member of the fixed
finite family. Full row rank follows from multivariate interpolation. -/
theorem Config.exists_pattern {a b r s : ℕ} {K : Type} [Field K] {W : Config b s K}
    {c : Fin a × Mons b s → K} {z : Fin s → K} (h : W.Good r c z) :
    ∃ j : Patterns a b r s, (patternSystem j).Realizes c z := by
  classical
  obtain ⟨hv,he,hbud,hinj,hz,l,hlev⟩ := h
  let V := equivFin W.V
  let E := equivFin W.E
  let edge (e : Fin (card W.E)) := (V (W.edge (E.symm e)).1, V (W.edge (E.symm e)).2)
  let mark (i : Fin s) := (V (W.mark i).1, (W.mark i).2)
  let j₀ : Shapes b s (s*(r+a)) (s*b) := ⟨⟨card W.V, by omega⟩,⟨card W.E,by omega⟩,edge,mark⟩
  have hs := featureMatrix_surjective W.input hinj (d := s*b) (by omega)
  obtain ⟨u,_⟩ := exists_pivot _ hs
  let j : Patterns a b r s := ⟨j₀,hbud,card_le_of_embedding u⟩
  let v : vars j → K := fun q ↦ W.pos (V.symm q.1) q.2
  use j,v,l
  have hem (e : rows j) (m : Mons b s) : aeval v ((patternSystem j).mat e m) = aeval (W.input (E.symm e)) (feature m) := by
    rw [patternSystem, aeval_rename]
    congr 2
    funext k; cases k <;> simp [Config.input, v, j, j₀, edge]
  refine ⟨?_,?_,?_⟩
  · have h := featureMatrix_surjective (W.input ∘ E.symm) (hinj.comp E.symm.injective) (d := s*b) (by simpa using (show card W.E - 1 ≤ s*b by omega))
    have eM : (patternSystem j).mat.map (aeval v) = (fun e m ↦ aeval (W.input (E.symm e)) (feature m)) := by
      ext e m; exact hem e m
    rw [eM]; exact h
  · intro i e
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, hem, edgeValue, Config.input] using congrFun (hlev (E.symm e)) i
  · intro i
    simpa [patternSystem, v, j, j₀, mark] using hz i

/-- **Affine incidence bound**. Given only actual finite affine configurations
on the full `s`-grid and the balanced union budget, the same integer graph
polynomials work for all sufficiently large primes. -/
theorem uniform_affine_grid (a b r s : ℕ) (hs : b*r + a + 1 < s) :
    ∃ c : Fin a × Mons b s → ℤ, ∃ D N : ℕ, ∀ p > N, [Fact p.Prime] → ∀ B : Finset (ZMod p),
      (∀ z : Fin s → ZMod p, (∀ i, z i ∈ B) → ∃ W : Config b s (ZMod p),
        W.Good r (fun i ↦ (c i : ZMod p)) z) → B.card ≤ D := by
  classical
  have hd (j : Patterns a b r s) : card (vars j) + card (Fin a)*(card (Mons b s) - card (rows j)) + card (Fin a) + 1 < card (Fin a)*card (Mons b s) + s := by
    simp only [vars, rows, card_prod, Fintype.card_fin]
    have hsum := congrArg (a*·) (Nat.sub_add_cancel j.property.2)
    rw [Nat.mul_add] at hsum
    have hcomm := Nat.mul_comm j.val.1.val b
    have := j.property.1
    omega
  obtain ⟨c,D,N,h⟩ := uniform_system_grid (fun j : Patterns a b r s ↦ patternSystem j) hd
  refine ⟨c,D,N,?_⟩
  intro p hp _ B cover
  apply h p hp B
  intro z hz
  obtain ⟨W,hW⟩ := cover z hz
  exact W.exists_pattern hW

end
end BC
