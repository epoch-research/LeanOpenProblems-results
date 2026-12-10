import Submission.MarkRows
import Submission.StaticMarked

/-! # Marked germ observation contract for both unary role fields -/
noncomputable section
open Filter
namespace Erdos104.StaticCatalog
open RaggedScalars StaticMarked
open scoped Erdos104.RaggedScalars Polynomial.Bivariate
section Unary
variable {J I k L : Type} [Field k] [Field L] [Algebra k L]
    (V : Ultrafilter J) (π : J → I) (A : J → k) (σ₀ : k ≃+* k) (σ : L ≃+* L) (x : I → L)

abbrev CoeffField := small (V.map π) (fun _ => (algebraMap k L).fieldRange)
local notation "ι" => algebraMap k L
local notation "U" => V.map π
local notation "O" => CoeffField (k:=k) (L:=L) V π

/-- A unary polynomial from the marked single-square case, before any coefficient spreading. -/
def One : Prop := ∃ P : O[X][Y], Irreducible P ∧ P.natDegree ≤ 1 ∧
  evalPair P (row V (ι ∘ A)) (row V (ι ∘ σ₀ ∘ A))=0 ∧
  evalPair P (row U x) (row U (σ ∘ x))=0

/-- The menu has one global slot shared by the original and reflected hit. -/
def Two (u : UField U L) : Prop := ∃ P : O[X][Y], Irreducible P ∧ P.natDegree ≤ 3 ∧
  evalPair P (row V (ι ∘ A)) (row V (ι ∘ σ₀ ∘ A))=0 ∧ ∃ i : Fin 3,
    evalPair P (row U x) (![row U (σ ∘ x),u.map σ,u.map σ+4/(row U x-u)] i)=0 ∧
    evalPair P u (![u.map σ,row U (σ ∘ x),row U (σ ∘ x)+4/(u-row U x)] i)=0

end Unary

section Rows
variable {k L : Type} [Field k] [Field L] [Algebra k L] {E B C : ℕ → Type}
    (A : Sigma E → k) (b : ∀ n, E n → B n) (c : ∀ n, E n → C n)
    (x : Sigma B → L) (y : Sigma C → L) (q : Sigma E → L) (σ₀ : k ≃+* k) (σ : L ≃+* L)

local notation "PB" => MarkRows.proj b
local notation "PC" => MarkRows.proj c
local notation "ι" => algebraMap k L
/-- The complete joint two-flip alternative, still in the original marked field:
no representative sections and no centered-coordinate hypothesis. -/
def Both (V : Ultrafilter (Sigma E)) : Prop :=
  ∃ (u : UField (V.map PB) L) (v : UField (V.map PC) L),
    row (V.map PB) x ≠ u ∧ row (V.map PC) y ≠ v ∧
    row V (x ∘ PB)+lift V PB u = row V (y ∘ PC)+lift V PC v ∧
    (let Z := row V (ι ∘ A) + row V (y ∘ PC) - lift V PB u - row V q;
      Z * Z.map σ = 1) ∧
    Two V PB A σ₀ σ x u ∧ Two V PC A σ₀ σ y v

/-- Complete unrolled field alternative. The two branch-specific polynomials do
not live in a fictitious common coefficient field: each is over its own unary field. -/
def FirstCase (V : Ultrafilter (Sigma E)) : Prop := One V PB A σ₀ σ x ∨ One V PC A σ₀ σ y ∨
    Both A b c x y q σ₀ σ V

end Rows
end Erdos104.StaticCatalog
