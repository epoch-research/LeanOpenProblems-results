import FormalConjecturesUtil

/-! A finite affine query in a labelled three-role realization. Each role can
be numbered independently, and no two labels of the control role coincide in
the residue abscissa. A sparse theorem for rational scores with bounded control
multiplicity, applied to degree one and control multiplicity one, supplies `Law`. -/
namespace Erdos104.LinearQuery
open Finset

universe uP uK
structure Model (P : Type*) (Hit : P→P→Prop) (d a b c m : ℕ) where
  center : Fin m ↪ P
  A : Fin a ↪ P
  B : Fin b ↪ P
  C : Fin c ↪ P
  fa : Fin m→Fin a
  fb : Fin m→Fin b
  fc : Fin m→Fin c
  sepAB : ∀i j,A i ≠ B j
  sepAC : ∀i j,A i ≠ C j
  sepBC : ∀i j,B i ≠ C j
  hitA : ∀e, Hit (center e) (A (fa e))
  hitB : ∀e, Hit (center e) (B (fb e))
  hitC : ∀e, Hit (center e) (C (fc e))
  capAC : ∀i j,(univ.filter (fun e=>fa e=i ∧ fc e=j)).card ≤ d
  capBC : ∀i j,(univ.filter (fun e=>fb e=i ∧ fc e=j)).card ≤ d

/-- A dense affine query is forbidden uniformly in the coefficient field, which
may have larger cardinality (and universe) than the real data in a row. -/
def Law.{p,k} (P : Type p) (Hit : P→P→Prop) (d : ℕ) : Prop :=
  ∀j:ℕ,∃N:ℕ,∀n,N≤n → ∀{a b c m:ℕ},a≤n → b≤n → c≤n →
    ∀ (Y : Model P Hit d a b c m) {K : Type k} [Field K] [CharZero K]
      (sA bA : Fin a→K) (sB bB : Fin b→K) (x : Fin c→K), Function.Injective x →
        (∀e,sA (Y.fa e)≠sB (Y.fb e)) →
        (∀e,sA (Y.fa e)*x (Y.fc e)+bA (Y.fa e)=sB (Y.fb e)*x (Y.fc e)+bB (Y.fb e)) →
        j*m ≤ n^2
end Erdos104.LinearQuery
