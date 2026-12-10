import Submission.E713.Core
/-! # Common data for the rounding of almost intercalate-complete squares -/
namespace E713
open Finset Filter
open scoped Classical Topology
structure LatinInput (n : ℕ) where
  row : Fin n → Equiv.Perm (Fin n)
  col : Fin n → Equiv.Perm (Fin n)

noncomputable def LatinInput.cellErr {n : ℕ} (L : LatinInput n) : ℝ :=
  ((univ.filter (fun p : Fin n × Fin n => L.row p.1 p.2 ≠ L.col p.2 p.1)).card : ℝ) / (n : ℝ)^2

noncomputable def LatinInput.swapErr {n : ℕ} (L : LatinInput n) : ℝ :=
  ((univ.filter (fun p : Fin n × Fin n × Fin n =>
    let f := (L.row p.1).trans (L.row p.2.1).symm
    f (f p.2.2) ≠ p.2.2)).card : ℝ) / (n : ℝ)^3

end E713
