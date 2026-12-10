import Submission.Framework
namespace Apex571
open SimpleGraph Finset

def connection {W : Type} {m : ℕ} (p : Chain W (m+3)) : Chain W (m+1) :=
  seg p 1 (m+1) (by omega)
def firstB {W : Type} {m : ℕ} (p : Chain W (m+3)) := connection p 0
def lastB {W : Type} {m : ℕ} (p : Chain W (m+3)) := connection p (Fin.last (m+1))
def via {W : Type} {m : ℕ} (p : Chain W (m+3)) (i : Fin m) := connection p i.succ.castSucc

structure Routing {W : Type} (m : ℕ) (G : SimpleGraph W) (s t : W) where
  P : Finset (Chain W (m+3))
  valid : ∀ p ∈ P, IsPath G p ∧ p 0 = s ∧ p (Fin.last (m+3)) = t
  roles : ∀ p ∈ P, ∀ q ∈ P, firstB p ≠ lastB q
  offBranch : ∀ p ∈ P, ∀ i, ∀ q ∈ P, via p i ≠ firstB q ∧ via p i ≠ lastB q
  offOther : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ i h, via p i ≠ via q h
  pair : ∀ p ∈ P, ∀ q ∈ P, firstB p = firstB q → lastB p = lastB q → p = q

end Apex571
