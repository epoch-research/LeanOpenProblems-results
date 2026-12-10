import Submission.LatinClean
import Submission.LatinPerm
import Submission.LatinClosure
import Submission.LatinRound

/-! A densely filled Latin rectangle obeying the complete-quadrangle rule has
alphabet size close to the order of a finite elementary abelian two-group. -/

namespace Erdos713.Latin
open Finset
variable {X : Type*} [Fintype X] [Nonempty X]
local notation "n" => Fintype.card X

theorem power_of_small_errors (p : X → Equiv.Perm X) (ok : X → Finset X) (hv : Valid p ok)
    {h : ℕ} (hh : holes ok ≤ h) (hσ : selfErr p ≤ 4*h) (hc : commErr p ≤ 12*h*n)
    (hd : 10^14 * h ≤ n^2) : ∃ e : ℕ, 9*n ≤ 10*2^e ∧ 9*2^e ≤ 10*n := by
  obtain ⟨_,q,_,hq⟩ := approximate_closure_via_row p ok hv
  have hE : (∑ s, cost p q (p s)) ≤ 39*n*h := calc
    _ ≤ 3*(commErr p + n*holes ok) := hq
    _ ≤ 3*(12*h*n+n*h) := by gcongr
    _ = _ := by ring
  obtain ⟨S,hS,hs,hi,hc'⟩ := exists_clean_labels p ok hv _ hh hσ hE hd
  exact round_system p q S hS hs hi hc'

theorem power_of_table (L : X → X → Option X) (hr : RowUnique L) (hc : ColUnique L)
    (hrect : Intercalate L) (hd : 10^14 * missingCells L ≤ n^2) :
    ∃ e : ℕ, 9*n ≤ 10*2^e ∧ 9*2^e ≤ 10*n := by
  obtain ⟨p,ok,hv,hh,hσ,hc'⟩ := table_to_almost_commuting L hr hc hrect
  exact power_of_small_errors p ok hv hh.le hσ hc' hd

theorem power_of_triples (T : Finset (X × X × X))
    (hcell : ∀ i A s t, (i,A,s) ∈ T → (i,A,t) ∈ T → s=t)
    (hr : ∀ i A B s, (i,A,s) ∈ T → (i,B,s) ∈ T → A=B)
    (hc : ∀ A i j s, (i,A,s) ∈ T → (j,A,s) ∈ T → i=j)
    (hrect : ∀ a b A B s t u, (a,A,s) ∈ T → (b,B,s) ∈ T →
      (a,B,t) ∈ T → (b,A,u) ∈ T → t=u)
    (hd : 10^14 * (n^2 - T.card) ≤ n^2) : ∃ e : ℕ, 9*n ≤ 10*2^e ∧ 9*2^e ≤ 10*n := by
  obtain ⟨p,ok,hv,hh,hσ,hc'⟩ := triples_to_almost_commuting T hcell hr hc hrect
  exact power_of_small_errors p ok hv hh.le hσ hc' hd
end Erdos713.Latin
