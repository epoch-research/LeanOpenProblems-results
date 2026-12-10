import Submission.Erdos713.PrefixPorts
import Submission.Erdos713.InitialAggregate

/-! Conversion from a finite clean-prefix estimate to usable graph-level data. -/
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
namespace E713.Fine
open RunKernel PPath Finset
variable {V W:Type*} [Fintype V] [Nonempty V] [DecidableEq V] [DecidableEq W]

abbrev GateK (V:Type*) := V → V → (V×V×V) → ℝ

def prefixPenalty (k B J:ℕ) (emit touch out s I:ℝ) : ℝ :=
  k * (4*(1+4*(k:ℝ))*emit + (k*B)*touch + (k*B)*(J*out)) + s*(4*(k:ℝ)+1+k*B*J) + I

/-- The clean-prefix lemma, expressed solely in the native run and gate variables. -/
abbrev HasClean (k:ℕ) (S:Mat V) (P:GateK V) (pin:V→V→Finset W) (near:W→Finset V)
    (B J:ℕ) (emit touch out s I p:ℝ) :=
    0 ≤ emit → 0 ≤ touch → 0 ≤ out → 0 ≤ s →
    (∀a b u,0≤P a b u) → (∀a,∑g:Gate V, P a g.1 g.2 ≤ 1) → NN S → Rows S → (∀a b, S a b ≤ s) →
    (∀g:Gate V,(mr pin g).card ≤ B) → (∀w,(near w).card ≤ J) →
    (∀a (g:Gate V),0<P a g.1 g.2 → Function.Injective (slot g) ∧ ∀w∈mr pin g,g.1∉near w) →
    (∀a c z,event (fun g:Gate V=>P a g.1 g.2) (fun g=>slot g c=z)≤emit) →
    (∀a w,a∉near w→event (fun g:Gate V=>P a g.1 g.2) (fun g=>w∈mr pin g)≤touch) →
    (∀a z,event (fun g:Gate V=>P a g.1 g.2) (fun g=>g.1=z)≤out) →
    ((∑a,∑b,event (weight (fun _:Fin k=>P) S a b) (fun r=>contam pin near r a))/Fintype.card V ≤ I) →
    (p ≤ total (mass P^k*S)/Fintype.card V) →
    p-prefixPenalty k B J emit touch out s I ≤
      (∑a,∑b,event (weight (fun _:Fin k=>P) S a b) (Good pin near a b))/Fintype.card V

/-- Computes the unnormalized final loss from the graph parameters. Here `B` is the maximum
size of a near set (or its transpose), and a single pin has at most `2q` marks. -/
noncomputable def graphPenalty (k q B K h : ℕ) (Δ : ℝ) : ℝ := prefixPenalty k (2*(2*q)) B
  ((1+3*(K:ℝ))*(1/Δ)) ((2*(K:ℝ))*((h/Δ)+((h:ℝ)+B)/Δ)) (1/Δ) (1/Δ)
  (k*(2*(K:ℝ)*((2*q:ℕ):ℝ)*B*(1/Δ)))


end E713.Fine
