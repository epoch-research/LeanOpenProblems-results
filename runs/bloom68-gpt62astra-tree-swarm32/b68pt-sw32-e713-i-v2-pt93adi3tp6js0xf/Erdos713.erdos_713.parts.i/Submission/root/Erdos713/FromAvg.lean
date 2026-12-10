import Submission.Erdos713.GraphDensity

/-! Compatibility of the normalized graph oracle with an averaged clean-density lower bound. -/
open scoped Classical BigOperators
namespace E713.Fine
open RunKernel PPath Finset
variable {V W:Type*} [Fintype V] [Nonempty V] [DecidableEq V] [DecidableEq W]

abbrev HasAvgClean (k:ℕ) (P:GateK V) (S:Mat V) (pin:V→V→Finset W) (near:W→Finset V)
    (B J : ℕ) (emit touch out s I p:ℝ) :=
    0 ≤ emit → 0 ≤ touch → 0 ≤ out → 0 ≤ s →
    (∀a b u,0≤P a b u) → (∀a,∑g:Gate V, P a g.1 g.2≤1) → NN S → Rows S → (∀a b,S a b ≤ s) →
    (∀g:Gate V,(mr pin g).card ≤ B) → (∀w,(near w).card ≤ J) →
    (∀a (g:Gate V), 0<P a g.1 g.2 → Function.Injective (slot g) ∧ ∀w∈mr pin g,g.1∉near w) →
    (∀a c z,event (fun g:Gate V=>P a g.1 g.2) (fun g=>slot g c=z)≤emit) →
    (∀a w,a∉near w→event (fun g:Gate V=>P a g.1 g.2) (fun g=>w∈mr pin g)≤touch) →
    (∀a z,event (fun g:Gate V=>P a g.1 g.2) (fun g=>g.1=z)≤out) →
    ((𝔼 a,∑b,event (weight (fun _:Fin k=>P) S a b) (fun r=>contam pin near r a)) ≤ I) →
    (p ≤ 𝔼 a,𝔼 b,Fintype.card V * ∑r,weight (fun _:Fin k=>P) S a b r) →
    p-prefixPenalty k B J emit touch out s I ≤
      𝔼 a,𝔼 b,Fintype.card V * event (weight (fun _:Fin k=>P) S a b) (Good pin near a b)

lemma from_avg (k:ℕ) (P:GateK V) (S:Mat V) (pin:V→V→Finset W) (near:W→Finset V)
    (B J : ℕ) (emit touch out s I p:ℝ) (avg:HasAvgClean k P S pin near B J emit touch out s I p) :
    HasClean k S P pin near B J emit touch out s I p := by
  intro he ht ho hs hp hr hn hr' hm hw hj hsh hcell hmark hval hi hd
  have q := avg he ht ho hs hp hr hn hr' hm hw hj hsh hcell hmark hval
    (by rw [Fintype.expect_eq_sum_div_card]; exact hi) (by
      rw [scaled_average (fun x y=>∑r,weight (fun _:Fin k=>P) S y x r),sum_comm]
      simp only [sum_weight,mass_const]; exact hd)
  rw [scaled_average (fun x y=>event (weight (fun _:Fin k=>P) S y x) (Good pin near y x)),sum_comm] at q
  exact q

end E713.Fine
