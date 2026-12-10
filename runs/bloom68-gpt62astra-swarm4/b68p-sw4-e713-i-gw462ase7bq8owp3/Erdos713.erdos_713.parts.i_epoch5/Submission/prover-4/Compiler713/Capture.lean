import Submission.Compiler713.CaptureBudget
import Submission.Compiler713.ExcellentCapture

/-! # An actual fixed-degree macroscopic relation captures almost every common set

The graph and its degree bound are independent of the chosen subset of high
ports. The opposite terminal can have any degree. Both unweighted pairs and
lost wedges are controlled by the displayed `1+codegree` weight. -/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713.Bare
set_option maxHeartbeats 1400000
universe v

private theorem idem {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) (X : Finset V) :
    cliqueFails G (macroGraph G 5120 m) X = failedPairs G 5120 m X := by
  ext z
  simp only [cliqueFails,failedPairs,mem_filter]

private theorem small_count {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) (X : Finset V) :
    (cliqueFails G (macroGraph G 5120 m) X).card ≤ (Pinned.openPairs G 57 5000 X).card +
        (Pinned.lowNonopenPairs G 57 5000 10240 X).card + 10240*m*∑p,G.degree p := by
  rw [idem]
  have h := failedPairs_le G 57 5000 5120 m X (by decide)
  rw [show 2*5120 = 10240 by decide] at h
  exact h

private theorem cut_mass {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) (X : Finset V) (R : ℕ) :
    (∑z∈cliqueFails G (macroGraph G 5120 m) X,co G z) ≤ R*(cliqueFails G (macroGraph G 5120 m) X).card + Pinned.tail G R := by
  rw [idem]
  exact failedMass_le_cut G 5120 m R X

/-- Main capture theorem, with the canonical `Jgamma` rather than just an
existential graph. All graph sizes, including the host-dependent integer
ceiling in `Jgamma`, use the same γ, degree ceiling L and order cutoff N. -/
theorem Jgamma_uniform (D η ε : ℝ) (hD : 0<D) (hη : 0<η) (hε : 0<ε) :
    ∃ γ : ℝ, 0<γ ∧ ∃ L N : ℕ, ∀ {V : Type v} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], S.Free G → N≤Fintype.card V →
      (∀p,(G.degree p:ℝ)≤D*Real.sqrt (Fintype.card V)) →
      let J := Jgamma G 5120 γ
      ∀ [_dj : DecidableRel J.Adj], J.maxDegree≤L ∧ ∀ X : Finset V,
        (∀ p∈X,(14+η)*(Fintype.card V:ℝ)≤(G.degree p:ℝ)^2) →
        ((∑z∈cliqueFails G J X,(1+co G z)):ℝ)≤ε*(Fintype.card V:ℝ)^2 := by
  obtain ⟨γ,hγ,L,N,H⟩ := capture_budget.{v} D η ε hD hη hε
  use γ,hγ,L,N
  intro V _ _ G _ free hn cap J dj
  let m := ⌈γ*Real.sqrt (Fintype.card V)⌉₊
  obtain ⟨cut,j⟩ := H G free hn cap
  obtain ⟨deg,good⟩ := @j J dj (fun r => @macroGraph_degree_mul_le V _ _ G _ 5120 m dj cut r)
    (small_count G m) (cut_mass G m)
  exact ⟨@SimpleGraph.maxDegree_le_of_forall_degree_le V J _ dj L deg,good⟩

/-- Existential extraction interface. The bound on J is an actual degree bound;
no local sparse-fibre or UI hypothesis is passed in. -/
theorem capture_uniform (D η ε : ℝ) (hD : 0<D) (hη : 0<η) (hε : 0<ε) :
    ∃ γ : ℝ, 0<γ ∧ ∃ L N : ℕ, ∀ {V : Type v} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], S.Free G → N≤Fintype.card V →
      (∀p,(G.degree p:ℝ)≤D*Real.sqrt (Fintype.card V)) →
      ∃ J : SimpleGraph V, J.maxDegree≤L ∧
        (∀ ⦃r s⦄, J.Adj r s → γ*Real.sqrt (Fintype.card V)≤(co G (r,s):ℝ)) ∧
        ∀ X : Finset V, (∀ p∈X,(14+η)*(Fintype.card V:ℝ)≤(G.degree p:ℝ)^2) →
          ((∑z∈cliqueFails G J X,(1+co G z)):ℝ)≤ε*(Fintype.card V:ℝ)^2 := by
  obtain ⟨γ,hγ,L,N,H⟩ := Jgamma_uniform.{v} D η ε hD hη hε
  use γ,hγ,L,N
  intro V _ _ G _ free hn cap
  let J := Jgamma G 5120 γ
  let dj : DecidableRel J.Adj := fun a b => Classical.propDecidable _
  obtain ⟨deg,okay⟩ := H G free hn cap (_dj:=dj)
  exact ⟨J,deg,fun _ _ h => ((Jgamma_adj G).mp h).2.1,okay⟩

/-- For all vertices high, the error is stated as an ordinary weighted filter
of ordered distinct host pairs, precisely the raw statistic in the cluster
extraction. Uses the caller's chosen finite graph adjacency instance. -/
theorem capture_all_uniform (D η ε : ℝ) (hD : 0<D) (hη : 0<η) (hε : 0<ε) :
    ∃ γ : ℝ, 0<γ ∧ ∃ L N : ℕ, ∀ {V : Type v} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], S.Free G → N≤Fintype.card V →
      (∀p,(G.degree p:ℝ)≤D*Real.sqrt (Fintype.card V)) →
      (∀p,(14+η)*(Fintype.card V:ℝ) ≤ (G.degree p:ℝ)^2) →
      ∃ J : SimpleGraph V, J.maxDegree≤L ∧
        (∀ ⦃r s⦄, J.Adj r s → γ*Real.sqrt (Fintype.card V) ≤ ((G.neighborFinset r ∩ G.neighborFinset s).card:ℝ)) ∧
        ((∑ z : V×V with z.1≠z.2 ∧
          ¬(↑(G.neighborFinset z.1 ∩ G.neighborFinset z.2):Set V).Pairwise J.Adj,
          (G.neighborFinset z.1 ∩ G.neighborFinset z.2).card : ℕ):ℝ) ≤ ε*(Fintype.card V:ℝ)^2 := by
  obtain ⟨γ,hγ,L,N,H⟩ := capture_uniform.{v} D η ε hD hη hε
  use γ,hγ,L,N
  intro V _ _ G _ free hn cap high
  obtain ⟨J,hL,hj,ok⟩ := H G free hn cap
  refine ⟨J,hL,hj,?_⟩
  have f := ok univ (fun p _ => high p)
  have bound : (∑z∈cliqueFails G J univ,co G z) ≤ ∑z∈cliqueFails G J univ,(1+co G z) :=
    sum_le_sum fun _ _ => Nat.le_add_left ..
  have left : ((∑z∈cliqueFails G J univ,co G z:ℕ):ℝ) ≤ ε*(Fintype.card V:ℝ)^2 :=
    (Nat.cast_le.mpr bound).trans (by simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_one] using f)
  simpa only [cliqueFails,Finset.mem_univ,true_and] using left

end Compiler713.Bare
