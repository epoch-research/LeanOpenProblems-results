import Submission.EdgeConflict
import Submission.ThetaFamilySharpUpper

/-!
# An all-length theta bound under *global* edge-conflict control

This is a separate, stronger hypothesis than local conflict boundedness.
A globally bounded conflict relation can be thinned to a constant-fraction
subgraph with no conflicts at all; the existing uncolored sharp theta
upper bound then applies.  This file does not claim that global boundedness
follows from the local condition in the robust-orbit problem.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ThetaGlobalConflict

open E571EdgeConflict E571ThetaFamily E571ThetaFamilySharpUpper

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (R : Sym2 V → Sym2 V → Prop)

/-- Unlike local boundedness, this bounds all conflicting physical edges
for each fixed edge, regardless of their location. -/
noncomputable def GloballyBounded (q : ℕ) : Prop :=
  ∀ e ∈ G.edgeFinset, ((G.edgeFinset).filter fun f => R e f).card ≤ q

/-- Keep the edges of `G` that lie in a specified finite set. -/
noncomputable def edgeSubset (S : Finset (Sym2 V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ s(x,y) ∈ S
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    simpa only [Sym2.eq_swap] using h.2⟩
  loopless := ⟨by intro x h; exact G.irrefl h.1⟩

theorem edgeSubset_le (S : Finset (Sym2 V)) : edgeSubset G S ≤ G := by
  intro x y h
  exact h.1

/-- The filtered subgraph has exactly the prescribed physical edges. -/
theorem edgeFinset_edgeSubset (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) :
    (edgeSubset G S).edgeFinset = S := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨(G.mem_edgeFinset).mp (hS h), h⟩

/-- Under the stronger global hypothesis, delete all conflicts while
retaining at least a `1/(q+1)` fraction of the edges. -/
theorem exists_large_conflict_free_subgraph (q : ℕ) (hsym : Std.Symm R)
    (hglobal : GloballyBounded G R q) :
    ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, H ≤ G ∧
      G.edgeFinset.card ≤ (q+1)*H.edgeFinset.card ∧
      ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → ¬ R e f := by
  classical
  obtain ⟨S, hS, hfree, hsize⟩ :=
    exists_large_independent_subset G.edgeFinset R q hsym hglobal
  let H := edgeSubset G S
  have hHcard : H.edgeFinset.card = S.card := by
    rw [show H = edgeSubset G S from rfl, edgeFinset_edgeSubset G S hS]
  refine ⟨H, inferInstance, edgeSubset_le G S, ?_, ?_⟩
  · simpa [hHcard, Nat.mul_comm] using hsize
  · intro e he f hf hef
    have he' : e ∈ S := by
      have hm : e ∈ H.edgeFinset := (H.mem_edgeFinset).mpr he
      simpa [H, edgeFinset_edgeSubset G S hS] using hm
    have hf' : f ∈ S := by
      have hm : f ∈ H.edgeFinset := (H.mem_edgeFinset).mpr hf
      simpa [H, edgeFinset_edgeSubset G S hS] using hm
    exact hfree e he' f hf' hef

/-- A clean subgraph cannot contain an ordinary copy of `F` when the host
has no edge-clean copy of `F`. -/
theorem free_of_clean_subgraph {U : Type*} (F : SimpleGraph U) (H : SimpleGraph V)
    (hle : H ≤ G)
    (hclean : ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → ¬ R e f)
    (hfree : ¬ CleanCopy F G R) : F.Free H := by
  intro hc
  obtain ⟨f⟩ := hc
  let i : SimpleGraph.Copy H G := SimpleGraph.Copy.ofLE H G hle
  apply hfree
  refine ⟨i.comp f, ?_⟩
  intro a b c d hab hcd hne
  change s(f a,f b) ≠ s(f c,f d) at hne
  change ¬ R s(f a,f b) s(f c,f d)
  exact hclean s(f a,f b) ((H.mem_edgeSet).mpr (f.toHom.map_adj hab))
    s(f c,f d) ((H.mem_edgeSet).mpr (f.toHom.map_adj hcd)) hne

/-- Explicit coefficient in the global-conflict all-length bound. -/
def globalConstant (k p q : ℕ) : ℕ := (q+1)^k * edgePowerConstant k p

/-- The already formalized uncolored theta bound transfers under the
*stronger global* edge-conflict hypothesis, for every length. -/
theorem edges_power_le (k : ℕ) (hk : 2 ≤ k) (p q : ℕ) (hp : 0 < p)
    (hsym : Std.Symm R) (hglobal : GloballyBounded G R q)
    (hfree : ¬ CleanCopy (theta k hk p) G R) :
    G.edgeFinset.card^k ≤ globalConstant k p q * (Fintype.card V)^(k+1) := by
  classical
  obtain ⟨H, hHdec, hle, hsize, hclean⟩ :=
    exists_large_conflict_free_subgraph G R q hsym hglobal
  letI : DecidableRel H.Adj := hHdec
  have hfreeH : (theta k hk p).Free H := free_of_clean_subgraph G R _ H hle hclean hfree
  have hpH := E571ThetaFamilySharpUpper.edges_power_le H k hk p hp hfreeH
  calc
    _ ≤ ((q+1)*H.edgeFinset.card)^k := Nat.pow_le_pow_left hsize k
    _ = (q+1)^k * H.edgeFinset.card^k := Nat.mul_pow _ _ _
    _ ≤ (q+1)^k * (edgePowerConstant k p * (Fintype.card V)^(k+1)) :=
      Nat.mul_le_mul_left _ hpH
    _ = _ := by simp only [globalConstant]; ring

/-- Real-power form of the all-length result with global conflict control. -/
theorem edges_le_rpow (k : ℕ) (hk : 2 ≤ k) (p q : ℕ) (hp : 0 < p)
    (hsym : Std.Symm R) (hglobal : GloballyBounded G R q)
    (hfree : ¬ CleanCopy (theta k hk p) G R) :
    (G.edgeFinset.card : ℝ) ≤ (globalConstant k p q : ℝ) *
      (Fintype.card V : ℝ)^(1 + 1/(k : ℝ)) := by
  have h := E571CompleteBipartiteUpper.le_rpow_of_integral_power_bound
    G.edgeFinset.card (Fintype.card V) k (k+1) (globalConstant k p q)
    (by omega) (edges_power_le G R k hk p q hp hsym hglobal hfree)
  simpa only [E571ThetaFamily.integral_exponent k hk] using h

end E571ThetaGlobalConflict
