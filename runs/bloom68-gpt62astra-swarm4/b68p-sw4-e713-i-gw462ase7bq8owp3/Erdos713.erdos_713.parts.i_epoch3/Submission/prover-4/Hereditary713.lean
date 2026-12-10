import Submission.HereditaryMass713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # The finite hereditary `O(n√n)` cap for the actual one-sided detector
`hereditary_cap` is the finite-order statement, with witness `500050`.
`induced_finset_cap` and `induced_cap_of_fin` allow an arbitrary ambient vertex
universe. The proof is independent of book stability, peeling, and W.
-/
namespace Erdos713.OneSide
open Finset SimpleGraph Hereditary
open scoped Classical
noncomputable section
variable {V : Type*}

private def triple (p : P) : Tri L :=
  let f (i : Port) := (slot p i).getD (.inl .A)
  (f 0,f 1,f 2)

private theorem covered : ∀ p l, inc p l → l = (triple p).1 ∨ l = (triple p).2.1 ∨ l = (triple p).2.2 := by decide

/-- A finite oriented density condition, on any chosen set in the host,
suffices for an actual copy of `F` (physical labels, not color classes). -/
theorem copy_of_robust_mass {G : SimpleGraph V} {s : Finset V}
    (h : 103834*s.card^5 < (rowMass s (Robust G))^3) : Nonempty (Copy F G) := by
  have coef : (Fintype.card P + Fintype.card L)^3 + Fintype.card L = 103834 := by decide
  obtain ⟨C,_,hC⟩ := drc_assign s (Robust G) triple (coef ▸ h)
  apply of_robust C; intro p l hinc
  rcases covered p l hinc with rfl|rfl|rfl
  · exact (hC p).1
  · exact (hC p).2.1
  · exact (hC p).2.2

/-- Directed mass in *any* finite vertex set, in a possibly infinite host. -/
theorem hereditary_mass {G : SimpleGraph V} (hf : F.Free G) (s : Finset V) :
    (mass G s s : ℝ) ≤ 1000100 * vol s := by
  have strong_bound : (mass (strong G 4000) s s : ℝ) ≤ 1000000*vol s := by
    by_contra! hover
    obtain ⟨t,_,ht⟩ := robust_mass_of_strong s hover
    exact hf (copy_of_robust_mass ((Nat.mul_le_mul_right _ (by decide : 103834 ≤ 200000)).trans_lt ht))
  have hsum : (mass (strong G 4000) s s : ℝ) + mass (weak G 4000) s s = mass G s s := by
    exact_mod_cast mass_split G 4000 s s
  linarith [weak_bound G s]

/-- Uniform explicit edge bound on every finite vertex type, including empty
ones. The instance for the edge set is supplied by the caller. -/
theorem finite_edge_cap [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (hf : F.Free G) :
    (G.edgeFinset.card : ℝ) ≤ 500050 * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) := by
  have hm := hereditary_mass hf univ
  have compat (a b : Fintype G.edgeSet) : (@SimpleGraph.edgeFinset V G a).card = (@SimpleGraph.edgeFinset V G b).card :=
    congrArg (fun t => (@SimpleGraph.edgeFinset V G t).card) (Subsingleton.elim a b)
  have edges : mass G univ univ = 2*G.edgeFinset.card :=
    (mass_univ_eq G).trans (congrArg (2*·) (compat _ _))
  rw [edges] at hm
  simp only [vol,card_univ,Nat.cast_mul,Nat.cast_ofNat] at hm
  nlinarith only [hm]

/-- Standalone finite hereditary cap for the graph from `OneSideLock713`. -/
theorem hereditary_cap : ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} (G : SimpleGraph (Fin N)),
    F.Free G → (G.edgeFinset.card : ℝ) ≤ C * (N : ℝ) * Real.sqrt N := by
  refine ⟨500050,by norm_num,?_⟩; intro N G hf
  simpa only [Fintype.card_fin] using finite_edge_cap G hf

/-- General relabeling adapter for a cap proved only on `Fin n`. The ambient
type itself can be infinite; only the chosen induced vertex type is finite. -/
theorem induced_cap_of_fin {C : ℝ}
    (hcap : ∀ {n : ℕ} (H : SimpleGraph (Fin n)), F.Free H → (H.edgeFinset.card : ℝ) ≤ C*(n:ℝ)*Real.sqrt n)
    {G : SimpleGraph V} (hf : F.Free G) (U : Set V) [Fintype U] [Fintype (G.induce U).edgeSet] :
    ((G.induce U).edgeFinset.card : ℝ) ≤ C*(Fintype.card U : ℝ)*Real.sqrt (Fintype.card U) := by
  let e := (G.induce U).overFinIso (n := Fintype.card U) rfl
  have freeU : F.Free (G.induce U) := fun ⟨f⟩ => hf ⟨(Embedding.induce U).toCopy.comp f⟩
  rw [e.card_edgeFinset_eq]
  exact hcap _ ((free_congr_right e).mp freeU)

/-- Hereditary version indexed by an actual finset of ambient vertices. -/
theorem induced_finset_cap {G : SimpleGraph V} (hf : F.Free G) (s : Finset V)
    [Fintype (G.induce (↑s : Set V)).edgeSet] :
    ((G.induce (↑s : Set V)).edgeFinset.card : ℝ) ≤ 500050*(s.card:ℝ)*Real.sqrt s.card := by
  have hc {n : ℕ} (H : SimpleGraph (Fin n)) (h : F.Free H) : (H.edgeFinset.card : ℝ) ≤ 500050*(n:ℝ)*Real.sqrt n :=
    by simpa only [Fintype.card_fin] using finite_edge_cap H h
  have n : Fintype.card (↑s : Set V) = s.card := by
    rw [← Nat.card_eq_fintype_card]; change Nat.card ↥s = _; simp
  simpa only [n] using induced_cap_of_fin hc hf (↑s : Set V)

end
end Erdos713.OneSide
