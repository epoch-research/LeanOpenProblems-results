import Submission.CFSEdgeDeletion

/-!
# Decreasing-rank simple paths

A purely finite descent argument. The step condition is local, while the output
is a genuine vertex-simple `SimpleGraph.Walk` with exact support/edge avoidance.
-/

namespace CFS

open SimpleGraph

variable {V : Type*}

/-- A decreasing-rank successor rule gives a simple path to the root. Every
noninitial vertex other than the root lies in the specified reservoir `U`. -/
theorem exists_path_of_rank (G : SimpleGraph V) (root : V) (rank : V → ℕ)
    (good : V → Prop) (U : Finset V) (E : Finset (Sym2 V))
    (hroot : good root)
    (hstep : ∀ v, good v → v ≠ root →
      ∃ w, good w ∧ rank w < rank v ∧ G.Adj v w ∧
        (w = root ∨ w ∈ U) ∧ s(v, w) ∉ E)
    (v : V) (hv : good v) :
    ∃ p : G.Walk v root,
      p.IsPath ∧ p.length ≤ rank v ∧
      (∀ z ∈ p.support, good z ∧ rank z ≤ rank v ∧
        (z = v ∨ z = root ∨ z ∈ U)) ∧
      (∀ e ∈ p.edges, e ∉ E) := by
  classical
  have aux : ∀ n v, rank v ≤ n → good v →
      ∃ p : G.Walk v root,
        p.IsPath ∧ p.length ≤ rank v ∧
        (∀ z ∈ p.support, good z ∧ rank z ≤ rank v ∧
          (z = v ∨ z = root ∨ z ∈ U)) ∧
        (∀ e ∈ p.edges, e ∉ E) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hvn hvg
      by_cases hvr : v = root
      · subst v
        refine ⟨Walk.nil, Walk.IsPath.nil, Nat.zero_le _, ?_, ?_⟩
        · intro z hz
          have hz' : z = root := by simpa using hz
          subst z
          exact ⟨hroot, le_rfl, Or.inl rfl⟩
        · simp
      · obtain ⟨w, hwg, hwlt, hadj, hwU, he⟩ := hstep v hvg hvr
        obtain ⟨p, hpath, hlen, hsupp, hedges⟩ :=
          ih (rank w) (hwlt.trans_le hvn) w le_rfl hwg
        have hvnot : v ∉ p.support := by
          intro hmem
          have := (hsupp v hmem).2.1
          omega
        refine ⟨p.cons hadj, hpath.cons hvnot, ?_, ?_, ?_⟩
        · simp only [Walk.length_cons]
          omega
        · intro z hz
          rw [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact ⟨hvg, le_rfl, Or.inl rfl⟩
          · obtain ⟨hzg, hzrank, hzU⟩ := hsupp z hz
            refine ⟨hzg, hzrank.trans hwlt.le, ?_⟩
            rcases hzU with rfl | hzr | hzU
            · exact Or.inr hwU
            · exact Or.inr (Or.inl hzr)
            · exact Or.inr (Or.inr hzU)
        · intro e he'
          rw [Walk.edges_cons, List.mem_cons] at he'
          rcases he' with rfl | he'
          · exact he
          · exact hedges e he'
  exact aux (rank v) v le_rfl hv

end CFS
