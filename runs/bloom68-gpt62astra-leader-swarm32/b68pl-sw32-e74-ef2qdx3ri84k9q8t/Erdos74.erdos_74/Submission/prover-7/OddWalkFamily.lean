import Submission.WalkHit
import Submission.FiniteObstruction

/-! # Finite families of bounded odd closed walks and hitting sets -/

open SimpleGraph
namespace Erdos74
variable {V : Type*}

structure ShortOddLoop (G : SimpleGraph V) (L : ℕ) where
  v : V
  p : G.Walk v v
  hlen : p.length ≤ L
  hodd : Odd p.length

variable {G : SimpleGraph V} {L t : ℕ}
namespace ShortOddLoop
noncomputable def edges (w : ShortOddLoop G L) : Finset (Sym2 V) := by
  classical
  exact w.p.edges.toFinset

@[simp] theorem mem_edges {w : ShortOddLoop G L} {e : Sym2 V} :
    e ∈ w.edges ↔ e ∈ w.p.edges := by
  classical
  simp [edges]

theorem card_edges_le (w : ShortOddLoop G L) : w.edges.card ≤ L := by
  classical
  calc
    w.edges.card ≤ w.p.edges.length := w.p.edges.toFinset_card_le
    _ = w.p.length := w.p.length_edges
    _ ≤ L := w.hlen
end ShortOddLoop

theorem shortOddFamily_local {f : ℕ → ℕ}
    (hloc : ∀ S : Finset V, ∃ D : Finset (Sym2 V), D.card ≤ f S.card ∧
      ∀ v (p : G.Walk v v), (∀ x ∈ p.support, x ∈ S) → Odd p.length →
        ∃ e ∈ p.edges, e ∈ D)
    (hf : ∀ n, n ≤ (L + 1) ^ (t + 2) → f n ≤ t)
    (F : Finset (ShortOddLoop G L)) (hF : F.card ≤ (L + 1) ^ (t + 1)) :
    ∃ D : Finset (Sym2 V), D.card ≤ t ∧ ∀ w ∈ F, ∃ e ∈ ShortOddLoop.edges w, e ∈ D := by
  classical
  let support := fun (w : ShortOddLoop G L) ↦ w.p.support.toFinset
  let S := F.biUnion support
  have hs : S.card ≤ (L + 1) ^ (t + 2) := calc
    S.card ≤ F.card * (L + 1) := Finset.card_biUnion_le_card_mul F support (L + 1) fun w _ ↦ by
      apply (w.p.support.toFinset_card_le).trans
      rw [w.p.length_support]
      exact Nat.add_le_add_right w.hlen 1
    _ ≤ (L + 1) ^ (t + 1) * (L + 1) := Nat.mul_le_mul_right _ hF
    _ = _ := (pow_succ _ _).symm
  obtain ⟨D, hD, hhit⟩ := hloc S
  refine ⟨D, hD.trans (hf _ hs), ?_⟩
  intro w hw
  obtain ⟨e, he, heD⟩ := hhit w.v w.p (fun x hx ↦
    Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hx⟩) w.hodd
  exact ⟨e, ShortOddLoop.mem_edges.mpr he, heD⟩

theorem oddHitter {f : ℕ → ℕ}
    (hloc : ∀ S : Finset V, ∃ D : Finset (Sym2 V), D.card ≤ f S.card ∧
      ((G.deleteEdges (D : Set _)).induce (S : Set V)).IsBipartite)
    (hf : ∀ n, n ≤ (L + 1) ^ (t + 2) → f n ≤ t) :
    ∃ D : Finset (Sym2 V), D.card ≤ t ∧
      ∀ v (p : (G.deleteEdges (D : Set _)).Walk v v), p.length ≤ L → ¬ Odd p.length := by
  have hfam := shortOddFamily_local (G := G) (f := f) (fun S ↦ by
    obtain ⟨D, hd, hbi⟩ := hloc S
    exact ⟨D, hd, fun _ p hs ho ↦ meets_of_odd_supported G _ _ hbi p hs ho⟩) hf
  obtain ⟨D, hd, meets⟩ := smallHitter ShortOddLoop.edges L t ShortOddLoop.card_edges_le hfam
  refine ⟨D, hd, noShortOdd_of_hits G _ _ ?_⟩
  intro v p hl ho
  obtain ⟨e, he, heD⟩ := meets ⟨v,p,hl,ho⟩
  exact ⟨e, ShortOddLoop.mem_edges.mp he, heD⟩

end Erdos74
