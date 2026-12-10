import Submission.Compiler713.Bare
import Submission.Rigidity713.CloneTools

/-! # Sharp-sequence lower bound for the actual capacity-28 singleton

The compiler is the literal ordinary graph `Compiler713.Bare.S`. Its fold
lemma gives two independently injective logical roles; `Bare.no_binary` then
excludes an incidence realization, without assuming point labels are disjoint
from poles. This yields an unconditional ordinary extremal number lower bound.
-/
open SimpleGraph Fintype
open scoped Classical
namespace Compiler713.Bare

private def pt : Fin 7 → Point := ![.A,.B,.C,.D,.P,.Q,.R]
private def ln : Fin 8 → Line := ![.abp,.cdp,.acq,.bdq,.adr,.bcr,.pq,.pr]
private theorem table : ∀ (p : Fin 7) (l : Fin 8), p ∈ Rigidity713.Bare.flags l →
    ∃ z : Port, group z=pt p ∧ carrier z=some (ln l) := by decide

/-- All sufficiently large finite binary fields give actual ordinary S-free hosts. -/
theorem binary_free {K : Type*} [Field K] [Fintype K] [CharP K 2] (hk : 56 < card K) :
    S.Free (Rigidity713.Clone.host 28 (Rigidity713.Binary.host K)) := by
  intro bad
  obtain ⟨p,l,hi,hj,hc⟩ := projected_B (G:=Rigidity713.Clone.host 28 (Rigidity713.Binary.host K)) (J:=Rigidity713.Binary.Inc (K:=K))
    (fun h h₁ h₂ h₃ h₄ => Rigidity713.Binary.line_unique h h₁ h₂ h₃ h₄)
    (fun e => e.2) bad
  apply Rigidity713.Bare.no_binary hk (⟨p ∘ pt, hi.comp (by decide)⟩)
    (⟨l ∘ ln, hj.comp (by decide)⟩)
  intro i j h
  obtain ⟨z,hz,hz'⟩ := table i j h
  change Rigidity713.Binary.Inc (p (pt i)) (l (ln j))
  simpa only [hz] using hc hz'

/-- Integral ordinary peak lower for each k≥6 (at all large dyadic fibre orders). -/
theorem extremal_dyadic (k : ℕ) (hk : 6 ≤ k) :
    28^2*(2^k)^2*(2^k-1) ≤ 2*extremalNumber (28*(2^k)^2) S :=
  Rigidity713.Clone.binary_lower S 28 k hk fun _K _ _ _ h => binary_free h

/-- An ordinary logical split-Fano copy is equivalent to a set of embeddings
of the actual template's two logical roles with mutually disjoint ranges. -/
theorem logical_iff {V : Type*} (G : SimpleGraph V) :
    Nonempty (Copy Rigidity713.B G) ↔ ∃ (pp : Point ↪ V) (ll : Line ↪ V),
      (∀ p j, pp p ≠ ll j) ∧ ∀ f j, carrier f = some j → G.Adj (pp (group f)) (ll j) := by
  let eP := Equiv.ofBijective pt (by decide)
  let eL := Equiv.ofBijective ln (by decide)
  have tab : ∀ z : Port, ∀ p l, pt p = group z → carrier z = some (ln l) →
      p ∈ Rigidity713.Bare.flags l := by decide
  rw [Rigidity713.Bare.copy_iff]
  constructor
  · rintro ⟨p,l,hsep,hinc⟩
    refine ⟨eP.symm.toEmbedding.trans p,eL.symm.toEmbedding.trans l,fun _ _ => hsep _ _, ?_⟩
    intro z j h
    apply hinc
    apply tab z
    · exact eP.apply_symm_apply _
    · exact h.trans (congrArg some (eL.apply_symm_apply _).symm)
  · rintro ⟨p,l,hsep,hinc⟩
    refine ⟨eP.toEmbedding.trans p,eL.toEmbedding.trans l,fun _ _ => hsep _ _, ?_⟩
    intro i j h
    obtain ⟨z,hz,hz'⟩ := table i j h
    change G.Adj (p (pt i)) (l (ln j))
    simpa only [hz] using hinc z _ hz'

/-- The singleton has at least two ordinary edges. -/
theorem two_le_edges : 2 ≤ S.edgeFinset.card := by
  let x : Node Point Line Port 14 57 := .hub .A
  let r : Node Point Line Port 14 57 := .bus .abpA (.corner false)
  let s : Node Point Line Port 14 57 := .bus .abpA (.corner true)
  have sub : ({r,s} : Finset _) ⊆ S.neighborFinset x := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl <;> apply (S.mem_neighborFinset _ _).mpr <;> exact Or.inl rfl
  have he : r ≠ s := by decide
  simpa [he] using (Finset.card_le_card sub).trans (S.degree_le_card_edgeFinset x)

/-- Canonical labeling on Fin, as in the extremal problem statement. -/
noncomputable def singleton := S.map (Fintype.equivFin (Node Point Line Port 14 57))
noncomputable def singletonIso : S ≃g singleton := Iso.map _ _

theorem singleton_bipartite : singleton.IsBipartite := by
  obtain ⟨c⟩ := bipartite
  exact ⟨c.comp singletonIso.symm.toHom⟩

theorem two_le_singleton_edges : 2 ≤ singleton.edgeFinset.card := by
  rw [← singletonIso.card_edgeFinset_eq]; exact two_le_edges

theorem extremal_dyadic_fin (k : ℕ) (hk : 6 ≤ k) :
    28^2*(2^k)^2*(2^k-1) ≤ 2*extremalNumber (28*(2^k)^2) singleton := by
  rw [← extremalNumber_congr_right singletonIso]; exact extremal_dyadic k hk

end Compiler713.Bare
