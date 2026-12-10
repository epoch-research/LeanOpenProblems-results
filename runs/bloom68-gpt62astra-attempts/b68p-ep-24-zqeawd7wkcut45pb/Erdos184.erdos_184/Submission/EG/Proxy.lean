import Submission.EG.One
import Submission.EG.ProxyPieces
import Submission.EG.ProxyLedger

/-! # One aggregate proxy for a single core

Private contacts keep their vertices. Every other contact is represented at
one aggregate and decoded by its exterior endpoint. For any later quotient
partition the lift uses one atom per input occurrence and exactly the supply
edges spent by the indexed router. -/
namespace EG
namespace Proxy
open Route

private theorem supply_disjoint {B L T : VSet} {E F W : Edges}
    (dL : Disjoint L B) (dT : Disjoint T B) (onE : On B E) (crossF : Across L B F) (onW : On T W) :
    Disjoint (W ∪ F) E := by
  apply Finset.disjoint_left.mpr
  intro e he hin
  induction e using Sym2.inductionOn with
  | _ x y =>
    rcases Finset.mem_union.mp he with hw | hf
    · exact Finset.disjoint_left.mp dT (onW hw).1 (onE hin).1
    · rcases crossF hf with ⟨hx, _⟩ | ⟨hy, _⟩
      · exact Finset.disjoint_left.mp dL hx (onE hin).1
      · exact Finset.disjoint_left.mp dL hy (onE hin).2.1

private theorem lift {B L Z : VSet} {E F Q O : Edges} {p : ℕ} {port : ℕ → ℕ}
    {h b : ℝ} {s m D len : ℕ} (g : Geometry B L Z F Q p port)
    (imageEq : Q.image (decode p port) = O) (inj : (Q : Set Edge).InjOn (decode p port))
    (dis : Disjoint O E) (exp : Expands E B h) (hs : B.card ≤ s) (hm : F.card ≤ m)
    (deg : ∀ v ∈ B \ Z, (nbr F v L).card ≤ D) (budget : Budget h s m D 1 Z.card len) (cov : Cover Q b) :
    ∃ U ⊆ E, Expands (E \ U) B (3*h/4) ∧ Cover (O ∪ U) b := by
  classical
  obtain ⟨n, hb, a, d⟩ := parts_of_cover cov
  let K := Finset.univ.filter fun i : Fin n => Nonempty (Visit p (a i))
  let c (i : K) : Visit p (a i.val) := Classical.choice (Finset.mem_filter.mp i.prop).2
  obtain ⟨r⟩ := route_indexed exp hs budget (demand d g c hm deg)
  refine ⟨r.used, r.used_inside.trans (Finset.filter_subset ..), r.leftover, ?_⟩
  have atom (i : Fin n) : Atom ((a i).image (decode p port) ∪ credit K r.paths i) := by
    by_cases hi : i ∈ K
    · simpa only [credit, dif_pos hi] using
        (c ⟨i,hi⟩).lift_atom g (d.sub i) (k := key K ⟨i,hi⟩) (r.valid ⟨i,hi⟩)
    · have idle : ¬ Nonempty (Visit p (a i)) := fun ht => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      simpa only [credit, dif_neg hi, Finset.union_empty] using idle_atom g (d.sub i) (d.atom i) idle
  exact (lifted_parts d _ inj imageEq dis r atom).cover (by simpa only [Fintype.card_fin] using hb)

end Proxy

/-- Relabel regular shell edges at a single aggregate, with zero additive
piece cost and the router's `3*h/4` residual expansion. -/
theorem proxyLift : HasProxyLift := by
  classical
  intro B L Z E F h s m D len dis hs zB onE exp crossF hm deg one budget
  by_cases hreg : (B \ Z).Nonempty
  · obtain ⟨p, hp⟩ := hreg
    obtain ⟨port, J, crossJ, hc, unpack⟩ := Proxy.quotient hp dis crossF one
    refine ⟨insert p Z, J, Finset.insert_subset_iff.mpr ⟨Finset.sdiff_subset hp, zB⟩, crossJ, hc, ?_, ?_⟩
    · exact_mod_cast Finset.card_insert_le p Z
    · intro T W ht hW b cov
      obtain ⟨g, imageEq, inj⟩ := unpack T W ht hW
      simpa only [add_zero] using Proxy.lift g imageEq inj (Proxy.supply_disjoint dis ht onE crossF hW)
        exp hs hm deg budget cov
  · -- No regular vertex (in particular the core itself can be empty).
    have hBZ : B ⊆ Z := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hreg)
    obtain rfl : B = Z := Finset.Subset.antisymm hBZ zB
    refine ⟨B, F, Finset.Subset.rfl, crossF, le_rfl, by linarith, ?_⟩
    intro T W ht hW b cov
    refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · rw [Finset.sdiff_empty]; exact Cores.expands_mono exp (by linarith [budget.pos])
    · simpa only [Finset.union_empty, add_zero] using cov

end EG
