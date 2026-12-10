import Submission.BasicLemmas
import Submission.Metric
import Submission.ShortWalk
import Submission.Certificate
import Submission.Annulus
import Submission.Bounds

/-!
# The supported-transversal induction

A finite edge-deletion bipartition either gives a supported independent
odd-cycle transversal or a bounded finite obstruction. The induction works on
an arbitrary vertex type; finiteness is needed only for the final corollary,
to obtain an initial finite edge-deletion set.
-/

namespace E74

open SimpleGraph

universe u
variable {V : Type u}

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- A bounded finite induced subgraph requiring at least `k ≥ 2` edge deletions. -/
def Witness (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (s : Finset V),
    2 ≤ k ∧ s.card ≤ obstructionBound k ∧ ¬ HasCut (on G (s : Set V)) (k - 1)

/-- A witness in a subgraph remains a witness in the ambient graph. -/
private theorem witness_mono {G H : SimpleGraph V} (hGH : G ≤ H)
    (hG : Witness G) : Witness H := by
  obtain ⟨k, s, hk, hs, hcut⟩ := hG
  refine ⟨k, s, hk, hs, ?_⟩
  intro h
  exact hcut (h.mono (on_mono_graph hGH (s : Set V)))

private theorem supported_of_bip (G : SimpleGraph V) (S : Set V) (r : ℕ)
    (hG : Bip G) : Supported G S r := by
  refine ⟨∅, Set.empty_subset _, ?_, ?_⟩
  · intro x y hx
    exact False.elim hx
  · simpa only [Set.compl_empty, on_univ] using hG

/-- Deleting one endpoint of a single unordered pair suffices, even if the
pair is diagonal or is not an edge of the graph. The support radius is zero. -/
private theorem supported_singleton (G : SimpleGraph V) (e : Sym2 V) (r : ℕ)
    (hF : BipOff G {e}) : Supported G (ends {e} : Set V) r := by
  classical
  induction e using Sym2.inductionOn with
  | _ x y =>
    refine ⟨{x}, ?_, ?_, ?_⟩
    · intro v hv
      have hvx : v = x := Set.mem_singleton_iff.mp hv
      subst v
      exact self_mem_near (left_mem_ends_of_mem (x := x) (y := y) (by simp))
    · intro v w hv hw hvw
      have hvx : v = x := Set.mem_singleton_iff.mp hv
      have hwx : w = x := Set.mem_singleton_iff.mp hw
      subst v
      subst w
      exact G.loopless.irrefl x hvw
    · obtain ⟨c, hc⟩ := bipOff_iff.mp hF
      refine ⟨c, ?_⟩
      intro v w hvw
      apply hc hvw.1
      intro he
      have hp : s(v, w) = s(x, y) := Finset.mem_singleton.mp he
      have hx : x ∈ s(v, w) := by
        rw [hp]
        exact Sym2.mem_mk_left x y
      rcases Sym2.mem_iff.mp hx with hx | hx
      · exact hvw.2.1 (Set.mem_singleton_iff.mpr hx.symm)
      · exact hvw.2.2 (Set.mem_singleton_iff.mpr hx.symm)

/-- Failure of a smaller cut in the ball yields a finite certificate. Only
nonisolated vertices need to be intrinsically near the finite anchor set. -/
private theorem witness_of_ball_no_cut (G : SimpleGraph V) (S : Finset V) (b : ℕ)
    (hb : 2 ≤ b) (hS : S.card ≤ 2 * b)
    (hnot : ¬ HasCut (on G (near G (S : Set V) (radius b))) (b - 1)) :
    Witness G := by
  classical
  let Q := on G (near G (S : Set V) (radius b))
  have hcover : ∀ x y, Q.Adj x y → x ∈ near Q (S : Set V) (radius b) := by
    intro x y hxy
    exact (adj_on_ball_endpoints_intrinsic hxy).1
  have hwalk : ∀ D : Finset (Sym2 V), D.card < b →
      ∃ v, ∃ w : (Q.deleteEdges (D : Set (Sym2 V))).Walk v v,
        Odd w.length ∧ w.length ≤ walkBound b := by
    intro D hD
    have hnotD : ¬ BipOff Q D := by
      intro h
      exact hnot ⟨D, by omega, h⟩
    obtain ⟨v, w, hodd, hlen⟩ :=
      short_odd_loop_after_delete Q S (radius b) D hcover hnotD
    refine ⟨v, w, hodd, hlen.trans ?_⟩
    have hsmall : S.card + 2 * D.card + 1 ≤ 4 * b + 1 := by omega
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_left (4 * (radius b + 1)) hsmall) 1
  obtain ⟨s, hs, hcut⟩ := certificate Q (walkBound b) b (by omega) hwalk
  refine ⟨b, s, hb, hs, ?_⟩
  intro h
  exact hcut (h.mono (on_mono_graph (on_le G _) (s : Set V)))

private theorem supported_or_witness_aux (b : ℕ) :
    ∀ (G : SimpleGraph V) (F : Finset (Sym2 V)), F.card = b → BipOff G F →
      Witness G ∨ Supported G (ends F : Set V) (radius b) := by
  classical
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro G F hcard hF
    by_cases hb0 : b = 0
    · have hF0 : F = ∅ := Finset.card_eq_zero.mp (hcard.trans hb0)
      subst F
      exact Or.inr (supported_of_bip G _ _ (bipOff_empty.mp hF))
    by_cases hb1 : b = 1
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (hcard.trans hb1)
      exact Or.inr (supported_singleton G e (radius b) hF)
    have hb : 2 ≤ b := by omega
    let S := ends F
    let Q := on G (near G (S : Set V) (radius b))
    by_cases hQ : HasCut Q (b - 1)
    · obtain ⟨D, hDcard, hD⟩ := hQ
      obtain ⟨d, _, hzero, hd, hnear⟩ := exists_levels G (S : Set V) (radius b)
      have hball : near G (S : Set V) (radius b) = {v | d v ≤ radius b} := by
        ext v
        exact hnear (radius b) le_rfl v
      have hD' : BipOff (on G {v | d v ≤ radius b}) D := by
        simpa only [Q, hball] using hD
      let m := 2 * (b - 1) + 3
      let w := radius (b - 1) + 3
      have hR : radius b = m * w := by
        simpa only [Nat.sub_add_cancel (show 1 ≤ b by omega)] using radius_succ (b - 1)
      have hendsD : (ends D).card < m := by
        have hh := card_ends_le D
        dsimp [m]
        omega
      obtain ⟨i, hi, hgap⟩ := clean_block (ends D) d m w hendsD
      let t := i * w + 1
      let r := t + radius (b - 1) + 1
      have ht : 1 ≤ t := by dsimp [t]; omega
      have htr : t ≤ r := by dsimp [r]; omega
      have hrblock : r + 1 = (i + 1) * w := by
        dsimp [r, t, w]
        ring
      have hrR : r + 1 ≤ radius b := by
        rw [hrblock, hR]
        exact Nat.mul_le_mul_right w (by omega)
      have hgap' : ∀ v ∈ ends D, d v < t ∨ r + 1 < d v := by
        intro v hv
        simpa only [t, hrblock] using hgap v hv
      obtain ⟨A, Z, D_A, hzeroA, hAlevel, hZlevel, hZ, hsep,
        hDAcard, hDA, hDAlevel, hDAA, _⟩ :=
        annular_separator G d (radius b) t r (@hd) ht htr hrR D hD' hgap'
      have hDAlt : D_A.card < b := by omega
      rcases ih D_A.card hDAlt (on G A) D_A rfl hDA with hW | hSupp
      · exact Or.inl (witness_mono (on_le G A) hW)
      · obtain ⟨J, hJnear, hJ, hin⟩ := hSupp
        have hJA : J ⊆ A := hJnear.trans (near_on_subset hDAA)
        have hRAD : radius D_A.card ≤ radius (b - 1) := radius_mono (by omega)
        have hanchors : ∀ s ∈ (ends D_A : Set V), d s ≤ t - 1 := by
          intro s hs
          have hh := hDAlevel s hs
          omega
        have hJlevel : ∀ v ∈ J, d v + 2 ≤ r := by
          intro v hv
          have hh := near_transfer_bound_on d hd hanchors (hJnear hv)
          dsimp [r]
          omega
        have hSA : (S : Set V) ⊆ A := by
          intro v hv
          exact hzeroA ((hzero v).mpr hv)
        have hout : Bip (on G (A ∪ Z)ᶜ) := by
          apply hF.bip_on_compl_ends.mono (on_mono_set G ?_)
          intro v hv hvs
          exact hv (Or.inl (hSA hvs))
        obtain ⟨hunion, hcomp⟩ :=
          annular_glue_of_level_gap (@hd) hJA hJ hZ hJlevel hZlevel hsep hin hout
        refine Or.inr ⟨J ∪ Z, ?_, hunion, hcomp⟩
        intro v hv
        apply (hnear (radius b) le_rfl v).mpr
        rcases hv with hv | hv
        · have hh := hJlevel v hv
          omega
        · rcases hZlevel hv with hh | hh <;> omega
    · apply Or.inl
      apply witness_of_ball_no_cut G S b hb ?_ hQ
      simpa only [S, hcard] using card_ends_le F

/-- Every finite edge-deletion bipartition yields either a bounded finite
obstruction or an independent odd-cycle transversal near its endpoints.
No finiteness hypothesis on the vertex type is needed. -/
theorem supported_or_witness (G : SimpleGraph V) (F : Finset (Sym2 V))
    (hF : BipOff G F) :
    Witness G ∨ Supported G (ends F : Set V) (radius F.card) :=
  supported_or_witness_aux F.card G F rfl hF

/-- A finite graph with no bounded finite obstruction is three-colorable. -/
theorem colorable_three_of_no_witness (G : SimpleGraph V) [Finite V]
    (h : ¬ Witness G) : G.Colorable 3 := by
  obtain ⟨_, F, _, hF⟩ := exists_hasCut G
  exact ((supported_or_witness G F hF).resolve_left h).colorable_three

end E74
