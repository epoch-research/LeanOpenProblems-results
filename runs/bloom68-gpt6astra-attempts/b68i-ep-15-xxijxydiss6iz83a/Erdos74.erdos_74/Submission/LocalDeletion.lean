import Submission.Basic

/-!
# Bounded certificates for local deletion and compatibility

The deletion argument keeps an arbitrary initial set of ignored ordered edges.
This lets us spend one unit of the remaining budget without modifying the graph.
-/

namespace Erdos74Proof

universe u
variable {V : Type u}

/-- Size of a certificate that no deletion of at most `t` ordered edges works
locally on all vertex sets of cardinality at most `M`. -/
def certificateBound : ℕ → ℕ → ℕ
  | 0, M => M
  | t + 1, M => M + M * M * certificateBound t M

@[simp] theorem certificateBound_zero (M : ℕ) : certificateBound 0 M = M := rfl

@[simp] theorem certificateBound_succ (t M : ℕ) :
    certificateBound (t + 1) M = M + M * M * certificateBound t M := rfl

/-- If no extension of an initial ignored-edge set by at most `t` edges is
locally bipartite, one bounded vertex set witnesses failure for every such
extension. The parameter `M` stays fixed throughout the budget induction. -/
theorem exists_deletion_obstruction [DecidableEq V] (G : SimpleGraph V)
    (t M : ℕ) (Z₀ : Finset (V × V))
    (h : ¬ ∃ T : Finset (V × V), T.card ≤ t ∧ LocalBip G (Z₀ ∪ T) M) :
    ∃ S : Finset V, S.card ≤ certificateBound t M ∧
      ∀ T : Finset (V × V), T.card ≤ t → ¬ BipOn G (Z₀ ∪ T) (S : Set V) := by
  classical
  induction t generalizing Z₀ with
  | zero =>
      have hlocal : ¬ LocalBip G Z₀ M := by
        intro hlocal
        apply h
        exact ⟨∅, by simp, by simpa using hlocal⟩
      obtain ⟨S, hScard, hSbad⟩ :
          ∃ S : Finset V, S.card ≤ M ∧ ¬ BipOn G Z₀ (S : Set V) := by
        simpa only [LocalBip, not_forall, exists_prop] using hlocal
      refine ⟨S, by simpa using hScard, ?_⟩
      intro T hT
      have hTempty : T = ∅ := Finset.card_eq_zero.mp (by omega)
      simpa [hTempty] using hSbad
  | succ t ih =>
      have hlocal : ¬ LocalBip G Z₀ M := by
        intro hlocal
        apply h
        exact ⟨∅, by simp, by simpa using hlocal⟩
      obtain ⟨S₀, hS₀card, hS₀bad⟩ :
          ∃ S : Finset V, S.card ≤ M ∧ ¬ BipOn G Z₀ (S : Set V) := by
        simpa only [LocalBip, not_forall, exists_prop] using hlocal
      let A : Finset (V × V) :=
        (S₀ ×ˢ S₀).filter (fun e => G.Adj e.1 e.2 ∧ e ∉ Z₀)
      have hAcard : A.card ≤ M * M := by
        calc
          A.card ≤ (S₀ ×ˢ S₀).card := Finset.card_filter_le _ _
          _ = S₀.card * S₀.card := Finset.card_product _ _
          _ ≤ M * M := Nat.mul_le_mul hS₀card hS₀card
      have hbranch (e : V × V) :
          ∃ S : Finset V, S.card ≤ certificateBound t M ∧
            ∀ T : Finset (V × V), T.card ≤ t →
              ¬ BipOn G ((Z₀ ∪ {e}) ∪ T) (S : Set V) := by
        apply ih (Z₀ ∪ {e})
        rintro ⟨T, hTcard, hTlocal⟩
        apply h
        refine ⟨insert e T, ?_, ?_⟩
        · exact (Finset.card_insert_le e T).trans (Nat.add_le_add_right hTcard 1)
        · simpa only [Finset.union_assoc, Finset.singleton_union] using hTlocal
      choose W hWcard hWbad using hbranch
      let U : Finset V := S₀ ∪ A.biUnion W
      have hUcard : U.card ≤ certificateBound (t + 1) M := by
        calc
          U.card ≤ S₀.card + (A.biUnion W).card := Finset.card_union_le _ _
          _ ≤ M + A.card * certificateBound t M :=
            Nat.add_le_add hS₀card
              (Finset.card_biUnion_le_card_mul A W _ (fun e _ => hWcard e))
          _ ≤ M + (M * M) * certificateBound t M :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hAcard) M
          _ = certificateBound (t + 1) M := rfl
      refine ⟨U, hUcard, ?_⟩
      intro T hTcard hTbip
      have hS₀sub : (S₀ : Set V) ⊆ (U : Set V) := by
        intro v hv
        exact Finset.mem_union_left _ hv
      have hhit : ∃ e ∈ A, e ∈ T := by
        by_contra hno
        apply hS₀bad
        obtain ⟨c, hc⟩ := hTbip.mono_set hS₀sub
        refine ⟨c, ?_⟩
        intro v w hv hw hadj heZ₀
        apply hc hv hw hadj
        intro he
        rcases Finset.mem_union.mp he with he | he
        · exact heZ₀ he
        · apply hno
          refine ⟨(v, w), ?_, he⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hv, hw⟩, hadj, heZ₀⟩
      obtain ⟨e, heA, heT⟩ := hhit
      have hTerase : (T.erase e).card ≤ t := by
        have := Finset.card_erase_add_one heT
        omega
      have hWsub : (W e : Set V) ⊆ (U : Set V) := by
        intro v hv
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, heA, hv⟩)
      have hedges : (Z₀ ∪ {e}) ∪ T.erase e = Z₀ ∪ T := by
        rw [Finset.union_assoc, Finset.singleton_union, Finset.insert_erase heT]
      apply hWbad e (T.erase e) hTerase
      rw [hedges]
      exact hTbip.mono_set hWsub

/-- Bounded local certificates for deleting at most `t` ordered edges yield a
single deletion set that works on every vertex set of cardinality at most `M`. -/
theorem exists_local_deletion [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t M : ℕ)
    (h : ∀ S : Finset V, S.card ≤ certificateBound t M →
      ∃ E : Finset (V × V), E.card ≤ t ∧ BipOn G E (S : Set V)) :
    ∃ Z : Finset (V × V), Z.card ≤ t ∧ LocalBip G Z M := by
  classical
  by_contra hno
  have hno' : ¬ ∃ T : Finset (V × V), T.card ≤ t ∧ LocalBip G (∅ ∪ T) M := by
    simpa only [Finset.empty_union] using hno
  obtain ⟨S, hScard, hSbad⟩ := exists_deletion_obstruction G t M ∅ hno'
  obtain ⟨E, hEcard, hEbip⟩ := h S hScard
  exact hSbad E hEcard (by simpa only [Finset.empty_union] using hEbip)

/-- A locally bipartite deletion set has a subset whose monochromatic-edge
pattern is locally realizable, at the cost of a factor `2 ^ t` in the local
vertex bound. -/
theorem exists_compatible_subset [DecidableEq V] (G : SimpleGraph V)
    (Z : Finset (V × V)) (t L : ℕ) (hZ : Z.card ≤ t)
    (h : LocalBip G Z (2 ^ t * L)) :
    ∃ F : Finset (V × V), F ⊆ Z ∧ LocalCompatible G F L := by
  classical
  by_contra hno
  have hbad : ∀ F : Finset (V × V), F ⊆ Z →
      ∃ S : Finset V, S.card ≤ L ∧ ¬ CompatibleOn G F (S : Set V) := by
    intro F hF
    have hnot : ¬ LocalCompatible G F L := by
      intro hcompatible
      exact hno ⟨F, hF, hcompatible⟩
    simpa only [LocalCompatible, not_forall, exists_prop] using hnot
  choose! W hWcard hWbad using hbad
  let U : Finset V := Z.powerset.biUnion W
  have hUcard : U.card ≤ 2 ^ t * L := by
    calc
      U.card ≤ Z.powerset.card * L :=
        Finset.card_biUnion_le_card_mul Z.powerset W L
          (fun F hF => hWcard F (Finset.mem_powerset.mp hF))
      _ = 2 ^ Z.card * L := by rw [Finset.card_powerset]
      _ ≤ 2 ^ t * L :=
        Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by decide) hZ)
  obtain ⟨c, hc⟩ := h U hUcard
  let F : Finset (V × V) := Z.filter (fun e => c e.1 = c e.2)
  have hFZ : F ⊆ Z := Finset.filter_subset _ _
  have hcompatible : CompatibleOn G F (U : Set V) := by
    refine ⟨c, ?_⟩
    intro v w hv hw hadj
    constructor
    · intro hsame
      apply Finset.mem_filter.mpr
      refine ⟨?_, hsame⟩
      by_contra hnotZ
      exact hc hv hw hadj hnotZ hsame
    · intro he
      exact (Finset.mem_filter.mp he).2
  have hWsub : (W F : Set V) ⊆ (U : Set V) := by
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨F, Finset.mem_powerset.mpr hFZ, hv⟩
  exact hWbad F hFZ (hcompatible.mono_set hWsub)

end Erdos74Proof
