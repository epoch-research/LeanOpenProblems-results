import Submission.Core

/-!
# Finite branching certificates for non-repairability

If, for every candidate repair of at most `k` edges, its failure is witnessed by
at most `b` vertices, then a single bounded-size vertex set witnesses the
failure of *all* such repairs. Each branch adds one of the pairs of vertices
in the preceding witness to the set of required deletions.
-/

open SimpleGraph
namespace E74

private def branchSize (b : ℕ) : ℕ → ℕ
  | 0 => b
  | d+1 => b + (b+1).choose 2 * branchSize b d

private theorem branchAux {V : Type*} (G : SimpleGraph V) (b k : ℕ)
    (hfail : ∀ D : Finset (Sym2 V), D.card ≤ k →
      ∃ W : Finset V, W.card ≤ b ∧ ¬ Patch G W D)
    (d : ℕ) : ∀ D : Finset (Sym2 V), D.card + d = k →
      ∃ W : Finset V, W.card ≤ branchSize b d ∧
        ∀ E : Finset (Sym2 V), D ⊆ E → E.card ≤ k → ¬ Patch G W E := by
  classical
  induction d with
  | zero =>
    intro D hD
    obtain ⟨W, hW, hn⟩ := hfail D (by omega)
    refine ⟨W, hW, fun E hDE hE => ?_⟩
    rwa [Finset.eq_of_subset_of_card_le hDE (by omega : E.card ≤ D.card)] at hn
  | succ d ih =>
    intro D hD
    obtain ⟨W, hW, hn⟩ := hfail D (by omega)
    let P := W.sym2 \ D
    have hP : ∀ e ∈ P, (insert e D).card + d = k := by
      intro e he
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp he).2]
      omega
    choose! Z hZ hbad using (fun e he => ih (insert e D) (hP e he))
    refine ⟨W ∪ P.biUnion Z, ?_, ?_⟩
    · have hPc : P.card ≤ (b+1).choose 2 := calc
        P.card ≤ W.sym2.card := Finset.card_le_card Finset.sdiff_subset
        _ = (W.card + 1).choose 2 := Finset.card_sym2 _
        _ ≤ _ := Nat.choose_le_choose _ (by omega)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hW
        ((Finset.card_biUnion_le_card_mul P Z _ hZ).trans
          (Nat.mul_le_mul_right _ hPc)))
    · intro E hDE hE ⟨c, hc⟩
      have hmeet : ∃ e ∈ E, e ∈ P := by
        by_contra! hall
        apply hn
        refine ⟨c, ?_⟩
        intro x y hx hy hxy hDxy
        apply hc (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy) hxy
        intro hExy
        exact hall s(x,y) hExy (Finset.mem_sdiff.mpr
          ⟨Finset.mk_mem_sym2_iff.mpr ⟨hx, hy⟩, hDxy⟩)
      obtain ⟨e, heE, heP⟩ := hmeet
      apply hbad e heP E (Finset.insert_subset_iff.mpr ⟨heE, hDE⟩) hE
      have hsub : Z e ⊆ W ∪ P.biUnion Z :=
        (Finset.subset_biUnion_of_mem Z heP).trans Finset.subset_union_right
      exact ⟨c, fun {_ _} hx hy => hc (hsub hx) (hsub hy)⟩

/-- A size cap for obstructions, uniform in the number of centers and in the
number of edges already deleted. No monotonicity of the underlying cap is needed. -/
def branchBound (cap : ℕ → ℕ → ℕ → ℕ) (k r : ℕ) : ℕ :=
  branchSize ((Finset.range (2*(k+1)+1)).sup fun m =>
    (Finset.range (k+1)).sup fun d => cap m r d) k

theorem local_repair_of_cap (cap : ℕ → ℕ → ℕ → ℕ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k r : ℕ)
    (hsmall : ∀ W : Finset V, W.card ≤ branchBound cap k r → Repair G W k)
    (S : Finset V) (hS : S.card ≤ 2*(k+1))
    (hcap : ∀ D : Finset (Sym2 V), ¬ Patch G (ball G S r) D →
      ∃ W : Finset V, W ⊆ ball G S r ∧ W.card ≤ cap S.card r D.card ∧ ¬ Patch G W D) :
    Repair G (ball G S r) k := by
  classical
  by_contra hn
  let b := (Finset.range (2*(k+1)+1)).sup fun m =>
    (Finset.range (k+1)).sup fun d => cap m r d
  have hfail (D : Finset (Sym2 V)) (hD : D.card ≤ k) :
      ∃ W : Finset V, W.card ≤ b ∧ ¬ Patch G W D := by
    obtain ⟨W, _, hW, hbad⟩ := hcap D (fun hp => hn ⟨D, hD, hp⟩)
    refine ⟨W, hW.trans ?_, hbad⟩
    exact (Finset.le_sup (s := Finset.range (k+1)) (f := fun d => cap S.card r d)
      (Finset.mem_range.mpr (by omega : D.card < k+1))).trans
      (Finset.le_sup (s := Finset.range (2*(k+1)+1))
        (f := fun m => (Finset.range (k+1)).sup fun d => cap m r d)
        (Finset.mem_range.mpr (by omega : S.card < 2*(k+1)+1)))
  obtain ⟨W, hW, hbad⟩ := branchAux G b k hfail k ∅ (by simp)
  obtain ⟨E, hE, hc⟩ := hsmall W hW
  exact hbad E (Finset.empty_subset _) hE hc

end E74
