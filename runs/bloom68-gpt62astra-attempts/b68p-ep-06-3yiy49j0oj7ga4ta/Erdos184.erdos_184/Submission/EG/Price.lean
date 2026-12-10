import Submission.EG.PriceJobs
import Submission.EG.Interior
import Submission.EG.Quotient
import Submission.EG.Ledger
import Submission.EG.Sparse

/-! # Pricing a staged graph

Route the internal, fringe, and lifted quotient jobs together. This spends a
subset of the reservoir, so cleanup applies to its *actual* remainder. The
only pieces outside these two decompositions are the literal internal singles.
-/
namespace EG
open Filter

namespace Price

/-- Regroup the staged edge partition in the order needed by the ledger:
local bases, lifted bases, reserve, and literal singles. -/
private lemma repartition {R I G O E X Y K M : Edges ℕ}
    (hi : X ∪ K = I) (hg : Y ∪ M = G) (he : R ∪ I ∪ G ∪ O = E)
    (hx : Disjoint X K) (hy : Disjoint Y M) (h1 : Disjoint R I)
    (h2 : Disjoint (R ∪ I) G) (h3 : Disjoint (R ∪ I ∪ G) O) :
    Disjoint X Y ∧ Disjoint (X ∪ Y) (M ∪ O) ∧ Disjoint ((X ∪ Y) ∪ (M ∪ O)) R ∧
    Disjoint ((X ∪ Y) ∪ (M ∪ O) ∪ R) K ∧ (X ∪ Y) ∪ (M ∪ O) ∪ R ∪ K = E := by
  subst I G
  have cover : (X ∪ Y) ∪ (M ∪ O) ∪ R ∪ K = E := by rw [← he]; ac_rfl
  simp only [Finset.disjoint_union_left, Finset.disjoint_union_right] at h1 h2 h3 ⊢
  grind only [Disjoint.symm]

private lemma singles {K : Edges ℕ} {S : Finset ℕ} (hon : On K S) : Decomp K K.card := by
  refine ⟨K.image (singleton : Sym2 ℕ → Edges ℕ), ?_, ?_, ?_, Finset.card_image_le⟩
  · intro P hP
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hP
    induction e using Sym2.ind with
    | _ x y => exact Or.inl ⟨x, y, (hon x y he).2.2, rfl⟩
  · rw [Finset.coe_image]
    exact Finset.pairwiseDisjoint_range_singleton.subset (Set.image_subset_range _ _)
  · rw [Finset.image_biUnion]; exact Finset.biUnion_singleton_eq_self

/-- Restore precisely the unspent reserve, then the singles. -/
private lemma restore {E A R F K : Edges ℕ} {S : Finset ℕ} {n : ℕ} {b : ℝ}
    (hOn : On E S) (he : A ∪ R ∪ K = E) (har : Disjoint A R) (hk : Disjoint (A ∪ R) K)
    (hF : F ⊆ R) (routed : Decomp (A ∪ F) n) (cleanup : priced (R \ F) b) :
    priced E ((n : ℝ) + K.card + b) := by
  obtain ⟨m, rest, hm⟩ := cleanup
  have dr := Sparse.decomp_union (Finset.disjoint_union_left.mpr
    ⟨har.mono_right (Finset.sdiff_subset : R \ F ⊆ R), Finset.disjoint_sdiff⟩) routed rest
  rw [Finset.union_assoc, Finset.union_sdiff_of_subset hF] at dr
  have hK : K ⊆ E := he ▸ Finset.subset_union_right
  have dec := Sparse.decomp_union hk dr (singles (fun x y h => hOn x y (hK h)))
  rw [he] at dec
  refine ⟨_, dec, ?_⟩
  push_cast
  linarith only [hm]

end Price

/-- Any decomposition of the smaller simple quotient pays for all its lifted
jobs one-for-one. All other pieces are charged only to the reduction in order. -/
theorem price_staged (c : ℝ) (hc : 0 ≤ c) : ∀ᶠ N : ℕ in atTop,
    ∀ {n0 : ℕ} {S : Finset ℕ} {E : Edges ℕ} {U H Z : Finset ℕ} {col : ℕ → Fin 3}
      {R I G O : Edges ℕ} {B : Finset Batch} {Q : Finset ℕ} {M : Edges ℕ},
      S.card = N → On E S → Staged N n0 S E U H Z col R I G O →
      FringeJobs N S U G O col B Q M → (∀ F ⊆ R, priced F (c * U.card)) →
      ∃ (S' : Finset ℕ) (E' : Edges ℕ), On E' S' ∧ S'.card < N ∧
        ∀ k : ℕ, Decomp E' k → priced E ((k : ℝ) + (2 * (c + 30)) * ((N : ℝ) - S'.card)) := by
  filter_upwards [internal_phase, run_tasks, Price.eventually_margins] with N internal run hm
  intro n0 S E U H Z col R I G O B Q M hS hOn st fringe cleanup
  have hsN := (Finset.card_le_card st.Usub).trans_eq hS
  obtain ⟨A, K, ha, hI, haK, costK, costA, callsA, widthA, loadA⟩ :=
    internal U H I col (Finset.disjoint_sdiff.mono_right st.Hsub) st.Hsmall hsN st.inside st.nocross
      st.high st.balanced
  obtain ⟨batchDj, workDj, reserveDj, singlesDj, cover⟩ :=
    Price.repartition hI fringe.union_eq st.union_eq haK fringe.dj st.dj1 st.dj2 st.dj3
  obtain ⟨D, d⟩ := Price.local_work hm st.large hsN fringe ha batchDj costA callsA widthA loadA
  obtain ⟨S', E', on', size, lift⟩ := simple_quotient_lifting fringe.comp hS
  rw [hS] at size
  obtain ⟨smaller, saving⟩ := hm.saving hsN st.large fringe.pinBound size
  refine ⟨S', E', on', smaller, ?_⟩
  intro k hk
  obtain ⟨J, plan, baseJ, costJ, callsJ, widthJ, loadJ, avoidJ⟩ := lift k hk
  have j : Price.Work N U col J (M ∪ O) k (3 * (N : ℝ)) (pw N 844) := {
    plan := plan
    cover := baseJ
    pieces_le := Nat.cast_le.mpr costJ
    calls_le := by exact_mod_cast callsJ
    width := fun t ht => (show (t.req.length : ℝ) ≤ 3 by exact_mod_cast widthJ t ht).trans hm.short
    load_le := loadJ
    avoid := fun t ht a ha => by rw [avoidJ t ht a ha]; exact fringe.pinBound }
  have both := d.union j workDj
  obtain ⟨F, hF, routed⟩ := run U R col (D ∪ J) st.router both.plan (by rwa [both.cover])
    (both.calls_le.trans hm.calls) both.width (fun x => (both.load_le x).trans hm.load)
    (fun t ht a ha => (both.avoid t ht a ha).trans (Fringe.pw_mono hm.one (by decide)))
  rw [both.cover] at routed
  obtain ⟨n, dec, price⟩ := Price.restore hOn cover reserveDj singlesDj hF routed
    (cleanup (R \ F) Finset.sdiff_subset)
  refine ⟨n, dec, price.trans ?_⟩
  have singlesCost : (K.card : ℝ) ≤ 12 * U.card := by exact_mod_cast costK
  have paid := mul_le_mul_of_nonneg_left saving (show 0 ≤ c + 30 by linarith only [hc])
  calc
    _ ≤ (k : ℝ) + (c + 24) * U.card := by linarith only [both.pieces_le, singlesCost]
    _ ≤ _ := by linarith only [paid, Nat.cast_nonneg (α := ℝ) U.card]

end EG
