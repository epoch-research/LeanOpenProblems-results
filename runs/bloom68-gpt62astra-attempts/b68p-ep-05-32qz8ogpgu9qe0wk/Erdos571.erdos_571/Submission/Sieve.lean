import Submission.PathBase
import Submission.SieveGreedy
import Submission.SieveStep

/-! Sieve for ordered simple paths in an almost regular graph. Unless there are bicaps,
we can keep a positive proportion of the natural length-`(k+2)` path count while
bounding every endpoint fiber of every segment of length at most `k`. -/
namespace Ex571
open Finset Sieve

open Classical in
/-- The inductive statement with the allowed segment length `m` decoupled from `k`.
All three constants are chosen before the host graph. -/
private def Stage (k K h m : ℕ) : Prop := ∃ B D Z : ℕ, 0 < Z ∧
  ∀ {V : Type} [Fintype V] [Inhabited V] (G : SimpleGraph V) (c : V → Bool) (d : ℕ),
    ¬ Bicaps G k h → Proper G c → D ≤ d → (∀ x, d ≤ G.degree x ∧ G.degree x ≤ K*d) →
    ∃ A : Finset (List V), Paths G (k+2) A ∧ SegBound A (k+2) m B ∧
      Fintype.card V * d^(k+2) ≤ Z*A.card

private theorem stages (heavy : HeavyLemma) (k K h m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) :
    Stage k K h m := by
  classical
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨1, 2*(k+2), 2^(k+2), Nat.pow_pos (by decide), ?_⟩
    intro V _ _ G c d _ _ hd deg
    obtain ⟨A, hp, big⟩ := greedy_paths G d (k+2) hd (fun x => (deg x).1)
    exact ⟨A, hp, one_bound hp, big⟩
  | succ m hm ih =>
    obtain ⟨B, D, Z, hZ, old⟩ := ih (by omega)
    obtain ⟨M, D', force⟩ := heavy k (m+1) K (rarity (k+2) (m+1) K Z) B h (by omega) hmk
    refine ⟨max B M, max D D', 2*Z, Nat.mul_pos (by decide) hZ, ?_⟩
    intro V _ _ G c d nocaps proper hd deg
    obtain ⟨A, hp, bound, big⟩ := old G c d nocaps proper ((le_max_left ..).trans hd) deg
    refine sieve_step (j := m+1) (by omega) (fun x => (deg x).2) hp (by simpa using bound) big ?_
    intro T paths bounds rich
    apply le_of_not_gt
    intro dense
    exact nocaps (force G c d proper ((le_max_right ..).trans hd) (fun x => (deg x).2)
      T paths bounds rich dense)

open Classical in
/-- Either the host contains bicaps, or it has many simple length-`(k+2)` paths
with uniformly bounded segment fibers through length `k`. -/
theorem path_dichotomy (heavy : HeavyLemma) (k K h : ℕ) (hk : 1 ≤ k) :
    ∃ B D Z : ℕ, 0 < Z ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool) (d : ℕ),
      Nonempty V → Proper G c → D ≤ d → (∀ x, d ≤ G.degree x ∧ G.degree x ≤ K*d) →
      Bicaps G k h ∨ ∃ A : Finset (List V), A.Nonempty ∧ Paths G (k+2) A ∧
        SegBound A (k+2) k B ∧ Fintype.card V * d^(k+2) ≤ Z*A.card := by
  classical
  obtain ⟨B, D, Z, hZ, sieve⟩ := stages heavy k K h k hk le_rfl
  refine ⟨B, max 1 D, Z, hZ, ?_⟩
  intro V _ G c d hV proper hd deg
  by_cases cap : Bicaps G k h
  · exact Or.inl cap
  · let : Inhabited V := Classical.inhabited_of_nonempty hV
    obtain ⟨A, paths, bound, large⟩ := sieve G c d cap proper ((le_max_right ..).trans hd) deg
    have hdpos : 0 < d := (le_max_left 1 D).trans hd
    have hpos : 0 < Z*A.card := (Nat.mul_pos Fintype.card_pos (Nat.pow_pos hdpos)).trans_le large
    exact Or.inr ⟨A, card_pos.mp (Nat.pos_of_mul_pos_left hpos), paths, bound, large⟩

end Ex571
