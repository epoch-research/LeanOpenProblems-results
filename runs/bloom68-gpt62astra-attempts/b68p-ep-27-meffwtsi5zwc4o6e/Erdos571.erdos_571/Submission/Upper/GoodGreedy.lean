import Submission.Upper.Goals

/-! A greedy lower bound for oriented simple paths, indexed as in `WalkOK`. -/
namespace TuranLift.GoodProof
open Finset Function

variable {V : Type} [Fintype V] (G : SimpleGraph V)

noncomputable def paths (n : ℕ) : Finset (Fin (n+1) → V) := by
  classical exact univ.filter (fun p => WalkOK G p ∧ Injective p)

@[simp] theorem mem_paths {n : ℕ} {p : Fin (n+1) → V} :
    p ∈ paths G n ↔ WalkOK G p ∧ Injective p := by
  classical simp [paths]

private theorem paths_step [DecidableRel G.Adj] {d b : ℕ} (hd : ∀ v, d ≤ G.degree v)
    (n : ℕ) (hn : n+1 ≤ b) : (paths G n).card * (d-b) ≤ (paths G (n+1)).card := by
  classical
  let fresh (p : Fin (n+1) → V) := G.neighborFinset (p (Fin.last n)) \ univ.image p
  calc
    _ = ∑ _p ∈ paths G n, (d-b) := by simp
    _ ≤ ∑ p ∈ paths G n, (fresh p).card := by
      apply sum_le_sum
      intro p _
      have hU : (univ.image p).card ≤ b := card_image_le.trans (by simpa using hn)
      have hdeg := hd (p (Fin.last n))
      calc
        d-b ≤ G.degree (p (Fin.last n)) - (univ.image p).card := by omega
        _ ≤ _ := by simpa [fresh] using le_card_sdiff (univ.image p) (G.neighborFinset (p (Fin.last n)))
    _ = ((paths G n).sigma fresh).card := (card_sigma ..).symm
    _ ≤ _ := by
      refine card_le_card_of_injOn (fun e => Fin.snoc e.1 e.2) ?_ ?_
      · rintro ⟨p,v⟩ he
        obtain ⟨hp,hv⟩ := mem_sigma.mp he
        obtain ⟨hok,hinj⟩ := (mem_paths G).mp hp
        obtain ⟨hadj,hnot⟩ := mem_sdiff.mp hv
        apply (mem_paths G).mpr
        constructor
        · intro i
          cases i using Fin.lastCases with
          | last => simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using
                      (G.mem_neighborFinset _ _).mp hadj
          | cast i => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hok i
        · exact Fin.snoc_injective_iff.mpr ⟨hinj, fun ⟨i, hi⟩ => hnot (mem_image.mpr ⟨i,mem_univ _,hi⟩)⟩
      · rintro ⟨p,v⟩ _ ⟨q,w⟩ _ e
        obtain ⟨rfl,rfl⟩ := Fin.snoc_injective2 e
        rfl

/-- Start at any vertex, then extend by one of at least `d-b` unused neighbors
at every step. There is no need to choose a vertex of `V` globally. -/
theorem paths_lower [DecidableRel G.Adj] {d b : ℕ} (hd : ∀ v, d ≤ G.degree v)
    (n : ℕ) (hn : n ≤ b) : Fintype.card V * (d-b)^n ≤ (paths G n).card := by
  classical
  induction n with
  | zero =>
    rw [pow_zero, mul_one, ← card_univ]
    refine card_le_card_of_injOn (fun v (_ : Fin 1) => v) ?_ ?_
    · intro v _
      exact (mem_paths G).mpr ⟨fun i => i.elim0, fun i j _ => Fin.ext (by omega)⟩
    · intro v _ w _ e
      exact congrFun e 0
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (paths_step G hd n hn)

end TuranLift.GoodProof
