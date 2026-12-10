import Submission.Interfaces

/-! Lower bound for the number of oriented simple paths, by appending fresh neighbors. -/

namespace E571.Nice
noncomputable section
open Finset SimpleGraph
open scoped Classical

variable {W : Type} [Fintype W]

def allPaths (G : SimpleGraph W) (n : ℕ) : Finset (Seq W n) := univ.filter (Path G)

@[simp] theorem mem_allPaths {G : SimpleGraph W} {n : ℕ} {p : Seq W n} :
    p ∈ allPaths G n ↔ Path G p := by simp [allPaths]

omit [Fintype W] in
private theorem path_init {G : SimpleGraph W} {n : ℕ} {q : Seq W (n+1)} (hp : Path G q) :
    Path G (fun i : Fin (n+1) => q i.castSucc) :=
  ⟨hp.1.comp (Fin.castSucc_injective _), fun i => hp.2 i.castSucc⟩

omit [Fintype W] in
private theorem path_append {G : SimpleGraph W} {n : ℕ} {p : Seq W n} {z : W}
    (hp : Path G p) (hz : G.Adj (p (Fin.last n)) z) (hn : z ∉ Set.range p) :
    Path G (Fin.snoc p z) := by
  refine ⟨Fin.snoc_injective_iff.mpr ⟨hp.1,hn⟩, ?_⟩
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last] using hz
  | cast i => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hp.2 i

private theorem cards_succ {G : SimpleGraph W} {d L : ℕ} (hd : ∀ x, d ≤ G.degree x)
    (n : ℕ) (hn : n < L) : (allPaths G n).card * (d-L) ≤ (allPaths G (n+1)).card := by
  classical
  let ini (q : Seq W (n+1)) : Seq W n := fun i => q i.castSucc
  have hmap : ∀ q ∈ allPaths G (n+1), ini q ∈ allPaths G n := fun _ hq =>
    mem_allPaths.mpr (path_init (mem_allPaths.mp hq))
  rw [card_eq_sum_card_fiberwise (f := ini) hmap]
  calc
    _ = ∑ _p ∈ allPaths G n, (d-L) := by simp
    _ ≤ _ := by
      apply sum_le_sum; intro p hp
      let N := G.neighborFinset (p (Fin.last n))
      let U := univ.image p
      have hdeg : d ≤ N.card := hd _
      have hc : U.card ≤ n+1 := card_image_le.trans (by simp)
      have hl : d-L ≤ (N \ U).card := by
        have h : N.card ≤ (N \ U).card + U.card := card_le_card_sdiff_add_card
        omega
      refine hl.trans (card_le_card_of_injOn (fun z => (Fin.snoc p z : Seq W (n+1))) ?_ ?_)
      · intro z hz
        obtain ⟨hadj,hfresh⟩ := mem_sdiff.mp hz
        apply mem_filter.mpr
        refine ⟨mem_allPaths.mpr (path_append (mem_allPaths.mp hp) ((G.mem_neighborFinset ..).mp hadj) ?_), ?_⟩
        · rintro ⟨i,rfl⟩; exact hfresh (mem_image_of_mem p (mem_univ i))
        · exact Fin.init_snoc (α := fun _ : Fin ((n+1)+1) => W) z p
      · exact (Fin.snoc_right_injective (α := fun _ : Fin ((n+1)+1) => W) p).injOn

/-- At each of at most `L` steps there are at least `d-L` choices. -/
theorem greedy_paths {G : SimpleGraph W} {d L : ℕ} (hd : ∀ x, d ≤ G.degree x) (hL : 2*L ≤ d) :
    Fintype.card W * d^L ≤ 2^L * (allPaths G L).card := by
  classical
  have hg (n : ℕ) (hn : n ≤ L) : Fintype.card W * (d-L)^n ≤ (allPaths G n).card := by
    induction n with
    | zero =>
      rw [pow_zero, mul_one, ← card_univ]
      apply card_le_card_of_injOn (fun x => (fun _ => x : Seq W 0))
      · intro x _
        exact mem_allPaths.mpr ⟨fun i j _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm, fun i => i.elim0⟩
      · intro x _ y _ he; exact congrFun he 0
    | succ n ih =>
      rw [pow_succ, ← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (cards_succ hd n (by omega))
  calc
    _ ≤ Fintype.card W * (2*(d-L))^L :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2^L * (Fintype.card W * (d-L)^L) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (hg L le_rfl)

end
end E571.Nice
