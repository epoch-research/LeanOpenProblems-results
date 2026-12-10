import Submission.Contracts

/-! Routing a single indexed edge. At distance `t` from a tip in `Y`, the
allowed pool is `Y` for even `t` and `Z` for odd `t`. No disjointness of the
pools, or of the pools from the anchors, is assumed. -/
namespace E571.HR
open SimpleGraph Finset Function

variable {V : Type} {G : SimpleGraph V} {h j M : ℕ}

/-- Pool for a vertex with `t` ordinary edges still to grow towards `Y`. -/
def pool (R : Reservoir G h j M) (t : ℕ) : Finset V :=
  if t % 2 = 0 then R.Y else R.Z

private theorem pool_nonempty (R : Reservoir G h j M) (t : ℕ) : (pool R t).Nonempty := by
  unfold pool
  split <;> first | exact R.nonemptyY | exact R.nonemptyZ

/-- Whichever pool we are in, we can step to the required preceding pool. -/
theorem degree_prev (R : Reservoir G h j M) (t : ℕ) {u : V} (hu : u ∈ pool R (t+1)) :
    M ≤ (open Classical in (pool R t).filter (G.Adj u)).card := by
  classical
  by_cases ht : t % 2 = 0
  · have ht' : (t+1) % 2 ≠ 0 := by omega
    simpa [pool, ht] using R.minZ u (by simpa [pool, ht'] using hu)
  · have ht' : (t+1) % 2 = 0 := by omega
    simpa [pool, ht] using R.minY u (by simpa [pool, ht'] using hu)

theorem card_pool (R : Reservoir G h j M) (t : ℕ) : M ≤ (pool R t).card := by
  classical
  obtain ⟨u, hu⟩ := pool_nonempty R (t+1)
  exact (degree_prev R t hu).trans (card_filter_le ..)

/-- The two ends may be in the forbidden set; only the interior has to avoid it. -/
def Clean (G : SimpleGraph V) (n : ℕ) (x u : V) (B : Finset V) : Prop :=
  ∃ p : Seq V n, Path G p ∧ p 0 = x ∧ p (.last n) = u ∧
    ∀ i, i ≠ 0 → i ≠ .last n → p i ∉ B

/-- Return along an ordinary edge from the fresh `v` to the reserved end `u`. -/
private theorem clean_snoc [DecidableEq V] {n : ℕ} {B : Finset V} {x v u : V}
    (hp : Clean G n x v (insert v B)) (hu : u ∈ B) (hxu : x ≠ u) (hv : v ∉ B)
    (hvu : G.Adj v u) : Clean G (n+1) x u B := by
  obtain ⟨p, ⟨pinj, padj⟩, p0, pend, avoid⟩ := hp
  have hnot : u ∉ Set.range p := by
    rintro ⟨i, hi⟩
    by_cases hi0 : i = 0
    · subst i
      exact hxu (p0.symm.trans hi)
    by_cases hil : i = Fin.last n
    · subst i
      apply hv
      rwa [← pend, hi]
    exact avoid i hi0 hil (mem_insert_of_mem (hi ▸ hu))
  let q : Seq V (n+1) := Fin.snoc p u
  refine ⟨q, ⟨Fin.snoc_injective_iff.mpr ⟨pinj, hnot⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simpa only [q, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, pend] using hvu
    · simpa only [q, Fin.succ_castSucc, Fin.snoc_castSucc] using padj a
  · simpa [q] using p0
  · simp [q]
  · intro i
    refine Fin.lastCases (fun _ hl ↦ (hl rfl).elim) (fun a ↦ ?_) i
    intro h0 _
    simp only [q, Fin.snoc_castSucc]
    by_cases hal : a = Fin.last n
    · rwa [hal, pend]
    intro ha
    exact avoid a (fun e ↦ h0 (by rw [e]; rfl)) hal (mem_insert_of_mem ha)

/-- Start at the right port and choose one fresh neighbor per tail edge. Once
`t = 0`, use the reservoir link, with every vertex chosen on the descent now
forbidden. On return, append the ordinary tail edges in path order. -/
theorem connector (R : Reservoir G h j M) (a : Fin h) (t : ℕ) {u : V}
    (hu : u ∈ pool R t) (B : Finset V) (hxB : R.x a ∈ B) (huB : u ∈ B)
    (hxu : R.x a ≠ u) (hsize : B.card + t ≤ M) : Clean G (j+t) (R.x a) u B := by
  classical
  induction t generalizing u B with
  | zero =>
    exact R.link a u (by simpa [pool] using hu) B (by omega)
  | succ t ih =>
    obtain ⟨v, hv, hvB⟩ := exists_mem_notMem_of_card_lt_card
      ((show B.card < M by omega).trans_le (degree_prev R t hu))
    obtain ⟨hvp, huv⟩ := mem_filter.mp hv
    have hc : (insert v B).card + t ≤ M := by
      have := card_insert_le v B
      omega
    have hp := ih hvp (insert v B) (mem_insert_of_mem hxB) (mem_insert_self ..)
      (fun e ↦ hvB (e ▸ hxB)) hc
    exact clean_snoc hp huB hxu hvB huv.symm

end E571.HR
