import Submission.Piece

/-! # Cycle pieces and descents on a transition orbit -/

namespace EG184

open SimpleGraph
open scoped Classical

variable {I V : Type*}

/-- Follow a sequence of adjacent vertices for `n` steps, recording each edge
and each arrival vertex in the order traversed. -/
private theorem walk_segment {G : SimpleGraph V} (x : ℕ → V)
    (hx : ∀ k, G.Adj (x k) (x (k + 1))) (n : ℕ) :
    ∃ w : G.Walk (x 0) (x n),
      w.edges = List.ofFn (fun k : Fin n => s(x k, x (k.val + 1))) ∧
      w.support = x 0 :: List.ofFn (fun k : Fin n => x (k.val + 1)) := by
  induction n with
  | zero => exact ⟨.nil, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨w, he, hs⟩ := ih
    refine ⟨w.concat (hx n), ?_, ?_⟩
    · simp only [Walk.edges_concat, he, List.ofFn_succ', Fin.val_castSucc, Fin.val_last]
    · simp only [Walk.support_concat, hs, List.ofFn_succ_last, Fin.val_castSucc,
        Fin.val_last, List.cons_append]

/-- The edge sequence around one orbit is a cycle: its edges are distinct,
and so are its arrival vertices. -/
private theorem orbit_piece [DecidableEq V] (G : SimpleGraph V) (a b : I → V)
    (ha : ∀ i, G.Adj (a i) (b i)) (hi : Function.Injective (fun i => s(a i, b i)))
    (p : Equiv.Perm I) (ht : ∀ i, a (p i) = b i) (S : Finset I) (hn : S.Nonempty)
    (hcy : p.IsCycleOn (S : Set I)) (hin : Set.InjOn a (S : Set I)) :
    ∃ P : Piece G, P.edges = S.image (fun i => s(a i, b i)) := by
  have hpos := hn.card_pos
  obtain ⟨i, hiS⟩ := hn
  let x (k : ℕ) := (p ^ k) i
  have step (k : ℕ) : x (k + 1) = p (x k) := by
    simp only [x, pow_succ', Equiv.Perm.mul_apply]
  have memS (k : ℕ) : x k ∈ S := hcy.1.mapsTo.perm_pow _ hiS
  have inj : Function.Injective (fun k : Fin S.card => x k) := by
    intro j k he
    exact Fin.ext (((hcy.pow_apply_eq_pow_apply hiS).mp he).eq_of_lt_of_lt j.isLt k.isLt)
  have adj (k : ℕ) : G.Adj (a (x k)) (a (x (k + 1))) := by
    rw [step, ht]
    exact ha _
  obtain ⟨w, he, hs⟩ := walk_segment (fun k => a (x k)) adj S.card
  have close : x S.card = x 0 := hcy.pow_card_apply hiS
  let W := w.copy rfl (congrArg a close)
  have edges : W.edges = List.ofFn (fun k : Fin S.card => s(a (x k), b (x k))) := by
    simp only [W, Walk.edges_copy, he, step, ht]
  have tail : W.support.tail = List.ofFn (fun k : Fin S.card => a (p (x k))) := by
    simp only [W, Walk.support_copy, hs, List.tail_cons, step]
  have cyc : W.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def, edges, tail, List.nodup_ofFn, List.nodup_ofFn]
    refine ⟨fun _ _ h => inj (hi h), ?_, ?_⟩
    · intro h
      have hlen := congrArg List.length edges
      simp [h] at hlen
      omega
    · intro j k heq
      exact inj (p.injective (hin (hcy.1.mapsTo (memS j)) (hcy.1.mapsTo (memS k)) heq))
  refine ⟨.cycle W cyc, ?_⟩
  ext e
  simp only [Piece.edges_cycle, edges, List.mem_toFinset, List.mem_ofFn, Finset.mem_image]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨x k, memS _, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨k, hk, heq⟩ := hcy.exists_pow_eq hiS hj
    exact ⟨⟨k, hk⟩, congrArg (fun t => s(a t, b t)) heq⟩

/-- A transition orbit with distinct source vertices gives a cycle piece. Each
color class on the orbit contributes a descent at a maximal source vertex. -/
theorem transition_piece [Fintype I] [LinearOrder V] (G : SimpleGraph V) (a b : I → V)
    (ha : ∀ i, G.Adj (a i) (b i)) (hi : Function.Injective (fun i => s(a i, b i)))
    (col : V → Bool) (hc : ∀ i, col (a i) ≠ col (b i))
    (p : Equiv.Perm I) (ht : ∀ i, a (p i) = b i) (S : Finset I) (hn : S.Nonempty)
    (hcy : p.IsCycleOn (S : Set I)) (hin : Set.InjOn a (S : Set I)) :
    (∃ P : Piece G, P.edges = S.image (fun i => s(a i, b i))) ∧
      2 ≤ (S.filter (fun i => b (p i) < a i)).card := by
  refine ⟨orbit_piece G a b ha hi p ht S hn hcy hin, ?_⟩
  -- An immediate return would traverse the same undirected edge twice.
  have noReturn (i : I) : b (p i) ≠ a i := by
    intro h
    have he : s(a (p i), b (p i)) = s(a i, b i) := by rw [ht, h]; exact Sym2.eq_swap
    have hfix : p i = i := hi he
    exact (ha i).ne ((congrArg a hfix).symm.trans (ht i))
  have flip (i : I) : col (a (p i)) = !(col (a i)) := by
    rw [ht]
    exact Bool.eq_not_of_ne (hc i).symm
  have same (i : I) : col (a (p (p i))) = col (a i) := by
    simp only [flip, Bool.not_not]
  have descent (i : I) (his : i ∈ S) :
      ∃ j ∈ S.filter (fun t => b (p t) < a t), col (a j) = col (a i) := by
    let T := S.filter (fun j => col (a j) = col (a i))
    have hT : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨his, rfl⟩⟩
    obtain ⟨j, hjT, hmax⟩ := T.exists_max_image a hT
    obtain ⟨hjS, hjcol⟩ := Finset.mem_filter.mp hjT
    have hpp : p (p j) ∈ T := Finset.mem_filter.mpr
      ⟨hcy.1.mapsTo (hcy.1.mapsTo hjS), (same j).trans hjcol⟩
    have hle := hmax (p (p j)) hpp
    rw [ht (p j)] at hle
    exact ⟨j, Finset.mem_filter.mpr ⟨hjS, lt_of_le_of_ne hle (noReturn j)⟩, hjcol⟩
  obtain ⟨i, his⟩ := hn
  obtain ⟨j, hj, hjcol⟩ := descent i his
  obtain ⟨k, hk, hkcol⟩ := descent (p i) (hcy.1.mapsTo his)
  refine Finset.one_lt_card.mpr ⟨j, hj, k, hk, ?_⟩
  rintro rfl
  exact hc i (by simpa only [ht i] using hjcol.symm.trans hkcol)

end EG184
