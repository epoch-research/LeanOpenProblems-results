import Submission.HeavyRoutePacking

noncomputable section
open scoped Classical
open Function Finset

namespace Erdos571.HeavyRoute

variable {V : Type} {G : SimpleGraph V} {i C B M : ℕ}

/-- The required side with `d` edges still to go to a vertex of `Y`. -/
private def side (R : Reservoir G i C B M) (d : ℕ) := if d % 2 = 0 then R.Y else R.Z

private theorem side_degree (R : Reservoir G i C B M) (d : ℕ) {u : V}
    (hu : u ∈ side R (d+1)) : M ≤ ((side R d).filter (G.Adj u)).card := by
  by_cases he : d % 2 = 0
  · have ho : (d+1) % 2 ≠ 0 := by omega
    simpa [side, he] using R.fromZ u (by simpa [side, ho] using hu)
  · have ho : (d+1) % 2 = 0 := by omega
    simpa [side, he] using R.fromY u (by simpa [side, ho] using hu)

/-- A tail is stored in the router's orientation, *towards* the branch `u`.
Its `h` private slots include its rich end when `h > 0`. -/
private def TailOK (Y : Finset V) (G : SimpleGraph V) {h : ℕ} (u : V) (f : Fin h → V) : Prop :=
  (List.ofFn f ++ [u]).IsChain G.Adj ∧ ∃ y ∈ Y, ∃ l : List V, List.ofFn f ++ [u] = y :: l

private theorem growTail (R : Reservoir G i C B M) (h : ℕ) (u : V) (hu : u ∈ side R h)
    (A : Finset V) (hM : A.card + h ≤ M) : ∃ f : Fin h → V,
    Injective f ∧ (∀ j, f j ∉ A) ∧ TailOK R.Y G u f := by
  induction h generalizing u A with
  | zero =>
    refine ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, ?_⟩
    exact ⟨by simp, u, by simpa [side] using hu, [], by simp⟩
  | succ d ih =>
    obtain ⟨v, hv, hvA⟩ := exists_mem_notMem_of_card_lt_card
      (s := A) (t := (side R d).filter (G.Adj u)) (by have := side_degree R d hu; omega)
    obtain ⟨hvs, huv⟩ := mem_filter.mp hv
    obtain ⟨f, hf, hfree, hc, y, hy, l, hl⟩ := ih v hvs (insert v A) (by
      have := card_insert_le v A
      omega)
    have hvf : v ∉ Set.range f := by
      rintro ⟨j,hj⟩
      exact hfree j (mem_insert.mpr (.inl hj))
    have hlist : List.ofFn (Fin.snoc f v) = List.ofFn f ++ [v] := by
      rw [List.ofFn_succ']
      simp [List.concat_eq_append]
    refine ⟨Fin.snoc f v, Fin.snoc_injective_iff.mpr ⟨hf,hvf⟩, ?_, ?_⟩
    · intro j
      refine Fin.lastCases (by simpa using hvA) (fun k => ?_) j
      simpa using (fun h => hfree k (mem_insert_of_mem h) : f k ∉ A)
    · refine ⟨?_, y, hy, l ++ [u], by rw [hlist, hl, List.cons_append]⟩
      rw [hlist, List.append_assoc]
      exact List.isChain_append_cons_cons.mpr ⟨hc, huv.symm, by simp⟩

/-- Vertices which must be avoided even by the first tail. -/
def base {m : ℕ} (w b : V) (u : Fin m ↪ V) : Finset V := insert w (insert b (points u))

theorem card_base_le {m : ℕ} (w b : V) (u : Fin m ↪ V) : (base w b u).card ≤ 2 + m := by
  have h₁ := card_insert_le w (insert b (points u))
  have h₂ := card_insert_le b (points u)
  have h₃ := card_points u
  simp only [Fintype.card_fin] at h₃
  unfold base
  omega

/-- A star of candidates at a fresh pole, with one private tail per row at
*every* candidate. Unused branches and tails stay reserved. -/
structure Tree (G : SimpleGraph V) (Y : Finset V) (w : V) (n m h : ℕ) where
  b : V
  u : Fin m ↪ V
  tail : Fin n × Fin m → Fin h → V
  tip : Fin n × Fin m → V
  poles : w ≠ b
  branch_ne : ∀ a, u a ≠ w
  branch_adj : ∀ a, G.Adj b (u a)
  privateTail : Injective (uncurry tail)
  tailFree : ∀ e j, tail e j ∉ base w b u
  tip_mem : ∀ e, tip e ∈ Y
  head : ∀ e, ∃ l : List V, List.ofFn (tail e) ++ [u e.2] = tip e :: l
  chain : ∀ e, (List.ofFn (tail e) ++ [u e.2]).IsChain G.Adj

namespace Tree

variable {Y : Finset V} {w : V} {n m h : ℕ} (T : Tree G Y w n m h)

def stock : Finset V := base w T.b T.u ∪ points (uncurry T.tail)

theorem card_stock_le : T.stock.card ≤ 2 + m + n*m*h := by
  have h₁ := card_union_le (base w T.b T.u) (points (uncurry T.tail))
  have h₂ := card_base_le w T.b T.u
  have h₃ := card_points_le (uncurry T.tail)
  simp only [Fintype.card_prod, Fintype.card_fin] at h₃
  unfold stock
  omega

theorem base_subset : base w T.b T.u ⊆ T.stock := subset_union_left

theorem tail_mem (e j) : T.tail e j ∈ T.stock :=
  mem_union_right _ (in_points (uncurry T.tail) (e,j))

end Tree

theorem buildTree (R : Reservoir G i C B M) (n m h : ℕ) (hM : 2 + m + n*m*h ≤ M) :
    Nonempty (Tree G R.Y R.w n m h) := by
  let : Nonempty V := ⟨R.w⟩
  obtain ⟨y,hy⟩ := R.nonempty
  have hZ : M ≤ R.Z.card := (R.fromY y hy).trans (card_le_card (filter_subset ..))
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < R.Z.card by omega)
  have hY : M ≤ R.Y.card := (R.fromZ z hz).trans (card_le_card (filter_subset ..))
  have hs : M ≤ (side R (h+1)).card := by unfold side; split <;> assumption
  obtain ⟨b,hb,hbw⟩ := exists_mem_notMem_of_card_lt_card (s := {R.w})
    (t := side R (h+1)) (by simpa using (show 1 < (side R (h+1)).card by omega))
  let N := (side R h).filter (G.Adj b)
  have hN : M ≤ N.card := side_degree R h hb
  obtain ⟨u,hu⟩ := enumerate (n := m) (N \ {R.w}) (by
    have := le_card_sdiff {R.w} N
    simp only [card_singleton] at this
    omega)
  have huSide (j) : u j ∈ side R h := (mem_filter.mp (mem_sdiff.mp (hu j)).1).1
  have huAdj (j) : G.Adj b (u j) := (mem_filter.mp (mem_sdiff.mp (hu j)).1).2
  have huNe (j) : u j ≠ R.w := by simpa using (mem_sdiff.mp (hu j)).2
  obtain ⟨tail, hpriv, hfree, hOK⟩ := packBlocks (E := Fin n × Fin m) (B := M) (base R.w b u)
    (fun e (f : Fin h → V) => TailOK R.Y G (u e.2) f) (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have := card_base_le R.w b u
      omega) (fun e A hA => growTail R h (u e.2) (huSide e.2) A hA)
  choose tip htip l hl using fun e => (hOK e).2
  exact ⟨⟨b, u, tail, tip, (by simpa [ne_comm] using hbw), huNe, huAdj, hpriv, hfree,
    htip, fun e => ⟨l e, hl e⟩, fun e => (hOK e).1⟩⟩

end Erdos571.HeavyRoute
