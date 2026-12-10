import Submission.HeavyDefs

/-! # Greedy embeddings of anchored prefixes -/

namespace Erdos571.Heavy

open Finset Function

/-- Embed a finite ranked forest, avoiding `S`. Each root can use its whole pool, and each
non-root can use the part of its pool related to its parent's chosen value. -/
theorem exists_ranked_tree_embedding {A V : Type*} [Fintype A] [DecidableEq A]
    [Nonempty V] [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (rank : A → ℕ) (par : A → A) (pool : A → Finset V) (S : Finset V)
    (hpar : ∀ a, rank a ≠ 0 → rank (par a) < rank a)
    (hroot : ∀ a, rank a = 0 → Fintype.card A + S.card ≤ (pool a).card)
    (hstep : ∀ a, rank a ≠ 0 → ∀ v ∈ pool (par a),
      Fintype.card A + S.card ≤ ((pool a).filter (R v)).card) :
    ∃ p : A ↪ V, ∀ a, p a ∈ pool a ∧ p a ∉ S ∧ (rank a ≠ 0 → R (p (par a)) (p a)) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let ok (f : A → V) (a : A) := f a ∈ pool a ∧ f a ∉ S ∧ (rank a ≠ 0 → R (f (par a)) (f a))
  have build (t : Finset A) (ht : ∀ x ∈ t, rank x ≠ 0 → par x ∈ t) :
      ∃ f : A → V, Set.InjOn f t ∧ ∀ x ∈ t, ok f x := by
    induction t using Finset.induction_on_max_value rank with
    | empty => exact ⟨fun _ => v₀, by simp, by simp⟩
    | insert a t ha hmax ih =>
      -- Even after removing the maximum-rank node `a`, all needed parents remain.
      have hp (x) (hx : x ∈ insert a t) (hd : rank x ≠ 0) : par x ∈ t := by
        have hle : rank x ≤ rank a := (mem_insert.mp hx).elim (fun e => e ▸ le_rfl) (hmax x)
        exact (mem_insert.mp (ht x hx hd)).resolve_left fun e =>
          ((hpar x hd).trans_le hle).ne (congrArg rank e)
      obtain ⟨f, hi, hf⟩ := ih fun x hx => hp x (mem_insert_of_mem hx)
      let used := S ∪ t.image f
      have hused : used.card < Fintype.card A + S.card := calc
        _ ≤ S.card + (t.image f).card := card_union_le ..
        _ ≤ S.card + t.card := Nat.add_le_add_left card_image_le _
        _ < _ := by have := card_lt_univ_of_notMem ha; omega
      have fresh : ∃ v, v ∉ used ∧ v ∈ pool a ∧ (rank a ≠ 0 → R (f (par a)) v) := by
        by_cases h0 : rank a = 0
        · obtain ⟨v, hv, hnew⟩ := exists_mem_notMem_of_card_lt_card (hused.trans_le (hroot a h0))
          exact ⟨v, hnew, hv, fun hn => (hn h0).elim⟩
        · have hm := (hf _ (hp a (mem_insert_self ..) h0)).1
          obtain ⟨v, hv, hnew⟩ := exists_mem_notMem_of_card_lt_card (hused.trans_le (hstep a h0 _ hm))
          exact ⟨v, hnew, (mem_filter.mp hv).1, fun _ => (mem_filter.mp hv).2⟩
      obtain ⟨v, hv, hvpool, hrel⟩ := fresh
      have ⟨hS, himg⟩ : v ∉ S ∧ v ∉ t.image f := by simpa [used] using hv
      let g := update f a v
      have hga : g a = v := update_self ..
      have heq {x} (hx : x ∈ t) : g x = f x := update_of_ne (ne_of_mem_of_not_mem hx ha) ..
      refine ⟨g, ?_, fun x hx => ?_⟩
      · rw [coe_insert, Set.injOn_insert ha]
        refine ⟨hi.congr (fun _ hx => (heq hx).symm), ?_⟩
        rintro ⟨x, hx, h⟩
        exact himg (mem_image.mpr ⟨x, hx, by simpa only [hga, heq hx] using h⟩)
      · rcases mem_insert.mp hx with rfl | hxt
        · simp only [ok, hga]
          exact ⟨hvpool, hS, fun hd => by simpa only [heq (hp _ hx hd)] using hrel hd⟩
        · obtain ⟨hm, hs, hr⟩ := hf _ hxt
          simp only [ok, heq hxt]
          exact ⟨hm, hs, fun hd => by simpa only [heq (hp _ hx hd)] using hr hd⟩
  obtain ⟨f, hi, hf⟩ := build univ (by simp)
  exact ⟨⟨f, by simpa using hi⟩, fun a => hf a (mem_univ a)⟩

/-- The root, its `m` leaves, and the private tail positions for each row and leaf. -/
abbrev Pref (h m s : ℕ) := Unit ⊕ (Fin m ⊕ (Fin s × Fin m × Fin h))

/-- The size bound counts the shared root and leaves only once. -/
@[simp] theorem card_pref (h m s : ℕ) :
    Fintype.card (Pref h m s) = 1 + (m + s * (m * h)) := by simp [Pref]

/-- The path in row `i` starting at leaf `b`, including the leaf at position zero. -/
def preSeq {V : Type*} {h m s : ℕ} (p : Pref h m s → V) (i : Fin s) (b : Fin m) :
    Fin (h + 1) → V :=
  Fin.cons (p (.inr (.inl b))) (fun l => p (.inr (.inr (i, b, l))))

/-- Labeling the node at a position is the same as indexing the labeled sequence. -/
theorem preSeq_apply {V : Type*} {h m s : ℕ} (p : Pref h m s → V) (i : Fin s) (b : Fin m)
    (j : Fin (h + 1)) : preSeq p i b j = p (preSeq id i b j) :=
  congrFun (Fin.comp_cons p _ _).symm j

/-- An injective labeling restricts to an injective path in each row. -/
theorem preSeq_injective {V : Type*} {h m s : ℕ} {p : Pref h m s → V}
    (hp : Injective p) (i : Fin s) (b : Fin m) : Injective (preSeq p i b) := by
  apply Fin.cons_injective_of_injective
  · rintro ⟨l, e⟩
    simpa using hp e
  · intro l k e
    simpa using hp e

private def prefRank {h m s : ℕ} : Pref h m s → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (_, _, l)) => l.val + 2

private def prefPar {h m s : ℕ} : Pref h m s → Pref h m s
  | .inl _ | .inr (.inl _) => .inl ()
  | .inr (.inr (i, b, l)) => preSeq id i b l.castSucc

private theorem prefRank_seq {h m s : ℕ} (i : Fin s) (b : Fin m) (j : Fin (h + 1)) :
    prefRank (preSeq id i b j) = j.val + 1 := by
  cases j using Fin.cases <;> simp [preSeq, prefRank]

private theorem prefRank_par {h m s : ℕ} (a : Pref h m s) (ha : prefRank a ≠ 0) :
    prefRank (prefPar a) + 1 = prefRank a := by
  rcases a with u | b | ⟨i, b, l⟩
  · exact (ha rfl).elim
  · rfl
  · exact congrArg (· + 1) (prefRank_seq i b l.castSucc)

/-- Greedily embed all the prefix nodes, avoiding `w`, with every row-path ending in `Y`. -/
theorem exists_prefix {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Z Y : Finset V) (hneZ : Z.Nonempty) (hneY : Y.Nonempty) (w : V) {h m s M : ℕ}
    (hM : Fintype.card (Pref h m s) + 2 ≤ M)
    (hZY : ∀ z ∈ Z, M ≤ (Y.filter (G.Adj z)).card)
    (hYZ : ∀ y ∈ Y, M ≤ (Z.filter (G.Adj y)).card) :
    ∃ p : Pref h m s ↪ V, (∀ v, p v ≠ w) ∧
      (∀ b, G.Adj (p (.inl ())) (p (.inr (.inl b)))) ∧
      (∀ i b, Steps G (preSeq p i b)) ∧ (∀ i b, preSeq p i b (Fin.last h) ∈ Y) := by
  -- Rank zero uses Z for even h and Y for odd h; consecutive ranks use opposite sides.
  let side (d : ℕ) := if (h + d) % 2 = 0 then Z else Y
  have hcard : M ≤ (side 0).card := by
    obtain ⟨z, hz⟩ := hneZ
    obtain ⟨y, hy⟩ := hneY
    dsimp only [side]
    split
    · exact (hYZ y hy).trans (card_filter_le ..)
    · exact (hZY z hz).trans (card_filter_le ..)
  have hdeg (d : ℕ) : ∀ v ∈ side d, M ≤ ((side (d + 1)).filter (G.Adj v)).card := by
    by_cases he : (h + d) % 2 = 0
    · have ho : (h + (d + 1)) % 2 ≠ 0 := by omega
      simpa only [side, if_pos he, if_neg ho] using hZY
    · have ho : (h + (d + 1)) % 2 = 0 := by omega
      simpa only [side, if_neg he, if_pos ho] using hYZ
  have : Nonempty V := ⟨w⟩
  have hbound : Fintype.card (Pref h m s) + ({w} : Finset V).card ≤ M := by
    rw [card_singleton]; omega
  obtain ⟨p, hp⟩ := exists_ranked_tree_embedding (A := Pref h m s) G.Adj prefRank prefPar
    (fun a => side (prefRank a)) {w} (fun a ha => by have := prefRank_par a ha; omega)
    (fun a ha => by rw [ha]; exact hbound.trans hcard) (fun a ha v hv => by
      rw [← prefRank_par a ha]; exact hbound.trans (hdeg _ v hv))
  refine ⟨p, fun v => by simpa only [mem_singleton] using (hp v).2.1,
    fun b => (hp (.inr (.inl b))).2.2 Nat.one_ne_zero, ?_, ?_⟩
  · intro i b l
    rw [preSeq_apply (⇑p) i b l.castSucc]
    exact (hp (.inr (.inr (i, b, l)))).2.2 (Nat.succ_ne_zero _)
  · intro i b
    rw [preSeq_apply]
    have ho : (h + (h + 1)) % 2 ≠ 0 := by omega
    simpa only [prefRank_seq, Fin.val_last, side, if_neg ho] using
      (hp (preSeq id i b (Fin.last h))).1

end Erdos571.Heavy
