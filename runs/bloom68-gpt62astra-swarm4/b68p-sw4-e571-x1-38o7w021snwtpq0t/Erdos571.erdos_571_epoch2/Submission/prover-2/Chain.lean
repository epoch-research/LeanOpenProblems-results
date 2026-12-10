import Submission.HeavyDefs
import Submission.RowJoin

/-! Alternating chains of rich pairs, with prescribed endpoints and a forbidden set. -/

namespace Erdos571.Lift

open Finset

namespace Chain

variable {V : Type} {G : SimpleGraph V} {j L : ℕ} {X Y : Finset V} {x y : V}

/-- A forbidden vertex hits the interior of at most one row in a rich packing. -/
private theorem clean_rich (F : Finset V) (hr : Rich G j L x y) (hL : F.card < L) :
    ∃ p : Row V j, Row.isPath G p ∧ p.first = x ∧ p.last = y ∧ Disjoint p.inner F := by
  classical
  obtain ⟨S, hS, hpath, hpack⟩ := hr
  let hit (v : V) := S.filter (fun p => v ∈ p.inner)
  have hone (v : V) : (hit v).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hpS, hvp⟩ := mem_filter.mp hp
    obtain ⟨hqS, hvq⟩ := mem_filter.mp hq
    by_contra hpq
    exact disjoint_left.mp (hpack p hpS q hqS hpq) hvp hvq
  have hbad : (F.biUnion hit).card ≤ F.card := calc
    _ ≤ F.card * 1 := card_biUnion_le_card_mul _ _ _ fun v _ => hone v
    _ = _ := Nat.mul_one _
  obtain ⟨p, hp, hn⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_lt (hL.trans_le hS))
  obtain ⟨hpG, h₀, h₁⟩ := hpath p hp
  refine ⟨p, hpG, h₀, h₁, disjoint_left.mpr ?_⟩
  intro v hv hvF
  exact hn (mem_biUnion.mpr ⟨v, hvF, mem_filter.mpr ⟨hp, hv⟩⟩)

open Classical in
/-- Select the first of `k+1` blocks when a nonempty tail will follow. Its other
endpoint is a fresh junction on the opposite side, distinct from the final `y`. -/
private theorem head_block {k : ℕ} (F : Finset V)
    (hL : F.card+1 < L) (hX : F.card+1 < X.card) (hY : F.card+1 < Y.card)
    (hsep : Disjoint X Y) (hr : ∀ a ∈ X, ∀ b ∈ Y, Rich G j L a b)
    (hx : if (k+1) % 2 = 1 then x ∈ X else x ∈ Y) (hy : y ∈ Y) :
    ∃ (z : V) (p : Row V j), (if k % 2 = 1 then z ∈ X else z ∈ Y) ∧
      z ∉ F ∧ z ≠ y ∧ Row.isPath G p ∧ p.first = x ∧ p.last = z ∧
      Disjoint p.inner (insert y F) := by
  classical
  have hD : (insert y F).card < L := (card_insert_le y F).trans_lt hL
  by_cases hk : k % 2 = 1
  · have hpar : (k+1) % 2 ≠ 1 := by omega
    have hxY : x ∈ Y := by simpa [hpar] using hx
    obtain ⟨z, hz, hzF⟩ := exists_mem_notMem_of_card_lt_card (Nat.lt_of_succ_lt hX)
    have hne : z ≠ y := fun e => disjoint_left.mp hsep hz (e ▸ hy)
    obtain ⟨p, hp, h₀, h₁, hd⟩ := clean_rich _ (hr z hz x hxY) hD
    exact ⟨z, RowJoin.reverse p, by simpa [hk] using hz, hzF, hne,
      RowJoin.reverse_path hp, (RowJoin.reverse_first p).trans h₁,
      (RowJoin.reverse_last p).trans h₀, hd.mono_left (RowJoin.reverse_inner_subset p)⟩
  · have hpar : (k+1) % 2 = 1 := by omega
    have hxX : x ∈ X := by simpa [hpar] using hx
    obtain ⟨z, hz, hzD⟩ := exists_mem_notMem_of_card_lt_card ((card_insert_le y F).trans_lt hY)
    obtain ⟨p, hp, h₀, h₁, hd⟩ := clean_rich _ (hr x hxX z hz) hD
    exact ⟨z, p, by simpa [hk] using hz, fun h => hzD (mem_insert_of_mem h),
      fun e => hzD (e ▸ mem_insert_self ..), hp, h₀, h₁, hd⟩

/-- Reserve `j+1` vertices of the budget per block. After the first choice all
of its vertices, including both endpoints, are forbidden to the tail's interior. -/
private theorem chain_with_budget {B : ℕ} (hj : 0 < j) (hL : B ≤ L)
    (hX : B ≤ X.card) (hY : B ≤ Y.card) (hsep : Disjoint X Y)
    (hr : ∀ a ∈ X, ∀ b ∈ Y, Rich G j L a b)
    (h : ℕ) (F : Finset V) (x y : V) (hh : 0 < h) (hbudget : F.card + h*(j+1) ≤ B)
    (hx : if h % 2 = 1 then x ∈ X else x ∈ Y) (hy : y ∈ Y) (hne : x ≠ y) :
    ∃ p : Row V (h*j), Row.isPath G p ∧ p.first = x ∧ p.last = y ∧ Disjoint p.inner F := by
  classical
  induction h generalizing F x with
  | zero => omega
  | succ k ih =>
    have room : F.card + 1 < B := by
      rw [Nat.succ_mul] at hbudget
      omega
    by_cases hk : k = 0
    · subst k
      have hxX : x ∈ X := by simpa using hx
      rw [show Nat.succ 0 * j = j by simp]
      exact clean_rich F (hr x hxX y hy) ((Nat.lt_of_succ_lt room).trans_le hL)
    obtain ⟨z, p, hzside, hzF, hzy, hp, hp₀, hp₁, hpdis⟩ := head_block (k := k) F
      (room.trans_le hL) (room.trans_le hX) (room.trans_le hY) hsep hr hx hy
    let H := F ∪ p.verts
    have hbudget' : H.card + k*(j+1) ≤ B := by
      have hcard : p.verts.card ≤ j+1 := by
        simpa only [Row.verts, card_univ, Fintype.card_fin] using
          (card_image_le (s := univ) (f := p))
      have hu : H.card ≤ F.card + p.verts.card := card_union_le ..
      rw [Nat.succ_mul] at hbudget
      omega
    obtain ⟨q, hq, hq₀, hq₁, hqdis⟩ := ih H z (Nat.pos_of_ne_zero hk) hbudget' hzside hzy
    have hyfree : y ∉ p.verts := by
      intro hyv
      rcases RowJoin.verts_cases hyv with eq | eq | hi
      · exact hne (eq.trans hp₀).symm
      · exact hzy (eq.trans hp₁).symm
      · exact disjoint_left.mp hpdis hi (mem_insert_self ..)
    obtain ⟨f, hf, hf₀, hf₁, hinner⟩ := RowJoin.append_at p q hp hq (hp₁.trans hq₀.symm) (by
      intro v hvp hvq
      rcases RowJoin.verts_cases hvq with eq | eq | hi
      · exact (eq.trans hq₀).trans hp₁.symm
      · exact (hyfree ((eq.trans hq₁) ▸ hvp)).elim
      · exact (disjoint_left.mp hqdis hi (mem_union_right _ hvp)).elim)
    rw [Nat.succ_mul, Nat.add_comm (k*j) j]
    refine ⟨f, hf, hf₀.trans hp₀, hf₁.trans hq₁, disjoint_left.mpr ?_⟩
    intro v hv hvF
    rcases mem_union.mp (hinner hv) with hi | hb
    · exact disjoint_left.mp hpdis hi (mem_insert_of_mem hvF)
    · rcases RowJoin.before_cases hb with eq | hi
      · exact hzF ((eq.trans hq₀) ▸ hvF)
      · exact disjoint_left.mp hqdis hi (mem_union_left _ hvF)

end Chain

/-- Build an alternating chain of exactly `h` rich blocks of length `j`. Only
the interior must avoid `F`: either prescribed endpoint may itself be forbidden. -/
theorem rich_chain (j h N : ℕ) (hj : 0 < j) (hh : 0 < h) :
    ∃ T : ℕ, ∀ {V : Type} (G : SimpleGraph V) (X Y F : Finset V) (L : ℕ) (x y : V),
      T ≤ L → T ≤ X.card → T ≤ Y.card → F.card ≤ N → Disjoint X Y →
      (∀ a ∈ X, ∀ b ∈ Y, Rich G j L a b) →
      (if h % 2 = 1 then x ∈ X else x ∈ Y) → y ∈ Y → x ≠ y →
      ∃ p : Row V (h*j), Row.isPath G p ∧ p.first = x ∧ p.last = y ∧ Disjoint p.inner F := by
  refine ⟨N + h*(j+1), ?_⟩
  intro V G X Y F L x y hL hX hY hF hsep hr hx hy hne
  exact Chain.chain_with_budget hj hL hX hY hsep hr h F x y hh
    (Nat.add_le_add_right hF _) hx hy hne

end Erdos571.Lift
