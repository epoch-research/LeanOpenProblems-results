import Submission.RouteDefs

/-!
# Routing through alternating pools

Start the route at `y` with the given tail. At each subsequent hop, forbid
all vertices already used as well as the external taboo set. Intermediate
terminals are chosen outside this union from the next pool. The prescribed
terminal `x` is reserved from the start, so the last hop can end there.
-/

namespace Erdos571.Anchor

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Reverse a clean route in an undirected graph. -/
private theorem reverseClean {n : ℕ} {x y : V} {T : Finset V} (h : Clean G n x y T) :
    Clean G n y x T := by
  obtain ⟨p, hw, hi, hx, hy, ha⟩ := h
  refine ⟨fun i => p i.rev, ?_, hi.comp Fin.rev_injective, ?_, ?_, ?_⟩
  · intro i
    simpa only [Fin.rev_castSucc, Fin.rev_succ] using (hw i.rev).symm
  · simpa only [Fin.rev_zero] using hy
  · simpa only [Fin.rev_last] using hx
  · intro i h0 hl
    exact ha i.rev (Fin.rev_ne_iff.mpr (by simpa only [Fin.rev_zero] using hl))
      (Fin.rev_ne_iff.mpr (by simpa only [Fin.rev_last] using h0))

private def used [DecidableEq V] {n : ℕ} (p : Seq V n) : Finset V := Finset.univ.image p

private theorem card_used_le [DecidableEq V] {n : ℕ} (p : Seq V n) : (used p).card ≤ n + 1 := by
  simpa only [used, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_image_le (s := Finset.univ) (f := p))

/-- Append a hop to a tail, keeping exactly one copy of the common endpoint.
The new endpoint is fresh; every internal vertex of the hop avoids the whole
tail. This works also when the initial tail has length zero. -/
private theorem appendHop [DecidableEq V] {n j : ℕ} {y z : V} {B : Finset V} (p : Seq V n)
    (hp : Walking G p) (hpi : Function.Injective p) (hy : p 0 = y)
    (ha : ∀ i : Fin (n + 1), i ≠ 0 → p i ∉ B) (hz : z ∉ used p)
    (hop : Clean G j (p (Fin.last n)) z (B ∪ used p)) : Clean G (n + j) y z B := by
  obtain ⟨q, hq, hqi, hq0, hqz, hqa⟩ := hop
  let t : Seq V (n + j) := Fin.append (m := n) (n := j + 1) (fun i : Fin n => p i.castSucc) q
  let pos (i : Fin (n + 1)) : Fin (n + j + 1) := ⟨i.val, by omega⟩
  have left (i : Fin (n + 1)) : t (pos i) = p i := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact (Fin.append_right _ q 0).trans hq0
    · exact Fin.append_left _ q k
  have right (i : Fin (j + 1)) : t (Fin.natAdd n i) = q i := Fin.append_right _ q i
  have fresh (i : Fin (j + 1)) (h0 : i ≠ 0) : q i ∉ used p := by
    by_cases hl : i = Fin.last j
    · simpa only [hl, hqz] using hz
    · exact fun h => hqa i h0 hl (Finset.mem_union_right _ h)
  refine ⟨t, ?_, ?_, (left 0).trans hy, (right (Fin.last j)).trans hqz, ?_⟩
  · intro i
    refine Fin.addCases (m := n) (n := j)
      (motive := fun k => G.Adj (t k.castSucc) (t k.succ)) ?_ ?_ i
    · intro k
      change G.Adj (t (pos k.castSucc)) (t (pos k.succ))
      rw [left, left]
      exact hp k
    · intro k
      change G.Adj (t (Fin.natAdd n k.castSucc)) (t (Fin.natAdd n k.succ))
      rw [right, right]
      exact hq k
  · refine Fin.append_injective_iff.mpr ⟨hpi.comp (Fin.castSucc_injective n), hqi, ?_⟩
    intro i k he
    by_cases hk : k = 0
    · subst k
      exact i.castSucc_ne_last (hpi (he.trans hq0))
    · apply fresh k hk
      rw [← he]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro i
    refine Fin.addCases (m := n) (n := j + 1)
      (motive := fun k => k ≠ 0 → k ≠ Fin.last (n + j) → t k ∉ B) ?_ ?_ i
    · intro k h0 _
      have hk : k.castSucc ≠ 0 := fun h => h0 (Fin.ext (congrArg (@Fin.val (n + 1)) h))
      change t (pos k.castSucc) ∉ B
      rw [left]
      exact ha _ hk
    · intro k h0 hl
      rw [right]
      by_cases hk : k = 0
      · subst k
        rw [hq0]
        exact ha _ (fun h => h0 (Fin.ext (congrArg (@Fin.val (n + 1)) h)))
      · exact fun h => hqa k hk (fun e => hl (by subst k; rfl)) (Finset.mem_union_left _ h)

private theorem tailOfClean {n : ℕ} {y z : V} {P B : Finset V} (h : Clean G n y z B)
    (hz : z ∈ P) (hb : z ∉ B) : Tail G n y P B := by
  obtain ⟨p, hw, hi, hy, hlast, ha⟩ := h
  refine ⟨p, hw, hi, hy, hlast ▸ hz, ?_⟩
  intro i h0
  by_cases hl : i = Fin.last n
  · simpa only [hl, hlast] using hb
  · exact ha i h0 hl

/-- Route exactly `l` rich hops of length `j` using alternating pools,
then a tail of length `r`. Only the internal vertices avoid the given taboo;
in particular `r = 0` and taboo sets containing either endpoint are allowed. -/
theorem weave (j l r m : ℕ) (hj : 1 ≤ j) (hl : 1 ≤ l) :
    ∃ H M b : ℕ, ∀ {V : Type u} (G : SimpleGraph V) (X S : Finset V) (x y : V),
      H ≤ X.card → H ≤ S.card → (∀ a ∈ X, ∀ s ∈ S, Rich G j M a s) →
      (if Odd l then x ∈ X else x ∈ S) → x ≠ y →
      (∀ T : Finset V, T.card ≤ b → Tail G r y S T) → Rich G (l * j + r) m x y := by
  let M := m + 1 + (l * j + r)
  refine ⟨M + 1, M, m + 1, ?_⟩
  intro V G X S x y hX hS hcross hx hxy htail A hA
  classical
  let B := insert x A
  have hB : B.card ≤ m + 1 := (Finset.card_insert_le x A).trans (Nat.add_le_add_right hA 1)
  let pool (i : ℕ) := if Odd i then X else S
  have size (i : ℕ) : M < (pool i).card := by
    by_cases hi : Odd i
    · simpa only [pool, if_pos hi] using Nat.lt_of_succ_le hX
    · simpa only [pool, if_neg hi] using Nat.lt_of_succ_le hS
  have nextRich (i : ℕ) (s : V) (hs : s ∈ pool i) (z : V) (hz : z ∈ pool (i + 1)) :
      Rich G j M s z := by
    by_cases hi : Odd i
    · exact hcross s (by simpa [pool, hi] using hs) z (by simpa [pool, Nat.odd_add_one, hi] using hz)
    · intro T hT
      exact reverseClean (hcross z (by simpa [pool, Nat.odd_add_one, hi] using hz)
        s (by simpa [pool, hi] using hs) T hT)
  -- Before the last hop the prefix occupies at most `l*j+r` vertices, since `j ≥ 1`.
  have bound {i : ℕ} (hi : i < l) (p : Seq V (i * j + r)) : (B ∪ used p).card ≤ M := by
    have hlen := Nat.mul_le_mul_right j (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hlen
    have hv := card_used_le p
    have hu := Finset.card_union_le B (used p)
    dsimp [M]
    omega
  have advance {i : ℕ} (hi : i < l) (p : Seq V (i * j + r)) (hw : Walking G p)
      (hinj : Function.Injective p) (hy : p 0 = y) (hs : p (Fin.last _) ∈ pool i)
      (ha : ∀ k, k ≠ 0 → p k ∉ B) (z : V) (hz : z ∈ pool (i + 1)) (hf : z ∉ used p) :
      Clean G ((i + 1) * j + r) y z B := by
    rw [Nat.succ_mul, Nat.add_right_comm (i * j) j r]
    exact appendHop p hw hinj hy ha hf (nextRich i _ hs z hz _ (bound hi p))
  -- Every proper prefix ends at an unconstrained fresh member of the current pool.
  have prefixes : ∀ i : ℕ, i < l → Tail G (i * j + r) y (pool i) B := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa [pool] using htail B hB
    | succ i ih =>
      intro hi
      obtain ⟨p, hw, hinj, hy, hs, ha⟩ := ih (by omega)
      obtain ⟨z, hz, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card
        ((bound (by omega) p).trans_lt (size (i + 1)))
      have hfb : z ∉ B := fun h => hf (Finset.mem_union_left _ h)
      have hfu : z ∉ used p := fun h => hf (Finset.mem_union_right _ h)
      exact tailOfClean (advance (by omega) p hw hinj hy hs ha z hz hfu) hz hfb
  -- Reserve `x` for the last hop. It is neither the starting vertex nor
  -- any later vertex, even if the original tail had length zero.
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  change l = i + 1 at hi
  obtain ⟨p, hw, hinj, hy, hs, ha⟩ := prefixes i (by omega)
  have hxpool : x ∈ pool (i + 1) := by
    by_cases ho : Odd l <;> simpa [pool, ← hi, ho] using hx
  have hf : x ∉ used p := by
    intro h
    obtain ⟨k, _, he⟩ := Finset.mem_image.mp h
    by_cases hk : k = 0
    · subst k
      exact hxy (he.symm.trans hy)
    · exact ha k hk (Finset.mem_insert.mpr (Or.inl he))
  have h := advance (by omega) p hw hinj hy hs ha x hxpool hf
  rw [← hi] at h
  obtain ⟨q, hqw, hqi, hqx, hqy, hqa⟩ := reverseClean h
  exact ⟨q, hqw, hqi, hqx, hqy, fun k h0 hl hmem =>
    hqa k h0 hl (Finset.mem_insert_of_mem hmem)⟩

end Erdos571.Anchor
