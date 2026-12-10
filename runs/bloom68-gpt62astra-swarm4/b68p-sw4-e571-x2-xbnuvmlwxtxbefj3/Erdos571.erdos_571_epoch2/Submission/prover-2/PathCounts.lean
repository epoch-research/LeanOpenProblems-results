import Submission.PathWords

/-!
# Counting ordered simple path words

Each word of length `l` has `l + 1` vertex positions. In particular the bounds include
zero length and do not require a nonempty vertex type.
-/

namespace Erdos571.Routing
open Function SimpleGraph Finset

variable {W : Type*}

section
variable [Fintype W]

/-- The ordered, vertex-injective paths with `l` edges. -/
noncomputable def validWords (G : SimpleGraph W) (l : ℕ) : Finset (Word W l) := by
  classical
  exact univ.filter (Word.Valid G)

@[simp] theorem mem_validWords {G : SimpleGraph W} {l : ℕ} {p : Word W l} :
    p ∈ validWords G l ↔ Word.Valid G p := by simp [validWords]

@[simp] theorem validWords_zero (G : SimpleGraph W) : validWords G 0 = univ := by
  ext p
  simp only [mem_validWords, mem_univ, iff_true]
  exact ⟨fun i j _ ↦ Fin.ext (by omega), fun i ↦ i.elim0⟩

@[simp] theorem card_validWords_zero (G : SimpleGraph W) :
    (validWords G 0).card = Fintype.card W := by simp [Word]

end

private def front {l : ℕ} (p : Word W (l + 1)) : Word W l := fun i ↦ p i.castSucc
private def back {l : ℕ} (p : Word W (l + 1)) : Word W l := fun i ↦ p i.succ

private theorem front_valid {G : SimpleGraph W} {l : ℕ} {p : Word W (l + 1)} (hp : Word.Valid G p) :
    Word.Valid G (front p) :=
  ⟨hp.1.comp (Fin.castSucc_injective _), fun i ↦ hp.2 i.castSucc⟩

private theorem back_valid {G : SimpleGraph W} {l : ℕ} {p : Word W (l + 1)} (hp : Word.Valid G p) :
    Word.Valid G (back p) :=
  ⟨hp.1.comp (Fin.succ_injective _), fun i ↦ hp.2 i.succ⟩

private theorem snoc_valid {G : SimpleGraph W} {l : ℕ} {p : Word W l} {z : W}
    (hp : Word.Valid G p) (ha : G.Adj (p (Fin.last l)) z) (hz : z ∉ Set.range p) :
    Word.Valid G (Fin.snoc p z : Word W (l + 1)) := by
  refine ⟨Fin.snoc_injective_iff.mpr ⟨hp.1, hz⟩, ?_⟩
  intro j
  induction j using Fin.lastCases with
  | last => simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using ha
  | cast i =>
    change G.Adj ((Fin.snoc p z : Word W (l + 1)) i.castSucc.castSucc)
      ((Fin.snoc p z : Word W (l + 1)) i.succ.castSucc)
    simpa only [Fin.snoc_castSucc] using hp.2 i

private theorem seg_entire {l : ℕ} (p : Word W l) (h : 0 + l ≤ l) :
    Word.seg p 0 l h = p := by
  funext t
  exact congrArg p (Fin.ext (Nat.zero_add _))

variable [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj] {D d : ℕ}

/-- Encode a member of `A` by its projection in `B` and a neighbor of a specified
vertex of the projection. -/
private theorem card_le_mul_of_projection {α β : Type*} (hD : ∀ w, G.degree w ≤ D)
    (A : Finset α) (B : Finset β) (f : α → β) (g : α → W) (tip : β → W)
    (hf : ∀ p ∈ A, f p ∈ B) (hg : ∀ p ∈ A, G.Adj (tip (f p)) (g p))
    (hinj : ∀ p q, f p = f q → g p = g q → p = q) : A.card ≤ B.card * D := by
  classical
  calc
    A.card = ∑ b ∈ B, (A.filter fun p ↦ f p = b).card := card_eq_sum_card_fiberwise hf
    _ ≤ ∑ _b ∈ B, D := by
      refine sum_le_sum fun b _ ↦ le_trans ?_ (hD (tip b))
      change (A.filter fun p ↦ f p = b).card ≤ (G.neighborFinset (tip b)).card
      apply card_le_card_of_injOn g
      · intro p hp
        obtain ⟨hpA, eq⟩ := mem_filter.mp hp
        exact (G.mem_neighborFinset _ _).mpr (eq ▸ hg p hpA)
      · intro p hp q hq h
        exact hinj p q ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
    _ = B.card * D := by simp

private theorem card_le_of_front {l : ℕ} (hD : ∀ w, G.degree w ≤ D)
    (A : Finset (Word W (l + 1))) (B : Finset (Word W l))
    (hv : ∀ p ∈ A, Word.Valid G p) (hf : ∀ p ∈ A, front p ∈ B) :
    A.card ≤ B.card * D := by
  refine card_le_mul_of_projection hD A B front (fun p ↦ p (Fin.last (l + 1)))
    (fun b ↦ b (Fin.last l)) hf (fun p hp ↦ (hv p hp).2 (Fin.last l)) ?_
  intro p q h₁ h₂
  funext i
  induction i using Fin.lastCases with
  | last => exact h₂
  | cast j => exact congrFun h₁ j

private theorem card_le_of_back {l : ℕ} (hD : ∀ w, G.degree w ≤ D)
    (A : Finset (Word W (l + 1))) (B : Finset (Word W l))
    (hv : ∀ p ∈ A, Word.Valid G p) (hb : ∀ p ∈ A, back p ∈ B) :
    A.card ≤ B.card * D := by
  refine card_le_mul_of_projection hD A B back (fun p ↦ p 0) (fun b ↦ b 0) hb
    (fun p hp ↦ ((hv p hp).2 0).symm) ?_
  intro p q h₁ h₂
  funext i
  induction i using Fin.cases with
  | zero => exact h₂
  | succ j => exact congrFun h₁ j

open Classical in
omit [DecidableRel G.Adj] in
private theorem card_start_zero_le (v : W) :
    ((validWords G 0).filter (fun p ↦ p 0 = v)).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  funext i
  have hi : i = 0 := Fin.ext (by omega)
  rw [hi]
  exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm

open Classical in
/-- There are at most `D ^ l` ordered simple paths of length `l` from a fixed start. -/
theorem card_validWords_start_le (hD : ∀ w, G.degree w ≤ D) (l : ℕ) (v : W) :
    ((validWords G l).filter (fun p ↦ p 0 = v)).card ≤ D ^ l := by
  induction l with
  | zero => simpa using card_start_zero_le (G := G) v
  | succ l ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right D ih)
    apply card_le_of_front hD
    · exact fun _ hp ↦ mem_validWords.mp (mem_filter.mp hp).1
    · intro p hp
      exact mem_filter.mpr ⟨mem_validWords.mpr (front_valid (mem_validWords.mp (mem_filter.mp hp).1)),
        (mem_filter.mp hp).2⟩

open Classical in
/-- The same estimate with the last vertex prescribed. -/
theorem card_validWords_end_le (hD : ∀ w, G.degree w ≤ D) (l : ℕ) (v : W) :
    ((validWords G l).filter (fun p ↦ p (Fin.last l) = v)).card ≤ D ^ l := by
  induction l with
  | zero => simpa using card_start_zero_le (G := G) v
  | succ l ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right D ih)
    apply card_le_of_back hD
    · exact fun _ hp ↦ mem_validWords.mp (mem_filter.mp hp).1
    · intro p hp
      exact mem_filter.mpr ⟨mem_validWords.mpr (back_valid (mem_validWords.mp (mem_filter.mp hp).1)),
        (mem_filter.mp hp).2⟩

/-- Total count, partitioning by the initial vertex. -/
theorem card_validWords_le (hD : ∀ w, G.degree w ≤ D) (l : ℕ) :
    (validWords G l).card ≤ Fintype.card W * D ^ l := by
  classical
  calc
    _ = ∑ v : W, ((validWords G l).filter fun p ↦ p 0 = v).card :=
      card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
    _ ≤ ∑ _v : W, D ^ l := sum_le_sum fun v _ ↦ card_validWords_start_le hD l v
    _ = _ := by simp

open Classical in
private theorem card_front_fiber_ge (hd : ∀ w, d ≤ G.degree w) {l : ℕ}
    (p : Word W l) (hp : Word.Valid G p) :
    d - (l + 1) ≤ ((validWords G (l + 1)).filter fun q ↦ front q = p).card := by
  let used : Finset W := univ.image p
  let nbrs := G.neighborFinset (p (Fin.last l))
  have hu : used.card ≤ l + 1 := by simpa [used] using (card_image_le (s := univ) (f := p))
  have hn : d ≤ nbrs.card := hd _
  calc
    d - (l + 1) ≤ nbrs.card - used.card := by omega
    _ ≤ (nbrs \ used).card := le_card_sdiff _ _
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun z ↦ (Fin.snoc p z : Word W (l + 1)))
      · intro z hz
        obtain ⟨hza, hzu⟩ := mem_sdiff.mp hz
        have ha := (G.mem_neighborFinset _ _).mp hza
        have hzr : z ∉ Set.range p := by
          rintro ⟨i, rfl⟩
          exact hzu (mem_image_of_mem _ (mem_univ i))
        exact mem_filter.mpr ⟨mem_validWords.mpr (snoc_valid hp ha hzr),
          Fin.init_snoc (α := fun _ : Fin (l + 2) ↦ W) z p⟩
      · exact (Fin.snoc_right_injective (α := fun _ : Fin (l + 2) ↦ W) p).injOn

/-- Greedy extensions: at the last step at most `l` vertices are unavailable. -/
theorem le_card_validWords (hd : ∀ w, d ≤ G.degree w) (l : ℕ) :
    Fintype.card W * (d - l) ^ l ≤ (validWords G l).card := by
  classical
  induction l with
  | zero => simp
  | succ l ih =>
    let b := d - (l + 1)
    have hle : b ≤ d - l := by dsimp [b]; omega
    calc
      Fintype.card W * b ^ (l + 1) = (Fintype.card W * b ^ l) * b := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ (validWords G l).card * b := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle l)).trans ih)
      _ = ∑ _p ∈ validWords G l, b := by simp
      _ ≤ ∑ p ∈ validWords G l, ((validWords G (l + 1)).filter fun q ↦ front q = p).card :=
        sum_le_sum fun p hp ↦ card_front_fiber_ge hd p (mem_validWords.mp hp)
      _ = (validWords G (l + 1)).card :=
        (card_eq_sum_card_fiberwise
          (fun _ hq ↦ mem_validWords.mpr (front_valid (mem_validWords.mp hq)))).symm

/-- A form of the lower bound with a chosen branching factor `B`. -/
theorem mul_pow_le_card_validWords (hd : ∀ w, d ≤ G.degree w) {B l : ℕ} (hB : B + l ≤ d) :
    Fintype.card W * B ^ l ≤ (validWords G l).card :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : B ≤ d - l) l)).trans (le_card_validWords hd l)

open Classical in
/-- A subword at a prescribed position has at most one factor of `D` for each edge
outside it. The family `B` need not consist entirely of valid paths. -/
theorem card_validWords_seg_le (hD : ∀ w, G.degree w ≤ D) (r i m : ℕ) (hi : i + m ≤ r)
    (B : Finset (Word W m)) :
    ((validWords G r).filter (fun p ↦ Word.seg p i m hi ∈ B)).card ≤ B.card * D ^ (r - m) := by
  obtain ⟨e, rfl⟩ : ∃ e, r = m + e := ⟨r - m, by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction e generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst i
    simp only [Nat.add_zero, pow_zero, Nat.mul_one, seg_entire]
    exact card_le_card (fun _ hp ↦ (mem_filter.mp hp).2)
  | succ e ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    cases i with
    | zero =>
      have hi' : 0 + m ≤ m + e := by omega
      refine le_trans ?_ (Nat.mul_le_mul_right D (ih 0 hi'))
      apply card_le_of_front hD
      · exact fun _ hp ↦ mem_validWords.mp (mem_filter.mp hp).1
      · intro p hp
        obtain ⟨hv, hb⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_validWords.mpr (front_valid (mem_validWords.mp hv)), hb⟩
    | succ i =>
      have hi' : i + m ≤ m + e := by omega
      refine le_trans ?_ (Nat.mul_le_mul_right D (ih i hi'))
      apply card_le_of_back hD
      · exact fun _ hp ↦ mem_validWords.mp (mem_filter.mp hp).1
      · intro p hp
        obtain ⟨hv, hb⟩ := mem_filter.mp hp
        have heq : Word.seg (back p) i m hi' = Word.seg p (i + 1) m hi := by
          funext t
          apply congrArg p
          apply Fin.ext
          dsimp; omega
        exact mem_filter.mpr ⟨mem_validWords.mpr (back_valid (mem_validWords.mp hv)), heq ▸ hb⟩

open Classical in
/-- Union bound over all locations of an `m`-edge segment from `B`. -/
theorem card_validWords_contains_seg_le (hD : ∀ w, G.degree w ≤ D) (r m : ℕ)
    (B : Finset (Word W m)) :
    ((validWords G r).filter (fun p ↦ ∃ i, ∃ hi : i + m ≤ r, Word.seg p i m hi ∈ B)).card ≤
      (r - m + 1) * (B.card * D ^ (r - m)) := by
  let A (i : ℕ) : Finset (Word W r) := if hi : i + m ≤ r then
    (validWords G r).filter (fun p ↦ Word.seg p i m hi ∈ B) else ∅
  calc
    _ ≤ ((range (r - m + 1)).biUnion A).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hv, i, hi, hb⟩ := mem_filter.mp hp
      refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
      simpa only [A, dif_pos hi, mem_filter] using And.intro hv hb
    _ ≤ ∑ i ∈ range (r - m + 1), (A i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range (r - m + 1), B.card * D ^ (r - m) := by
      refine sum_le_sum fun i _ ↦ ?_
      by_cases hi : i + m ≤ r
      · simpa only [A, dif_pos hi] using card_validWords_seg_le hD r i m hi B
      · simp [A, hi]
    _ = _ := by simp

open Classical in
/-- Union bound for bad segments of any of the given lengths, at arbitrary positions.
For positive lengths up to `k`, take `J = Finset.Icc 1 k`. -/
theorem card_validWords_any_seg_le (hD : ∀ w, G.degree w ≤ D) (r : ℕ) (J : Finset ℕ)
    (B : (j : ℕ) → Finset (Word W j)) :
    ((validWords G r).filter (fun p ↦ ∃ j ∈ J, ∃ i, ∃ hi : i + j ≤ r, Word.seg p i j hi ∈ B j)).card ≤
      ∑ j ∈ J, (r - j + 1) * ((B j).card * D ^ (r - j)) := by
  let A (j : ℕ) := (validWords G r).filter
    (fun p ↦ ∃ i, ∃ hi : i + j ≤ r, Word.seg p i j hi ∈ B j)
  calc
    _ ≤ (J.biUnion A).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hv, j, hj, hseg⟩ := mem_filter.mp hp
      exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hv, hseg⟩⟩
    _ ≤ ∑ j ∈ J, (A j).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun j _ ↦ card_validWords_contains_seg_le hD r j (B j)

end Erdos571.Routing
