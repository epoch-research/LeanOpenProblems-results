import Submission.Rotor.Core
import Submission.Rotor.Heights

/-!
# The graph of a height word

Edges seek the first occurrence of the chosen neighboring level in the strict
suffix. To label the graph integrally, the backwards scan of a suffix of length
`n` uses registers scaled by `2^n`.
-/

namespace ErdosRotor
namespace WordGraph

open Heights

private def Adjacent {s : ℕ} (a b : Level s) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val

private lemma chain_finRange {s n : ℕ} (f : Fin n → Level s)
    (hf : ∀ i j : Fin n, j.val = i.val + 1 → Adjacent (f i) (f j)) :
    ((List.finRange n).map f).IsChain Adjacent := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have h₁ : i + 1 < n := by simpa using hi
  simpa only [List.getElem_map, List.getElem_finRange, Fin.cast_mk] using
    hf ⟨i, by omega⟩ ⟨i+1, h₁⟩ rfl

private lemma head_map_finRange {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α) :
    ((List.finRange n).map f).head? = some (f ⟨0, hn⟩) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa using hn)]
  simp

private lemma last_map_finRange {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α) :
    ((List.finRange n).map f).getLast? = some (f ⟨n-1, by omega⟩) := by
  rw [List.getLast?_eq_getElem?]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp

private def beforeTop (s : ℕ) : Level s := ⟨2*s-1, by omega⟩
private def levelOne (s : ℕ) (hs : 0 < s) : Level s := ⟨1, by omega⟩

private lemma down_chain (s : ℕ) : (down s).IsChain Adjacent := by
  apply chain_finRange
  intro i j hij
  have hj := j.isLt
  exact Or.inr (show (2*s - (j.val+1)) + 1 = 2*s - (i.val+1) by omega)

private lemma up_chain (s : ℕ) : (up s).IsChain Adjacent := by
  apply chain_finRange
  intro i j hij
  exact Or.inl (show (i.val+1) + 1 = j.val+1 by omega)

private lemma tail_chain (s : ℕ) : (Heights.tail s).IsChain Adjacent := by
  apply chain_finRange
  intro i j hij
  have hj := j.isLt
  exact Or.inr (show (2*s - (j.val+1)) + 1 = 2*s - (i.val+1) by omega)

private lemma down_head (s : ℕ) (hs : 0 < s) : (down s).head? = some (beforeTop s) := by
  rw [down, head_map_finRange (by omega)]
  rfl

private lemma down_last (s : ℕ) (hs : 0 < s) : (down s).getLast? = some (0 : Level s) := by
  rw [down, last_map_finRange (by omega)]
  congr 1
  apply Fin.ext
  simp
  omega

private lemma up_head (s : ℕ) (hs : 0 < s) : (up s).head? = some (levelOne s hs) := by
  rw [up, head_map_finRange (by omega)]
  rfl

private lemma up_last (s : ℕ) (hs : 0 < s) : (up s).getLast? = some (top s) := by
  rw [up, last_map_finRange (by omega)]
  congr 1
  apply Fin.ext
  change (2*s-1)+1 = 2*s
  omega

private lemma tail_head (s : ℕ) (hs : 0 < s) :
    (Heights.tail s).head? = some (beforeTop s) := by
  rw [Heights.tail, head_map_finRange hs]
  rfl

private lemma tail_last (s : ℕ) (hs : 0 < s) : (Heights.tail s).getLast? = some (mid s) := by
  rw [Heights.tail, last_map_finRange hs]
  congr 1
  apply Fin.ext
  change 2*s - ((s-1)+1) = s
  omega

private lemma excursion_chain (s : ℕ) (hs : 0 < s) :
    (excursion s).IsChain Adjacent := by
  apply (down_chain s).append (up_chain s)
  simp [down_last s hs, up_head s hs, Adjacent, levelOne]

private lemma excursion_head (s : ℕ) (hs : 0 < s) :
    (excursion s).head? = some (beforeTop s) := by
  simp [excursion, down_head s hs]

private lemma excursion_last (s : ℕ) (hs : 0 < s) :
    (excursion s).getLast? = some (top s) := by
  simp [excursion, up_last s hs]

private lemma top_beforeTop (s : ℕ) (hs : 0 < s) : Adjacent (top s) (beforeTop s) :=
  Or.inr (show (2*s-1)+1 = 2*s by omega)

private lemma loops_chain (s : ℕ) (hs : 0 < s) (t : ℕ) :
    (top s :: (List.replicate t (excursion s)).flatten).IsChain Adjacent ∧
    (top s :: (List.replicate t (excursion s)).flatten).getLast? = some (top s) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hrep : (List.replicate (t+1) (excursion s)).flatten =
        (List.replicate t (excursion s)).flatten ++ excursion s := by
      rw [List.replicate_add, List.flatten_append]
      simp
    rw [hrep, ← List.cons_append]
    refine ⟨ih.1.append (excursion_chain s hs) ?_, ?_⟩
    · simp [ih.2, excursion_head s hs, top_beforeTop s hs]
    · rw [List.getLast?_append, excursion_last s hs]; rfl

private lemma reverseWord_chain (s t : ℕ) (hs : 0 < s) :
    (reverseWord s t).IsChain Adjacent := by
  have h := loops_chain s hs t
  change ((top s :: (List.replicate t (excursion s)).flatten) ++
    Heights.tail s).IsChain Adjacent
  apply h.1.append (tail_chain s)
  simp [h.2, tail_head s hs, top_beforeTop s hs]

private lemma word_chain (s t : ℕ) (hs : 0 < s) : (word s t).IsChain Adjacent := by
  rw [word, List.isChain_reverse]
  exact (reverseWord_chain s t hs).imp (fun _ _ h => h.symm)

private lemma word_start {s t : ℕ} (hs : 0 < s) (i : Fin (word s t).length)
    (hi : i.val = 0) : (word s t).get i = mid s := by
  have h : (word s t).head? = some (mid s) := by
    change (reverseWord s t).reverse.head? = some (mid s)
    rw [List.head?_reverse]
    change ((top s :: (List.replicate t (excursion s)).flatten) ++
      Heights.tail s).getLast? = some (mid s)
    rw [List.getLast?_append, tail_last s hs]; rfl
  rw [List.head?_eq_getElem?, ← hi, List.getElem?_eq_getElem i.isLt] at h
  exact Option.some.inj h

private lemma word_last {s t : ℕ} (i : Fin (word s t).length)
    (hi : i.val + 1 = (word s t).length) : (word s t).get i = top s := by
  have h : (word s t).getLast? = some (top s) := by simp [word, reverseWord]
  have he : (word s t).length - 1 = i.val := by omega
  rw [List.getLast?_eq_getElem?, he, List.getElem?_eq_getElem i.isLt] at h
  exact Option.some.inj h

/-- The level reached by a unit step, if it lies inside the register range. -/
def neighbor {s : ℕ} (a : Level s) (b : Bool) : Option (Level s) :=
  if b then
    if h : a.val + 1 < 2*s+1 then some ⟨a.val+1, h⟩ else none
  else
    if h : 0 < a.val then some ⟨a.val-1, by omega⟩ else none

lemma neighbor_eq_some_iff {s : ℕ} {a l : Level s} {b : Bool} :
    neighbor a b = some l ↔ (l.val : ℤ) = (a.val : ℤ) + sign b := by
  have ha := a.isLt
  have hl := l.isLt
  cases b <;> simp only [neighbor, sign, Bool.false_eq_true, ↓reduceIte] <;> split
  all_goals simp only [Option.some.injEq, Fin.ext_iff, reduceCtorEq, false_iff]
  all_goals omega

private abbrev after {s : ℕ} (w : List (Level s)) (i : Fin w.length) := w.drop (i.val+1)

private def occurrence {s : ℕ} (v : List (Level s)) (l : Level s) : Option (Fin v.length) :=
  v.findFinIdx? (fun a => a == l)

private lemma occurrence_some {s : ℕ} {v : List (Level s)} {l : Level s} {j : Fin v.length} :
    occurrence v l = some j ↔
    v.get j = l ∧ ∀ m : Fin v.length, m.val < j.val → v.get m ≠ l := by
  simp only [occurrence, List.findFinIdx?_eq_some_iff, beq_iff_eq, List.get_eq_getElem,
    Fin.getElem_fin, Fin.lt_def]

private lemma occurrence_none {s : ℕ} {v : List (Level s)} {l : Level s} :
    occurrence v l = none ↔ l ∉ v := by
  simp only [occurrence, List.findFinIdx?_eq_none_iff, beq_iff_eq]
  exact ⟨fun h hm => h l hm rfl, fun h x hx he => h (he ▸ hx)⟩

private def liftAfter {s : ℕ} {w : List (Level s)} (i : Fin w.length)
    (j : Fin (after w i).length) : Fin w.length :=
  ⟨i.val + 1 + j.val, by have h := j.isLt; simp only [List.length_drop] at h; omega⟩

private def localIndex {s : ℕ} {w : List (Level s)} {i j : Fin w.length}
    (h : i.val < j.val) : Fin (after w i).length :=
  ⟨j.val - (i.val+1), by have ht := j.isLt; simp only [List.length_drop]; omega⟩

private lemma liftAfter_localIndex {s : ℕ} {w : List (Level s)} {i j : Fin w.length}
    (h : i.val < j.val) : liftAfter i (localIndex h) = j := by
  apply Fin.ext
  change i.val + 1 + (j.val - (i.val+1)) = j.val
  omega

private lemma liftAfter_get {s : ℕ} {w : List (Level s)} (i : Fin w.length)
    (j : Fin (after w i).length) : w.get (liftAfter i j) = (after w i).get j := by
  simp only [List.get_eq_getElem, List.getElem_drop, liftAfter]

private def lookup {s : ℕ} (w : List (Level s)) (i : Fin w.length) (l : Level s) : Head w.length :=
  match occurrence (after w i) l with
  | none => .lose
  | some j => .inner (liftAfter i j)

private lemma lookup_inner_iff {s : ℕ} {w : List (Level s)} {i j : Fin w.length} {l : Level s} :
    lookup w i l = .inner j ↔ i.val < j.val ∧ (w.get j) = l ∧
      ∀ m : Fin w.length, i.val < m.val → m.val < j.val → (w.get m) ≠ l := by
  constructor
  · unfold lookup
    split
    · intro h; contradiction
    · rename_i a ha
      intro h
      obtain rfl : liftAfter i a = j := Head.inner.inj h
      obtain ⟨hal, hfirst⟩ := occurrence_some.mp ha
      refine ⟨by change i.val < i.val + 1 + a.val; omega, (liftAfter_get i a).trans hal, ?_⟩
      intro m him hma hm
      have hb : (localIndex him).val < a.val := by
        change m.val < i.val + 1 + a.val at hma
        change m.val - (i.val+1) < a.val
        omega
      apply hfirst (localIndex him) hb
      have he := liftAfter_get i (localIndex him)
      rw [liftAfter_localIndex] at he
      exact he.symm.trans hm
  · rintro ⟨hij, hj, hmin⟩
    have hocc : occurrence (after w i) l = some (localIndex hij) := by
      refine occurrence_some.mpr ⟨?_, ?_⟩
      · rwa [← liftAfter_get, liftAfter_localIndex]
      · intro m hm heq
        apply hmin (liftAfter i m)
        · change i.val < i.val + 1 + m.val
          omega
        · have he : (liftAfter i m).val < (liftAfter i (localIndex hij)).val :=
            Nat.add_lt_add_left hm _
          rwa [liftAfter_localIndex] at he
        · exact (liftAfter_get i m).trans heq
    simp [lookup, hocc, liftAfter_localIndex]

/-- An internal step seeks the first later occurrence; when absent it loses.
An out-of-range step goes to the corresponding boundary. -/
def edge {s : ℕ} (w : List (Level s)) (i : Fin w.length) (b : Bool) : Head w.length :=
  match neighbor (w.get i) b with
  | none => if b then .win else .lose
  | some l => lookup w i l

/-- Internal edges are exactly the first subsequent occurrences of their target levels. -/
theorem edge_inner_iff {s : ℕ} {w : List (Level s)} {i j : Fin w.length} {b : Bool} :
    edge w i b = .inner j ↔
      i.val < j.val ∧ ((w.get j).val : ℤ) = ((w.get i).val : ℤ) + sign b ∧
      ∀ m : Fin w.length, i.val < m.val → m.val < j.val →
        ((w.get m).val : ℤ) ≠ ((w.get i).val : ℤ) + sign b := by
  constructor
  · intro he
    cases h : neighbor (w.get i) b with
    | none =>
      rw [edge, h] at he
      cases b <;> cases he
    | some l =>
      have hn := neighbor_eq_some_iff.mp h
      obtain ⟨hij, hj, hmin⟩ := lookup_inner_iff.mp (by simpa only [edge, h] using he)
      refine ⟨hij, by rwa [hj], ?_⟩
      intro m him hmj hcast
      apply hmin m him hmj
      apply Fin.ext
      exact_mod_cast hcast.trans hn.symm
  · rintro ⟨hij, hj, hmin⟩
    rw [edge, neighbor_eq_some_iff.mpr hj]
    exact lookup_inner_iff.mpr ⟨hij, rfl, fun m him hmj he => hmin m him hmj (by rwa [he])⟩

private lemma lookup_ne_win {s : ℕ} {w : List (Level s)} (i : Fin w.length) (l : Level s) :
    lookup w i l ≠ .win := by
  unfold lookup
  split <;> simp

/-- The upper boundary is the only winning head. -/
theorem edge_win_iff {s : ℕ} {w : List (Level s)} {i : Fin w.length} {b : Bool} :
    edge w i b = .win ↔ b = true ∧ (w.get i).val = 2*s := by
  cases b with
  | false =>
    simp only [edge, Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
    split
    · simp
    · exact lookup_ne_win i _
  | true =>
    by_cases h : (w.get i).val + 1 < 2*s+1
    · have htop : (w.get i).val ≠ 2*s := by omega
      simp only [edge, neighbor, ↓reduceIte, dif_pos h, lookup_ne_win, htop, and_false]
    · have htop : (w.get i).val = 2*s := by have hi := (w.get i).isLt; omega
      simp only [edge, neighbor, ↓reduceIte, dif_neg h]
      exact iff_of_true trivial ⟨trivial, htop⟩

theorem edge_lose_at_bottom {s : ℕ} {w : List (Level s)} {i : Fin w.length}
    (hi : (w.get i).val = 0) : edge w i false = .lose := by
  have h : ¬0 < (w.get i).val := by omega
  simp only [edge, neighbor, Bool.false_eq_true, ↓reduceIte, dif_neg h]

theorem edge_lose_iff_missing {s : ℕ} {w : List (Level s)} {i : Fin w.length}
    {b : Bool} {l : Level s} (h : neighbor (w.get i) b = some l) :
    edge w i b = .lose ↔ l ∉ w.drop (i.val+1) := by
  rw [edge, h, ← occurrence_none]
  change lookup w i l = .lose ↔ occurrence (after w i) l = none
  unfold lookup
  split <;> simp_all

private lemma edge_next {s : ℕ} {w : List (Level s)} (hc : w.IsChain Adjacent)
    (i j : Fin w.length) (hij : j.val = i.val + 1) :
    ∃ b : Bool, edge w i b = .inner j ∧ edge w i (!b) ≠ .inner j := by
  have hi : i.val+1 < w.length := by rw [← hij]; exact j.isLt
  have ha : Adjacent (w.get i) (w.get j) := by
    simpa only [List.get_eq_getElem, hij] using List.isChain_iff_getElem.mp hc i.val hi
  have hd : ∃ b : Bool, ((w.get j).val : ℤ) = ((w.get i).val : ℤ) + sign b := by
    rcases ha with ha | ha
    · exact ⟨true, by simp only [sign, ↓reduceIte]; omega⟩
    · exact ⟨false, by simp only [sign, Bool.false_eq_true, ↓reduceIte]; omega⟩
  obtain ⟨b, hb⟩ := hd
  refine ⟨b, edge_inner_iff.mpr ⟨by omega, hb, ?_⟩, ?_⟩
  · intro m him hmj
    omega
  · intro h
    have h' := (edge_inner_iff.mp h).2.1
    cases b <;> simp [sign] at hb h' <;> omega

/-- The two-choice graph on the positions of `Heights.word`, rooted at position zero. -/
def graph (s t : ℕ) (hs : 0 < s) : Graph (word s t).length where
  root := ⟨0, by rw [length_word]; omega⟩
  root_zero := rfl
  edge := edge (word s t)
  forward i b j h := (edge_inner_iff.mp h).1
  next := edge_next (word_chain s t hs)
  last i hi := by
    have htop := word_last i hi
    have hempty : after (word s t) i = [] := List.drop_of_length_le hi.ge
    refine ⟨edge_win_iff.mpr ⟨rfl, by rw [htop]; rfl⟩, ?_⟩
    cases h : neighbor ((word s t).get i) false with
    | none => rw [edge, h]; rfl
    | some l =>
      apply (edge_lose_iff_missing h).2
      simp [hempty]

/-- Heights are the word levels shifted so that the root has height zero. -/
def height (s t : ℕ) (i : Fin (word s t).length) : ℤ := (((word s t).get i).val : ℤ) - s

theorem graph_graded (s t : ℕ) (hs : 0 < s) : (graph s t hs).graded (s+1) (height s t) := by
  refine ⟨?_, ?_⟩
  · rw [height, word_start hs _ (graph s t hs).root_zero]
    simp [mid]
  · intro i b
    simp only [graph]
    split
    · rename_i j he
      have hj := (edge_inner_iff.mp he).2.1
      dsimp only [height]
      omega
    · rename_i he
      obtain ⟨rfl, hh⟩ := edge_win_iff.mp he
      simp only [height, sign, ↓reduceIte, hh, Nat.cast_add, Nat.cast_one]
      omega
    · trivial

/-! ## Integer scan and harmonic labels -/

private def neighborValue {s : ℕ} {R : Type*} [Zero R] (cap : R) (u : State s R)
    (a : Level s) (b : Bool) : R :=
  match neighbor a b with
  | some l => u l
  | none => if b then cap else 0

/-- Scan a suffix from right to left. After a suffix of length `n` the
registers and both boundary values are measured in units of `1 / 2^n`. -/
private def intScan {s : ℕ} : List (Level s) → State s ℤ
  | [] => fun _ => 0
  | a :: v => fun l =>
      if l = a then
        neighborValue (2^v.length) (intScan v) a true +
          neighborValue (2^v.length) (intScan v) a false
      else 2 * intScan v l

/-- Up to the first occurrence of a level, its register only doubles. -/
private lemma intScan_occurrence {s : ℕ} (v : List (Level s)) (l : Level s) :
    intScan v l = match occurrence v l with
    | none => 0
    | some j => (2:ℤ)^j.val * intScan (v.drop j.val) l := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    by_cases ha : a = l
    · simp only [occurrence, List.findFinIdx?_cons, beq_iff_eq, if_pos ha,
        List.length_cons, Fin.val_zero, List.drop_zero, pow_zero, one_mul]
    · have hla := Ne.symm ha
      have hfind : occurrence (a :: v) l = (occurrence v l).map Fin.succ := by
        simp only [occurrence, List.findFinIdx?_cons, beq_iff_eq, if_neg ha]
      rw [hfind]
      simp only [intScan, if_neg hla]
      rw [ih]
      split <;> rename_i h
      · simp only [h, Option.map_none, mul_zero]
      · simp only [h, Option.map_some, Fin.val_succ, List.drop_succ_cons, pow_succ]
        ring

private lemma neighborValue_bounds {s : ℕ} {cap : ℤ} {u : State s ℤ}
    (hcap : 0 ≤ cap) (hu : ∀ l, 0 ≤ u l ∧ u l ≤ cap) (a : Level s) (b : Bool) :
    0 ≤ neighborValue cap u a b ∧ neighborValue cap u a b ≤ cap := by
  cases h : neighbor a b with
  | none => cases b <;> simp [neighborValue, h, hcap]
  | some l => simpa only [neighborValue, h] using hu l

private lemma intScan_bounds {s : ℕ} (w : List (Level s)) (l : Level s) :
    0 ≤ intScan w l ∧ intScan w l ≤ (2:ℤ)^w.length := by
  induction w generalizing l with
  | nil => simp [intScan]
  | cons a v ih =>
    simp only [intScan, List.length_cons, pow_succ]
    have hc : (0 : ℤ) ≤ 2^v.length := by positivity
    split
    · have h₁ := neighborValue_bounds hc ih a true
      have h₂ := neighborValue_bounds hc ih a false
      omega
    · have h := ih l
      omega

/-- The value at the step that visits `i`, before applying the common scaling. -/
private def localLabel {s : ℕ} (w : List (Level s)) (i : Fin w.length) : ℤ :=
  intScan (w.drop i.val) (w.get i)

/-- The integer label at position `i`, with common denominator `2^w.length`. -/
def label {s : ℕ} (w : List (Level s)) (i : Fin w.length) : ℤ :=
  (2:ℤ)^i.val * localLabel w i

theorem label_bounds {s : ℕ} (w : List (Level s)) (i : Fin w.length) :
    0 ≤ label w i ∧ label w i ≤ (2:ℤ)^w.length := by
  have h := intScan_bounds (w.drop i.val) (w.get i)
  have hp : (0 : ℤ) ≤ 2^i.val := by positivity
  simp only [List.length_drop] at h
  refine ⟨mul_nonneg hp h.1, ?_⟩
  calc
    label w i ≤ (2:ℤ)^i.val * 2^(w.length-i.val) := mul_le_mul_of_nonneg_left h.2 hp
    _ = (2:ℤ)^w.length := by rw [← pow_add, Nat.add_sub_of_le i.isLt.le]

/-- Head values on the scale of the strict suffix after position `i`. -/
private def suffixHeadValue {k : ℕ} (d : Fin k → ℤ) (i : Fin k) : Head k → ℤ
  | .inner j => (2:ℤ)^(j.val - (i.val+1)) * d j
  | .win => (2:ℤ)^(k - (i.val+1))
  | .lose => 0

private lemma lookup_value {s : ℕ} (w : List (Level s)) (i : Fin w.length) (l : Level s) :
    intScan (after w i) l = suffixHeadValue (localLabel w) i (lookup w i l) := by
  rw [intScan_occurrence]
  unfold lookup
  split
  · rename_i hn
    simp only [hn, suffixHeadValue]
  · rename_i j hj
    simp only [hj, suffixHeadValue]
    have hl : w.get (liftAfter i j) = l := (liftAfter_get i j).trans (occurrence_some.mp hj).1
    change (2:ℤ)^j.val * intScan ((after w i).drop j.val) l =
      (2:ℤ)^((i.val+1+j.val) - (i.val+1)) * localLabel w (liftAfter i j)
    simp only [List.drop_drop, Nat.add_sub_cancel_left, localLabel, hl]
    rfl

private lemma neighborValue_eq_suffixHeadValue {s : ℕ} (w : List (Level s))
    (i : Fin w.length) (b : Bool) :
    neighborValue (2^(after w i).length) (intScan (after w i)) (w.get i) b =
      suffixHeadValue (localLabel w) i (edge w i b) := by
  cases h : neighbor (w.get i) b with
  | none => cases b <;> simp only [neighborValue, edge, h, Bool.false_eq_true, ↓reduceIte,
      suffixHeadValue, List.length_drop]
  | some l => simpa only [neighborValue, edge, h] using lookup_value w i l

private lemma localLabel_recurrence {s : ℕ} (w : List (Level s)) (i : Fin w.length) :
    localLabel w i = suffixHeadValue (localLabel w) i (edge w i true) +
      suffixHeadValue (localLabel w) i (edge w i false) := by
  have hdrop := List.cons_get_drop_succ (l := w) (n := i)
  conv_lhs =>
    rw [localLabel, ← hdrop]
    simp only [intScan, if_pos rfl, if_true]
  rw [neighborValue_eq_suffixHeadValue, neighborValue_eq_suffixHeadValue]

private lemma headValue_scaled {k : ℕ} (d : Fin k → ℤ) (i : Fin k) (p : Head k)
    (h : ∀ j, p = .inner j → i.val < j.val) :
    headValue ((2:ℤ)^k) (fun j => (2:ℤ)^j.val * d j) p =
      (2:ℤ)^(i.val+1) * suffixHeadValue d i p := by
  cases p with
  | inner j =>
    have hj : i.val + 1 ≤ j.val := h j rfl
    simp only [headValue, suffixHeadValue, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
  | win =>
    have hi : i.val + 1 ≤ k := i.isLt
    simp only [headValue, suffixHeadValue, ← pow_add, Nat.add_sub_of_le hi]
  | lose => simp only [headValue, suffixHeadValue, mul_zero]

theorem graph_harmonic (s t : ℕ) (hs : 0 < s) :
    (graph s t hs).harmonic (label (word s t)) := by
  intro i
  have he (b : Bool) :
      headValue ((2:ℤ)^(word s t).length) (label (word s t)) ((graph s t hs).edge i b) =
        (2:ℤ)^(i.val+1) * suffixHeadValue (localLabel (word s t)) i (edge (word s t) i b) :=
    headValue_scaled (localLabel (word s t)) i _ ((graph s t hs).forward i b)
  rw [he true, he false, ← mul_add, ← localLabel_recurrence, label, pow_succ]
  ring

/-! ## Parity from the unique immediate successor -/

private lemma suffixHeadValue_even {k : ℕ} (G : Graph k) (d : Fin k → ℤ)
    {i j : Fin k} {b : Bool} (hnext : j.val = i.val+1) (hnot : G.edge i b ≠ .inner j) :
    Even (suffixHeadValue d i (G.edge i b)) := by
  cases he : G.edge i b with
  | inner m =>
    have hforward := G.forward i b m he
    have hne : m.val ≠ j.val := fun h => hnot (he.trans (congrArg Head.inner (Fin.ext h)))
    have hp : Even ((2:ℤ)^(m.val - (i.val+1))) := even_two.pow_of_ne_zero (by omega)
    exact hp.mul_right _
  | win =>
    have hj := j.isLt
    exact even_two.pow_of_ne_zero (by omega : k - (i.val+1) ≠ 0)
  | lose => exact ⟨0, by simp [suffixHeadValue]⟩

private lemma odd_of_local_recurrence {k : ℕ} (G : Graph k) (d : Fin k → ℤ)
    (hrec : ∀ i, d i = suffixHeadValue d i (G.edge i true) +
      suffixHeadValue d i (G.edge i false)) (i : Fin k) : Odd (d i) := by
  suffices h : ∀ n (j : Fin k), k - j.val = n → Odd (d j) from h _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi
    have hi' := i.isLt
    by_cases hlast : i.val+1 = k
    · obtain ⟨hw, hl⟩ := G.last i hlast
      rw [hrec i, hw, hl]
      simp [suffixHeadValue, hlast]
    · let j : Fin k := ⟨i.val+1, by omega⟩
      have hj : j.val = i.val+1 := rfl
      have hodd := ih (k - j.val) (by omega) j rfl
      obtain ⟨b, hb, hnb⟩ := G.next i j hj
      have ho : Odd (suffixHeadValue d i (G.edge i b)) := by
        simpa only [hb, suffixHeadValue, hj, Nat.sub_self, pow_zero, one_mul] using hodd
      have he := suffixHeadValue_even G d hj hnb
      rw [hrec i]
      cases b
      · exact he.add_odd ho
      · exact ho.add_even he

theorem root_odd (s t : ℕ) (hs : 0 < s) : Odd (label (word s t) (graph s t hs).root) := by
  have h := odd_of_local_recurrence (graph s t hs) (localLabel (word s t))
    (localLabel_recurrence (word s t)) (graph s t hs).root
  simpa only [label, (graph s t hs).root_zero, pow_zero, one_mul] using h

/-! ## Comparison with the ring-valued scan -/

private lemma neighborValue_above {s : ℕ} {R : Type*} [Zero R] [One R]
    (u : State s R) (a : Level s) : neighborValue 1 u a true = above u a := by
  by_cases h : a.val + 1 < 2*s+1
  · simp only [neighborValue, neighbor, ↓reduceIte, above, dif_pos h]
  · simp only [neighborValue, neighbor, ↓reduceIte, above, dif_neg h]

private lemma neighborValue_below {s : ℕ} {R : Type*} [Zero R] [One R]
    (u : State s R) (a : Level s) : neighborValue 1 u a false = below u a := by
  by_cases h : 0 < a.val
  · simp only [neighborValue, neighbor, Bool.false_eq_true, ↓reduceIte, below, dif_pos h]
  · simp only [neighborValue, neighbor, Bool.false_eq_true, ↓reduceIte, below, dif_neg h]

private lemma neighborValue_cast {s : ℕ} {R : Type*} [CommRing R] {z : ℤ} {c : R}
    {u : State s ℤ} {v : State s R} (hz : (z : R) = c)
    (hu : ∀ j, (u j : R) = c * v j) (a : Level s) (b : Bool) :
    ((neighborValue z u a b : ℤ) : R) = c * neighborValue 1 v a b := by
  cases hn : neighbor a b with
  | none => cases b <;> simp [neighborValue, hn, hz]
  | some l => simpa only [neighborValue, hn] using hu l

private lemma intScan_cast {s : ℕ} {R : Type*} [CommRing R] (half : R)
    (hh : (2 : R) * half = 1) (w : List (Level s)) (l : Level s) :
    (intScan w l : R) = (2:R)^w.length * scan half w.reverse (fun _ => 0) l := by
  induction w generalizing l with
  | nil => simp [intScan, scan]
  | cons a v ih =>
    rw [List.reverse_cons, scan_append]
    let u : State s R := scan half v.reverse (fun _ => 0)
    change (intScan (a :: v) l : R) = (2:R)^(v.length+1) * update half a u l
    have hn (b : Bool) :
        ((neighborValue ((2:ℤ)^v.length) (intScan v) a b : ℤ) : R) =
          (2:R)^v.length * neighborValue 1 u a b :=
      neighborValue_cast (by norm_cast) ih a b
    by_cases hl : l = a
    · simp only [intScan, update, if_pos hl, Int.cast_add, hn,
        neighborValue_above, neighborValue_below, pow_succ]
      symm
      calc
        _ = (2:R)^v.length * ((2:R) * half) * (below u a + above u a) := by ring
        _ = _ := by rw [hh, mul_one]; ring
    · simp only [intScan, update, if_neg hl, Int.cast_mul, Int.cast_ofNat, ih, pow_succ]
      change (2:R) * ((2:R)^v.length * u l) = _
      ring

/-- The root label agrees with the scaled register scan in every ring with a half. -/
theorem root_cast (s t : ℕ) (hs : 0 < s) {R : Type*} [CommRing R] (half : R)
    (hh : (2 : R) * half = 1) :
    (label (word s t) (graph s t hs).root : R) = (2:R)^(word s t).length * rootValue half s t := by
  have hr := (graph s t hs).root_zero
  have hm := word_start hs (graph s t hs).root hr
  rw [label, hr, pow_zero, one_mul, localLabel, hr, List.drop_zero, hm, intScan_cast half hh]
  simp only [rootValue, word, List.reverse_reverse]

theorem root_rat (s t : ℕ) (hs : 0 < s) :
    (label (word s t) (graph s t hs).root : ℚ) =
      (2:ℚ)^(word s t).length * rootValue (1/2:ℚ) s t :=
  root_cast s t hs (1/2:ℚ) (by norm_num)

end WordGraph

/-- The height word gives a graded graph with integral harmonic labels and an odd root label.
Its scaled root value is preserved by casting to any commutative ring with a half. -/
theorem word_graph (s t : ℕ) (hs : 0 < s) :
    ∃ (G : Graph (Heights.word s t).length) (D h : Fin (Heights.word s t).length → ℤ),
      G.harmonic D ∧ G.graded (s+1) h ∧
      (∀ i, 0 ≤ D i ∧ D i ≤ (2:ℤ)^(Heights.word s t).length) ∧
      Odd (D G.root) ∧
      (∀ (R : Type) [CommRing R] (half : R), (2 : R) * half = 1 →
        (D G.root : R) = (2:R)^(Heights.word s t).length * Heights.rootValue half s t) := by
  refine ⟨WordGraph.graph s t hs, WordGraph.label (Heights.word s t), WordGraph.height s t,
    WordGraph.graph_harmonic s t hs, WordGraph.graph_graded s t hs,
    WordGraph.label_bounds (Heights.word s t), WordGraph.root_odd s t hs, ?_⟩
  intro R _ half hh
  exact WordGraph.root_cast s t hs half hh

end ErdosRotor
