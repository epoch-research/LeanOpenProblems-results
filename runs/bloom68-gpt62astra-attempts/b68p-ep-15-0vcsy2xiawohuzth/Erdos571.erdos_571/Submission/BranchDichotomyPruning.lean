import Submission.BranchInterfaces

/-! Hereditary path families for the branch dichotomy. At stage `j` the family
contains the paths not spoiled by any of the earlier stages. Its `j`-words
are the admissible `j`-paths. We remove every occurrence of an admissible
`j`-path whose ordered ends have too many admissible realizations. -/

noncomputable section
namespace Erdos571.Branch.DichotomyAux

open Finset

variable {V : Type} {G : SimpleGraph V}

open scoped Classical in
/-- The fiber of a family of words over an ordered pair of ends. -/
def ends {j : ℕ} (A : Finset (Word V j)) (x y : V) :=
  A.filter fun w => w 0 = x ∧ w (Fin.last j) = y

theorem mem_ends {j : ℕ} {A : Finset (Word V j)} {x y : V} {w : Word V j} :
    w ∈ ends A x y ↔ w ∈ A ∧ w 0 = x ∧ w (Fin.last j) = y := by
  classical exact mem_filter

private theorem ends_mono {j : ℕ} {A B : Finset (Word V j)} (h : A ⊆ B) (x y : V) :
    ends A x y ⊆ ends B x y := by
  classical exact filter_subset_filter _ h

/-- A hereditary family of ordered simple paths, at all lengths. -/
structure Family (G : SimpleGraph V) where
  words : (j : ℕ) → Finset (Word V j)
  path : ∀ {j} {w : Word V j}, w ∈ words j → IsPath G w
  piece : ∀ {t} {w : Word V t}, w ∈ words t → ∀ s j (hs : s+j ≤ t), subWord w s j hs ∈ words j

private theorem path_piece {t : ℕ} {w : Word V t} (hw : IsPath G w) (s j : ℕ) (hs : s+j ≤ t) :
    IsPath G (subWord w s j hs) := by
  constructor
  · intro a b he
    have hi := congrArg Fin.val (hw.1 he)
    apply Fin.ext
    change s+a.val = s+b.val at hi
    omega
  · intro i
    exact hw.2 ⟨s+i.val, by have := i.isLt; omega⟩

private def full [Fintype V] (G : SimpleGraph V) : Family G where
  words := paths G
  path hw := by simpa [paths] using hw
  piece hw s j hs := by
    simp only [paths, mem_filter, mem_univ, true_and] at hw ⊢
    exact path_piece hw s j hs

/-- At lengths zero and one, prescribing the ends already prescribes the word. -/
private theorem short_load {j : ℕ} (hj : j ≤ 1) (A : Finset (Word V j)) (x y : V) :
    (ends A x y).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨_, hu0, hul⟩ := mem_ends.mp hu
  obtain ⟨_, hv0, hvl⟩ := mem_ends.mp hv
  funext i
  by_cases hi : i.val = 0
  · rw [show i = 0 from Fin.ext hi, hu0, hv0]
  · rw [show i = Fin.last j from Fin.ext (by have := i.isLt; change i.val = j; omega), hul, hvl]

private theorem eq_of_pieces {a b : ℕ} {u v : Word V (a+b)}
    (hp : subWord u 0 a (by omega) = subWord v 0 a (by omega))
    (hs : subWord u a b (le_refl _) = subWord v a b (le_refl _)) : u = v := by
  funext i
  by_cases hi : i.val ≤ a
  · simpa [subWord] using congrFun hp (⟨i.val, by omega⟩ : Fin (a+1))
  · simpa [subWord, Nat.add_sub_of_le (by omega : a ≤ i.val)] using
      congrFun hs (⟨i.val-a, by have := i.isLt; omega⟩ : Fin (b+1))

/-- On pinning a midpoint in an end fiber, the two pieces identify the word. -/
theorem split_load (F : Family G) {a b t : ℕ} (hlen : a+b = t)
    (A : Finset (Word V t)) (x z y : V)
    (hA : ∀ w ∈ A, w ∈ F.words t ∧ w 0 = x ∧ w ⟨a, by omega⟩ = z ∧ w (Fin.last t) = y) :
    A.card ≤ (ends (F.words a) x z).card * (ends (F.words b) z y).card := by
  subst t
  rw [← card_product]
  apply card_le_card_of_injOn
    (fun w => (subWord w 0 a (by omega), subWord w a b (le_refl _)))
  · intro w hw
    obtain ⟨hw, hx, hz, hy⟩ := hA w hw
    exact mem_product.mpr ⟨mem_ends.mpr ⟨F.piece hw 0 a (by omega), hx, by simpa [subWord] using hz⟩,
      mem_ends.mpr ⟨F.piece hw a b (le_refl _), hz, hy⟩⟩
  · intro u _ v _ he
    exact eq_of_pieces (congrArg Prod.fst he) (congrArg Prod.snd he)

/-- Exclude every occurrence of a word in `A`. -/
private def Clear {t j : ℕ} (A : Finset (Word V j)) (w : Word V t) : Prop :=
  ∀ s (hs : s+j ≤ t), subWord w s j hs ∉ A

private theorem sub_sub {t : ℕ} (w : Word V t) {s k : ℕ} (hs : s+k ≤ t)
    {u j : ℕ} (hu : u+j ≤ k) :
    subWord (subWord w s k hs) u j hu = subWord w (s+u) j (by omega) := by
  funext i
  exact congrArg w (Fin.ext (Nat.add_assoc ..).symm)

open scoped Classical in
private def prune (F : Family G) {j : ℕ} (A : Finset (Word V j)) : Family G where
  words t := (F.words t).filter (Clear A)
  path hw := F.path (mem_filter.mp hw).1
  piece hw s k hs := by
    obtain ⟨hw, hc⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨F.piece hw s k hs, ?_⟩
    intro u hu
    rw [sub_sub]
    apply hc

private def bad (F : Family G) (j L : ℕ) : Finset (Word V j) :=
  (F.words j).filter fun w => L < (ends (F.words j) (w 0) (w (Fin.last j))).card

/-- At the new length, each end fiber either vanished or already had size at most `L`. -/
private theorem new_load (F : Family G) (j L : ℕ) (x y : V) :
    (ends ((prune F (bad F j L)).words j) x y).card ≤ L := by
  classical
  let A := bad F j L
  let W := ends ((prune F A).words j) x y
  change W.card ≤ L
  by_cases hW : W.Nonempty
  · obtain ⟨w, hw⟩ := hW
    obtain ⟨hw, hx, hy⟩ := mem_ends.mp (show w ∈ ends ((prune F A).words j) x y from hw)
    obtain ⟨hw, hc⟩ := mem_filter.mp hw
    have hnot : w ∉ A := by
      have he : subWord w 0 j (by omega) = w := by funext i; simp [subWord]
      simpa only [he] using hc 0 (by omega)
    have hsmall : (ends (F.words j) x y).card ≤ L := by
      by_contra! hbig
      exact hnot (mem_filter.mpr ⟨hw, by simpa only [hx, hy] using hbig⟩)
    exact (card_le_card (ends_mono (filter_subset ..) x y)).trans hsmall
  · simp [not_nonempty_iff_eq_empty.mp hW]

/-- All words with one of these bad end pairs give the mass and the avoidance
in `Rich`: a bounded blocker set cannot cover the whole admissible fiber. -/
private theorem rich_of_many [Fintype V] (F : Family G) {j M L : ℕ} (x y : V)
    (hold : ∀ k < j, ∀ a b, (ends (F.words k) a b).card ≤ L)
    (hm : M ≤ (ends (F.words j) x y).card)
    (hmany : (j+1)*M*(L*L) < (ends (F.words j) x y).card) : Rich G j M x y := by
  classical
  let A := ends (F.words j) x y
  constructor
  · apply hm.trans (card_le_card (ends_mono (B := paths G j) ?_ x y))
    intro w hw
    simpa [paths] using F.path hw
  · intro Z hZ
    suffices hex : ∃ w ∈ A, ∀ i : Fin (j+1), i.val ≠ 0 → i.val ≠ j → w i ∉ Z by
      obtain ⟨w, hw, hoff⟩ := hex
      obtain ⟨hw, hx, hy⟩ := mem_ends.mp hw
      exact ⟨w, F.path hw, hx, hy, hoff⟩
    by_contra! hn
    let pos := (univ : Finset (Fin (j+1))).filter fun i => i.val ≠ 0 ∧ i.val ≠ j
    let slots := pos ×ˢ Z
    let hit (p : Fin (j+1) × V) := A.filter fun w => w p.1 = p.2
    have cover : A ⊆ slots.biUnion hit := by
      intro w hw
      obtain ⟨i, hi0, hij, hiZ⟩ := hn w hw
      exact mem_biUnion.mpr ⟨(i, w i), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi0, hij⟩, hiZ⟩,
        mem_filter.mpr ⟨hw, rfl⟩⟩
    have bound : ∀ p ∈ slots, (hit p).card ≤ L*L := by
      rintro ⟨i, z⟩ hp
      obtain ⟨hi0, hij⟩ := (mem_filter.mp (mem_product.mp hp).1).2
      change i.val ≠ 0 at hi0
      change i.val ≠ j at hij
      have hi := i.isLt
      apply (split_load F (a := i.val) (b := j-i.val) (by omega : i.val + (j-i.val) = j)
        (hit (i,z)) x z y ?_).trans (Nat.mul_le_mul (hold _ (by omega) _ _) (hold _ (by omega) _ _))
      intro w hw
      obtain ⟨hw, hz⟩ := mem_filter.mp hw
      obtain ⟨hw, hx, hy⟩ := mem_ends.mp hw
      exact ⟨hw, hx, hz, hy⟩
    have hp : pos.card ≤ j+1 := by simpa [pos] using (card_filter_le (s := (univ : Finset (Fin (j+1)))) _)
    have hs : slots.card ≤ (j+1)*M := by
      rw [show slots.card = pos.card * Z.card from card_product ..]
      exact Nat.mul_le_mul hp hZ
    exact hmany.not_ge (((card_le_card cover).trans (card_biUnion_le_card_mul slots hit _ bound)).trans
      (Nat.mul_le_mul_right _ hs))

open scoped Classical in
/-- Pinning the second vertex of admissible paths: the first edge has load one
and the remaining suffix is already subject to the previous threshold. -/
private theorem second_load (F : Family G) {j L U : ℕ} (hj : 2 ≤ j)
    (hold : ∀ k < j, ∀ a b, (ends (F.words k) a b).card ≤ L) (v x y : V) :
    ((bad F j U).filter (fun w => w ⟨1, by omega⟩ = v ∧ w 0 = x ∧ w (Fin.last j) = y)).card ≤ L := by
  calc
    _ ≤ (ends (F.words 1) x v).card * (ends (F.words (j-1)) v y).card := by
      apply split_load F (by omega)
      intro w hw
      obtain ⟨hw, hv, hx, hy⟩ := mem_filter.mp hw
      exact ⟨(mem_filter.mp hw).1, hx, hv, hy⟩
    _ ≤ 1 * L := Nat.mul_le_mul (short_load (le_refl _) ..) (hold _ (by omega) ..)
    _ = L := Nat.one_mul _

/-- Union bound for one pruning stage. Each position and each forbidden word
at that position cost at most one extension bound. -/
private theorem prune_loss [Fintype V] (ct : Counts) (F : Family G) {D j : ℕ} (hD : Bounded G D)
    (A : Finset (Word V j)) (t : ℕ) :
    (F.words t).card ≤ ((prune F A).words t).card + (t+1)*A.card*D^(t-j) := by
  classical
  let slots := range (t+1) ×ˢ A
  let hit (p : ℕ × Word V j) := if hs : p.1+j ≤ t then
    (paths G t).filter (fun w => subWord w p.1 j hs = p.2) else ∅
  have cover : ((F.words t).filter (fun w => ¬Clear A w)) ⊆ slots.biUnion hit := by
    intro w hw
    obtain ⟨hw, hc⟩ := mem_filter.mp hw
    obtain ⟨s, hs, hmem⟩ : ∃ (s : ℕ) (hs : s+j ≤ t), subWord w s j hs ∈ A := by
      simpa [Clear] using hc
    apply mem_biUnion.mpr
    refine ⟨(s, subWord w s j hs), mem_product.mpr ⟨mem_range.mpr (by omega), hmem⟩, ?_⟩
    simpa [hit, hs, paths] using F.path hw
  have bound : ∀ p ∈ slots, (hit p).card ≤ D^(t-j) := by
    intro p _
    by_cases hs : p.1+j ≤ t
    · simpa only [hit, dif_pos hs] using ct.extend G hD t p.1 j hs p.2
    · simp [hit, hs]
  have h := (card_le_card cover).trans (card_biUnion_le_card_mul slots hit _ bound)
  have eq := card_filter_add_card_filter_not (s := F.words t) (Clear A)
  change (F.words t).card ≤ ((F.words t).filter (Clear A)).card + _
  rw [← eq]
  exact Nat.add_le_add_left (by simpa [slots] using h) _

/-- Multiply through by `T` so that a small family of bad words costs at
most `(t+1)` times the common scale `n * D^t`, with no rounding. -/
private theorem charge [Fintype V] (ct : Counts) (F : Family G) {D j t T : ℕ} (hD : Bounded G D)
    (hj : j ≤ t) (A : Finset (Word V j)) (hsmall : T*A.card ≤ Fintype.card V * D^j) :
    T*(F.words t).card ≤ T*((prune F A).words t).card + (t+1)*(Fintype.card V * D^t) := by
  have h := Nat.mul_le_mul_left T (prune_loss ct F hD A t)
  rw [Nat.mul_add] at h
  apply h.trans (Nat.add_le_add_left ?_ _)
  calc
    T*((t+1)*A.card*D^(t-j)) = (t+1)*((T*A.card)*D^(t-j)) := by ac_rfl
    _ ≤ (t+1)*((Fintype.card V * D^j)*D^(t-j)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsmall)
    _ = _ := by rw [Nat.mul_assoc (Fintype.card V), ← pow_add, Nat.add_sub_of_le hj]

/-- Construct thresholds through length `m+1`. `L` bounds all endpoint loads
up to this length. For a host with no anchored embedding, the total loss at
length `t` is charged once for each processed length and position. -/
theorem hierarchy (ct : Counts) (reserv : ReservoirLaw) {P Q E : Type} (l : E → P) (r : E → Q)
    {h : ℕ} (heavy : HeavyFor l r h) (t T m : ℕ) (ht : h+1 ≤ t) (hT : 0 < T) (hm : m ≤ h) :
    ∃ L N : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (D : ℕ), N < D → Bounded G D →
      0 < Fintype.card V → ¬Anchored G l r h → ∃ F : Family G,
      (∀ k ≤ m+1, ∀ x y, (ends (F.words k) x y).card ≤ L) ∧
      T*(paths G t).card ≤ T*(F.words t).card + m*((t+1)*(Fintype.card V * D^t)) := by
  classical
  obtain ⟨s, useHeavy⟩ := heavy
  induction m with
  | zero =>
    refine ⟨1, 0, ?_⟩
    intro V _ G D _ _ _ _
    exact ⟨full G, fun k hk x y => short_load hk _ x y, by simp [full]⟩
  | succ m ih =>
    obtain ⟨L, N, prev⟩ := ih (by omega)
    let j := m+2
    have hj : 2 ≤ j := by dsimp [j]; omega
    have hjh : j ≤ h+1 := by dsimp [j]; omega
    obtain ⟨c, Nr, hc, useReserv⟩ := reserv j s L T hj hT
    obtain ⟨M, Nh, embed⟩ := useHeavy j c hj hjh hc
    let U := max L (M + (j+1)*M*(L*L))
    refine ⟨U, max N (max Nr Nh), ?_⟩
    intro V _ G D hN hD hn hno
    obtain ⟨F, load, mass⟩ := prev G D (by omega) hD hn hno
    have hold : ∀ k < j, ∀ x y, (ends (F.words k) x y).card ≤ L :=
      fun k hk => load k (by dsimp [j] at hk; omega)
    let A := bad F j U
    have hsmall : T*A.card < Fintype.card V * D^j := by
      by_contra! hbig
      apply hno (embed G D (by omega) hD (useReserv G D M (by omega) hD A hn hbig ?_ ?_))
      · intro w hw
        obtain ⟨hw, hmuch⟩ := mem_filter.mp hw
        have hbudget : M + (j+1)*M*(L*L) ≤ U := le_max_right ..
        refine ⟨F.path hw, rich_of_many F _ _ hold ?_ ?_⟩ <;> omega
      · exact second_load F hj hold
    refine ⟨prune F A, ?_, ?_⟩
    · intro k hk x y
      by_cases he : k = j
      · subst k; exact new_load F j U x y
      · have hk' : k < j := by dsimp [j] at he ⊢; omega
        exact ((card_le_card (ends_mono (filter_subset ..) x y)).trans (hold k hk' x y)).trans
          (le_max_left ..)
    · have h := charge ct F hD (hjh.trans ht) A hsmall.le
      calc
        T*(paths G t).card ≤ _ := mass
        _ ≤ (T*((prune F A).words t).card + (t+1)*(Fintype.card V * D^t)) +
            m*((t+1)*(Fintype.card V * D^t)) := Nat.add_le_add_right h _
        _ = _ := by rw [Nat.succ_mul m]; ac_rfl

end Erdos571.Branch.DichotomyAux
