import Submission.BranchInterfaces

/-! Filtering and pinning lemmas for the terminal fan. All path counts are
supplied by the abstract `Counts` argument. -/

noncomputable section
namespace Erdos571.Branch.FanAux

open Finset

variable {V : Type} {G : SimpleGraph V} {D : ℕ}

/-- Avoid a set at all positions after the start (including the terminal). -/
def Off {k : ℕ} (w : Word V k) (Z : Finset V) : Prop := ∀ i : Fin k, w i.succ ∉ Z

private lemma off_at {k : ℕ} {w : Word V k} {Z : Finset V} (h : Off w Z)
    (i : Fin (k+1)) (hi : i.val ≠ 0) : w i ∉ Z := by
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ i => exact h i

section Families
variable [Fintype V]

open scoped Classical in
/-- A family with specified start and terminal set, avoiding `Z` throughout. -/
def pool (G : SimpleGraph V) (k : ℕ) (x : V) (U Z : Finset V) : Finset (Word V k) :=
  (paths G k).filter fun w => w 0 = x ∧ w (Fin.last k) ∈ U ∧ ∀ i, w i ∉ Z

theorem mem_pool {k : ℕ} {x : V} {U Z : Finset V} {w : Word V k} :
    w ∈ pool G k x U Z ↔ IsPath G w ∧ w 0 = x ∧ w (Fin.last k) ∈ U ∧ ∀ i, w i ∉ Z := by
  simp [pool, paths]

open scoped Classical in
/-- The loss on requiring off-start avoidance is at most one `hit` bound
for each forbidden vertex and each nonzero position. -/
theorem discard (ct : Counts) (hD : Bounded G D) {k : ℕ} {x : V}
    (A : Finset (Word V k)) (hA : ∀ w ∈ A, IsPath G w ∧ w 0 = x) (Z : Finset V) :
    A.card ≤ (A.filter (fun w => Off w Z)).card + Z.card * k * D^(k-1) := by
  let slots := Z ×ˢ (univ : Finset (Fin k))
  let hit (t : V × Fin k) := (paths G k).filter (fun w => w 0 = x ∧ w t.2.succ = t.1)
  have cover : (A.filter (fun w => ¬Off w Z)) ⊆ slots.biUnion hit := by
    intro w hw
    obtain ⟨hw, hbad⟩ := mem_filter.mp hw
    obtain ⟨i, hi⟩ : ∃ i : Fin k, w i.succ ∈ Z := by simpa [Off] using hbad
    exact mem_biUnion.mpr ⟨(w i.succ, i), mem_product.mpr ⟨hi, mem_univ _⟩,
      mem_filter.mpr ⟨by simpa [paths] using (hA w hw).1, (hA w hw).2, rfl⟩⟩
  have bound := card_biUnion_le_card_mul slots hit (D^(k-1))
    (fun t _ => ct.hit G hD k x t.1 t.2.succ (Nat.succ_ne_zero _))
  have loss : (A.filter (fun w => ¬Off w Z)).card ≤ Z.card * k * D^(k-1) := by
    simpa [slots] using (card_le_card cover).trans bound
  rw [← card_filter_add_card_filter_not (s := A) (fun w => Off w Z)]
  exact Nat.add_le_add_left loss _

open scoped Classical in
/-- Budgeted form of `discard`, leaving more than `K` units of supply. -/
theorem retain (ct : Counts) (hD : Bounded G D) {k K B : ℕ} {x : V}
    (A : Finset (Word V k)) (hA : ∀ w ∈ A, IsPath G w ∧ w 0 = x)
    (Z : Finset V) (hZ : Z.card ≤ B) (hbig : (K+B*k)*D^(k-1) < A.card) :
    K*D^(k-1) < (A.filter (fun w => Off w Z)).card := by
  have := discard ct hD A hA Z
  have := Nat.mul_le_mul_right (D^(k-1)) (Nat.mul_le_mul_right k hZ)
  rw [Nat.add_mul] at hbig
  omega

theorem start_clear {k : ℕ} {x : V} {U Z : Finset V} (hn : (pool G k x U Z).Nonempty) : x ∉ Z := by
  obtain ⟨w, hw⟩ := hn
  obtain ⟨_, hx, _, ha⟩ := mem_pool.mp hw
  exact hx ▸ ha 0

end Families

private lemma path_piece {j s l : ℕ} {w : Word V j} (hw : IsPath G w) (hs : s+l ≤ j) :
    IsPath G (subWord w s l hs) := by
  constructor
  · intro a b he
    have hi := congrArg Fin.val (hw.1 he)
    exact Fin.ext (show a.val = b.val by change s+a.val = s+b.val at hi; omega)
  · intro i
    let t : Fin j := ⟨s+i.val, by have := i.isLt; omega⟩
    exact hw.2 t

private lemma eq_of_pieces {s l : ℕ} {w v : Word V (s+l)}
    (hp : subWord w 0 s (by omega) = subWord v 0 s (by omega))
    (ht : subWord w s l (le_refl _) = subWord v s l (le_refl _)) : w = v := by
  funext i
  by_cases hi : i.val ≤ s
  · simpa [subWord] using congrFun hp (⟨i.val, by omega⟩ : Fin (s+1))
  · simpa [subWord, Nat.add_sub_of_le (by omega : s ≤ i.val)] using
      congrFun ht (⟨i.val-s, by have := i.isLt; omega⟩ : Fin (l+1))

open scoped Classical in
/-- A positive offset removes the seed from the *whole* suffix by path simplicity.
At offset zero only the original forbidden set has to be avoided. -/
private lemma suffix_avoids {j s l : ℕ} (hs : s+l ≤ j) {w : Word V j} {x : V} {Z : Finset V}
    (hw : IsPath G w) (hx : w 0 = x) (hoff : Off w Z) (hzero : s = 0 → x ∉ Z)
    (i : Fin (l+1)) : subWord w s l hs i ∉ (if 0 < s then insert x Z else Z) := by
  let t : Fin (j+1) := ⟨s+i.val, by have := i.isLt; omega⟩
  change w t ∉ _
  by_cases hp : 0 < s
  · rw [if_pos hp, mem_insert]
    have ht : t.val ≠ 0 := by dsimp [t]; omega
    rintro (he | hz)
    · exact ht (congrArg Fin.val (hw.1 (he.trans hx.symm)))
    · exact off_at hoff t ht hz
  · rw [if_neg hp]
    by_cases ht : t.val = 0
    · rw [show t = 0 from Fin.ext ht, hx]
      exact hzero (by omega)
    · exact off_at hoff t ht

variable [Fintype V]

open scoped Classical in
/-- Pin the entire `s`-edge prefix. On this fiber the suffix determines the
original word, so this is a lower bound for *distinct* clean suffixes. -/
theorem pin (ct : Counts) (hD : Bounded G D) {s l j K : ℕ} (hlen : s+l = j)
    (x : V) (U Z : Finset V) (A : Finset (Word V j))
    (hA : ∀ w ∈ A, IsPath G w ∧ w 0 = x ∧ w (Fin.last j) ∈ U ∧ Off w Z)
    (hzero : s = 0 → x ∉ Z) (hbig : D^s * K < A.card) :
    ∃ q : Word V s, IsPath G q ∧ q 0 = x ∧
      K < (pool G l (q (Fin.last s)) U (if 0 < s then insert x Z else Z)).card := by
  subst j
  let pre (w : Word V (s+l)) := subWord w 0 s (by omega)
  let suf (w : Word V (s+l)) := subWord w s l (le_refl _)
  let B := (paths G s).filter (fun q => q 0 = x)
  have hpre : ∀ w ∈ A, pre w ∈ B := by
    intro w hw
    exact mem_filter.mpr ⟨by simpa [paths] using path_piece (hA w hw).1 (show 0+s ≤ s+l by omega),
      (hA w hw).2.1⟩
  obtain ⟨q, hq, hfiber⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hpre
    ((Nat.mul_le_mul_right K (ct.start G hD s x)).trans_lt hbig)
  obtain ⟨hqpath, hqx⟩ := mem_filter.mp hq
  refine ⟨q, by simpa [paths] using hqpath, hqx, hfiber.trans_le ?_⟩
  apply card_le_card_of_injOn suf
  · intro w hw
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    obtain ⟨hp, hx, hU, hoff⟩ := hA w hw
    apply mem_pool.mpr
    refine ⟨path_piece hp _, ?_, hU, suffix_avoids _ hp hx hoff hzero⟩
    rw [← he]
    exact congrArg w (Fin.ext (show s+0 = 0+s by omega))
  · intro w hw v hv he
    exact eq_of_pieces ((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm) he

end Erdos571.Branch.FanAux
