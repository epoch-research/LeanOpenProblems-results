import Submission.Graphs
import Submission.Digits
import Submission.Branch
import Submission.Section

/-! # Counting pairs with specified endpoint keys -/
namespace Erdos66.Book
open Finset
noncomputable section

variable {B : Book} {q : Params} {a b i : ℕ} {τ u : Table} {n x y : ℤ}

/-- Given the preceding digits, both shifts are fixed. Translate a bound for the
possible first summands of a fixed sum into a bound for the next raw residue. -/
private lemma rep_branch {I : Finset ℕ} {E : ℤ → Prop} {w : ℕ → ℕ}
    (ha : ∀ i, B.inputs a i ⊆ B.pred I i) (hb : ∀ i, B.inputs b i ⊆ B.pred I i)
    (τ : Table) (n : ℤ)
    (hf : ∀ i ∈ I, ∃ F : ZMod (B.D i) → Finset (ZMod (B.D i)),
      (∀ t, #(F t) ≤ w i) ∧ ∀ x, E x →
        B.digit τ a i x ∈ F (B.digit τ a i x + B.digit τ b i (n-x))) :
    B.Branch I E w := by
  intro i hi z
  obtain ⟨F, hc, hm⟩ := hf i hi
  let t := (n : ZMod (B.D i)) - B.shiftAt τ a i z - B.shiftAt τ b i (n-z)
  refine ⟨(F t).map (Equiv.subRight (B.shiftAt τ a i z)).symm.toEmbedding, ?_, ?_⟩
  · rw [card_map]
    exact hc t
  intro x hx hsame
  have hs := (hsame.mono (ha i)).shiftAt τ
  have ht : B.digit τ a i x + B.digit τ b i (n-x) = t := by
    rw [digit, digit, hs, ((hsame.mono (hb i)).sub_right n).shiftAt τ, Int.cast_sub]
    unfold t
    abel
  have hd := hm x hx
  rw [ht, digit, hs] at hd
  rw [mem_map_equiv, Equiv.symm_symm, Equiv.subRight_apply]
  exact hd

private lemma joint_mem (hi : i ∈ B.common a b) (hx : B.joint τ a b n x) :
    B.digit τ a i x ∈ reps (B.des i).S (B.digit τ a i x + B.digit τ b i (n-x)) := by
  rw [mem_reps, add_sub_cancel_left]
  exact hx i hi

/-- Allow every residue outside the common digits. -/
private def jointWeight (B : Book) (a b i : ℕ) : ℕ :=
  if i ∈ B.common a b then 2 * B.cap i else B.D i

private lemma joint_branch_of_inputs (h : B.Window q a b) {I : Finset ℕ}
    (ha : ∀ i, B.inputs a i ⊆ B.pred I i) (hb : ∀ i, B.inputs b i ⊆ B.pred I i)
    (τ : Table) (n : ℤ) : B.Branch I (B.joint τ a b n) (B.jointWeight a b) := by
  refine rep_branch ha hb τ n ?_
  intro i _
  by_cases hi : i ∈ B.common a b
  · refine ⟨reps (B.des i).S, ?_, fun _ hx ↦ joint_mem hi hx⟩
    intro t
    rw [jointWeight, if_pos hi]
    have hg := h.good i (h.common_sub hi)
    have h₂ : 1 + q.η ≤ 2 := by linarith only [q.hf']
    exact_mod_cast (hg.hi t).trans (mul_le_mul h₂ (h.cap2 i (h.common_sub hi))
      (zero_le_one.trans hg.one) (by norm_num))
  · exact ⟨fun _ ↦ univ, fun _ ↦ by simp [jointWeight, hi, ZMod.card], fun _ _ ↦ mem_univ _⟩

/-- In an aligned window the common digits alone contain all the inputs. -/
theorem joint_branch {B : Book} {q : Params} {a b : ℕ} (h : B.Window q a b)
    (h' : B.Aligned a b) (τ : Table) (n : ℤ) :
    B.Branch (B.common a b) (B.joint τ a b n) (fun i ↦ 2 * B.cap i) := by
  intro i hi z
  simpa only [jointWeight, if_pos hi] using
    joint_branch_of_inputs h h'.inputs_left h'.inputs_right τ n i hi z

private lemma label_of_key {k : Key} (hi : i ∈ B.active a) (hk : B.key τ u a x = k) :
    (B.des i).c (B.digit τ a i x) = (k.tags i).1 := by
  rw [← hk]
  simp only [key, tags, if_pos hi, tag]

private lemma joint_fiber (h' : B.Aligned a b) (hi : i ∈ B.common a b) {k l : Key}
    (hx : B.joint τ a b n x) (hk : B.key τ u a x = k) (hl : B.key τ u b (n-x) = l) :
    B.digit τ a i x ∈ fiber (B.des i).S (B.des i).c
      (B.digit τ a i x + B.digit τ b i (n-x)) (k.tags i).1 (l.tags i).1 := by
  rw [mem_fiber, add_sub_cancel_left]
  exact ⟨joint_mem hi hx, label_of_key (h'.common_left hi) hk, label_of_key (h'.common_right hi) hl⟩

/-- A second member of a label fiber would witness a collision for the first. -/
private lemma ordinary_card {D : ℕ} (A : Design D) (t : ZMod D) (k l : ℕ) :
    #(fiber A.S A.c t k l \ bad A.S A.c t) ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨hx, hgood⟩ := mem_sdiff.mp hx
  obtain ⟨hx, hxk, hxl⟩ := mem_fiber.mp hx
  obtain ⟨hy, hyk, hyl⟩ := mem_fiber.mp (mem_sdiff.mp hy).1
  by_contra hxy
  exact hgood (mem_bad.mpr ⟨hx, y, hy, Ne.symm hxy, hyk.trans hxk.symm, hyl.trans hxl.symm⟩)

private lemma key_branch (h : B.Window q a b) (h' : B.Aligned a b)
    (τ u : Table) (n : ℤ) (k l : Key) :
    B.Branch (B.common a b)
      (fun x ↦ B.pair τ a b n x ∧ B.key τ u a x = k ∧ B.key τ u b (n-x) = l) (fun _ ↦ 2) := by
  refine rep_branch h'.inputs_left h'.inputs_right τ n ?_
  intro i hi
  refine ⟨fun t ↦ fiber (B.des i).S (B.des i).c t (k.tags i).1 (l.tags i).1,
    fun t ↦ (h.good i (h.common_sub hi)).mult t _ _, ?_⟩
  rintro x ⟨hp, hk, hl⟩
  exact joint_fiber h' hi (pair_joint h hp) hk hl

private lemma ordinary_branch (h : B.Window q a b) (h' : B.Aligned a b)
    (τ u : Table) (n : ℤ) (k l : Key) :
    B.Branch (B.common a b) (fun x ↦ B.pair τ a b n x ∧ B.key τ u a x = k ∧
      B.key τ u b (n-x) = l ∧ ¬ B.exceptional τ a b n x) (fun _ ↦ 1) := by
  refine rep_branch h'.inputs_left h'.inputs_right τ n ?_
  intro i hi
  refine ⟨fun t ↦ fiber (B.des i).S (B.des i).c t (k.tags i).1 (l.tags i).1 \
      bad (B.des i).S (B.des i).c t, fun t ↦ ordinary_card (B.des i) t _ _, ?_⟩
  rintro x ⟨hp, hk, hl, hne⟩
  exact mem_sdiff.mpr ⟨joint_fiber h' hi (pair_joint h hp) hk hl,
    fun hc ↦ hne ⟨i, hi, hc⟩⟩

private lemma same_range {j k : ℕ} (hl : B.Same (range j) x y)
    (hm : B.Same (Ico j k) x y) : B.Same (range k) x y := by
  intro i hi
  rcases lt_or_ge i j with hlt | hge
  · exact hl i (mem_range.mpr hlt)
  · exact hm i (mem_Ico.mpr ⟨hge, mem_range.mp hi⟩)

private lemma key_inj (hk : B.key τ u a x = B.key τ u a y) (hs : B.Same (B.active a) x y) :
    x = y :=
  B.high_inj a (same_range ((B.low_eq a x y).mp (congrArg Key.low hk)) hs)
    (congrArg Key.high hk)

/-- The whole band contains the inputs on either side, even without alignment. -/
private lemma band_card (h : B.Window q a b) (τ : Table) (n : ℤ) (s : Finset ℤ)
    (hs : ∀ x ∈ s, B.pair τ a b n x)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, B.Same (B.band a b) x y → x = y) :
    s.card ≤ B.moduli (B.band a b \ B.common a b) * q.G := by
  have hbr := joint_branch_of_inputs h (inputs_mono ((B.live_sub a).trans h.active_sub))
    (inputs_mono ((B.live_sub b).trans h.other_sub)) τ n
  refine (branch_card hbr s (fun x hx ↦ pair_joint h (hs x hx)) hinj).trans ?_
  rw [← prod_sdiff h.common_sub]
  refine Nat.mul_le_mul ?_ (le_trans ?_ (h.bran_le h.common_sub))
  · exact le_of_eq (prod_congr rfl fun i hi ↦ if_neg (mem_sdiff.mp hi).2)
  · exact le_of_eq (prod_congr rfl fun i hi ↦ if_pos hi)

/-- For two fixed keys, the right low coordinate supplies the missing digits
below `lo b`, and the left high coordinate completes the reconstruction. -/
private lemma common_card {w : ℕ} {E : ℤ → Prop} {k l : Key}
    (hbr : B.Branch (B.common a b) E (fun _ ↦ w)) (s : Finset ℤ) (hs : ∀ x ∈ s, E x)
    (hkeys : ∀ x ∈ s, B.key τ u a x = k ∧ B.key τ u b (n-x) = l) :
    s.card ≤ w ^ #(B.common a b) := by
  rw [← prod_const]
  refine branch_card hbr s hs ?_
  intro x hx y hy hxy
  obtain ⟨hxk, hxl⟩ := hkeys x hx
  obtain ⟨hyk, hyl⟩ := hkeys y hy
  have hlo := (B.low_eq b (n-x) (n-y)).mp (congrArg Key.low (hxl.trans hyl.symm))
  refine B.high_inj a (same_range ?_ hxy) (congrArg Key.high (hxk.trans hyk.symm))
  simpa only [sub_sub_cancel] using hlo.sub_right n

/-- On the diagonal every low digit solves `2x = n` at an odd prime. -/
private lemma diag_low (hx : B.key τ u a x = B.key τ u a (n-x))
    (hy : B.key τ u a y = B.key τ u a (n-y)) : B.Same (range (B.lo a)) x y := by
  intro i hi
  have hx' := (B.low_eq a x (n-x)).mp (congrArg Key.low hx) i hi
  have hy' := (B.low_eq a y (n-y)).mp (congrArg Key.low hy) i hi
  rw [Int.cast_sub] at hx' hy'
  have htwo : (2 : ZMod (B.D i)) ≠ 0 := by
    rw [ne_eq, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (B.odd i)
  apply mul_left_cancel₀ htwo
  rw [two_mul, two_mul]
  exact (eq_sub_iff_add_eq.mp hx').trans (eq_sub_iff_add_eq.mp hy').symm

/-- Subtraction eliminates the equal high coordinates at the two endpoints. -/
private lemma diag_sub (hx : B.key τ u a x = B.key τ u a (n-x)) :
    x - (n-x) = B.sect a x - B.sect a (n-x) := by
  have hh : B.high a x = B.high a (n-x) := congrArg Key.high hx
  have he := congrArg₂ (· - ·) (B.coord a x) (B.coord a (n-x))
  rwa [hh, add_sub_add_right_eq_sub] at he

private lemma diag_inj (hx : B.key τ u a x = B.key τ u a (n-x))
    (hy : B.key τ u a y = B.key τ u a (n-y)) (hs : B.Same (B.active a) x y) : x = y := by
  have h := same_range (diag_low hx hy) hs
  have he := diag_sub hx
  rw [B.sect_same a h, B.sect_same a (h.sub_right n), ← diag_sub hy] at he
  omega

/-- Bounds for rows, columns, loops and individual ordered key pairs. -/
theorem pair_counts {B : Book} {q : Params} {a b : ℕ} (h : B.Window q a b) :
    B.PairCounts q a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ u n s k hs
    refine band_card h τ n s (fun x hx ↦ (hs x hx).1) ?_
    intro x hx y hy hxy
    exact key_inj ((hs x hx).2.trans (hs y hy).2.symm) (hxy.mono h.active_sub)
  · intro τ u n s l hs
    refine band_card h τ n s (fun x hx ↦ (hs x hx).1) ?_
    intro x hx y hy hxy
    exact sub_right_inj.mp (key_inj ((hs x hx).2.trans (hs y hy).2.symm)
      ((hxy.mono h.other_sub).sub_right n))
  · intro hab
    subst b
    intro τ u n s hs
    have hb := band_card h τ n s (fun x hx ↦ (hs x hx).1)
      (fun x hx y hy hxy ↦ diag_inj (hs x hx).2 (hs y hy).2 hxy)
    simpa [band, common, moduli] using hb
  · intro h' τ u n s k l hs
    refine (common_card (key_branch h h' τ u n k l) s hs (fun x hx ↦ (hs x hx).2)).trans ?_
    exact Nat.pow_le_pow_right (by decide) (h.len h.common_sub)
  · intro h' τ u n s k l hs
    simpa only [one_pow] using common_card (ordinary_branch h h' τ u n k l) s hs
      (fun x hx ↦ ⟨(hs x hx).2.1, (hs x hx).2.2.1⟩)

end
end Erdos66.Book
