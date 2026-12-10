import Submission.ApexRaw

/-! # Fibers of segments at a fixed position

Split a segment at an interior position. Its prefix and suffix come from the
corresponding positions of the original family and together determine the whole
segment. This gives both the head-second-tail bound and an avoidance criterion
for rich endpoints.
-/

open SimpleGraph Finset

namespace Erdos571.ApexPaths.Clean

variable {V : Type*}

/-- The distinct length-`h` segments starting at `i`. -/
abbrev slices [DecidableEq V] {m : ℕ} (P : Finset (Seq V m)) (i h : ℕ) (hi : i+h ≤ m) :
    Finset (Seq V h) := P.image (fun p ↦ seg p i h hi)

lemma slices_valid [DecidableEq V] {m : ℕ} {G : SimpleGraph V} {P : Finset (Seq V m)}
    (hP : ∀ p ∈ P, MapPath G m p) (i h : ℕ) (hi : i+h ≤ m) :
    ∀ q ∈ slices P i h hi, MapPath G h q := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact (hP p hp).seg i h hi

lemma endsCount_mono {h : ℕ} {P Q : Finset (Seq V h)} (hs : P ⊆ Q) (x y : V) :
    endsCount P x y ≤ endsCount Q x y := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ hs)

private lemma sub_slice [DecidableEq V] {m i h : ℕ} {P : Finset (Seq V m)}
    {hi : i+h ≤ m} {q : Seq V h} (hq : q ∈ slices P i h hi) (a l : ℕ) (ha : a+l ≤ h) :
    seg q a l ha ∈ slices P (i+a) l (by omega) := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  refine Finset.mem_image.mpr ⟨p, hp, ?_⟩
  funext t
  apply congrArg p
  apply Fin.ext
  exact Nat.add_assoc _ _ _

private lemma eq_of_split {h : ℕ} (k : Fin (h+1)) {p q : Seq V h}
    (hl : seg p 0 k.val (by omega) = seg q 0 k.val (by omega))
    (hr : seg p k.val (h-k.val) (by omega) = seg q k.val (h-k.val) (by omega)) : p = q := by
  funext t
  by_cases ht : t.val ≤ k.val
  · simpa only [seg, Nat.zero_add] using congrFun hl ⟨t.val, by omega⟩
  · have he : k.val + (t.val - k.val) = t.val := by omega
    simpa only [seg, he] using congrFun hr ⟨t.val-k.val, by omega⟩

open Classical in
private noncomputable def midFiber {h : ℕ} (Q : Finset (Seq V h)) (k : Fin (h+1))
    (x z y : V) : Finset (Seq V h) :=
  Q.filter (fun q ↦ q 0 = x ∧ q k = z ∧ q (Fin.last h) = y)

open Classical in
private noncomputable def endFiber {h : ℕ} (Q : Finset (Seq V h)) (x y : V) :
    Finset (Seq V h) := Q.filter (fun q ↦ q 0 = x ∧ q (Fin.last h) = y)

private lemma mem_midFiber {h : ℕ} {Q : Finset (Seq V h)} {k : Fin (h+1)}
    {p : Seq V h} {x z y : V} : p ∈ midFiber Q k x z y ↔
      p ∈ Q ∧ p 0 = x ∧ p k = z ∧ p (Fin.last h) = y := by
  classical
  exact Finset.mem_filter

private lemma mem_endFiber {h : ℕ} {Q : Finset (Seq V h)} {p : Seq V h} {x y : V} :
    p ∈ endFiber Q x y ↔ p ∈ Q ∧ p 0 = x ∧ p (Fin.last h) = y := by
  classical
  exact Finset.mem_filter

/-- Fixing the endpoints and an extra value at index `k` allows an injection
into the product of two endpoint fibers at specified positions. -/
private lemma card_midFiber_le [DecidableEq V] {m : ℕ} (P : Finset (Seq V m))
    (i h : ℕ) (hi : i+h ≤ m) (k : Fin (h+1)) (x z y : V) :
    (midFiber (slices P i h hi) k x z y).card ≤
      endsCount (slices P i k.val (by omega)) x z *
      endsCount (slices P (i+k.val) (h-k.val) (by omega)) z y := by
  classical
  let A := endFiber (slices P i k.val (by omega)) x z
  let B := endFiber (slices P (i+k.val) (h-k.val) (by omega)) z y
  calc
    _ ≤ (A ×ˢ B).card := by
      apply Finset.card_le_card_of_injOn (fun q : Seq V h ↦
        (seg q 0 k.val (by omega), seg q k.val (h-k.val) (by omega)))
      · intro q hq
        obtain ⟨hq, hx, hz, hy⟩ := mem_midFiber.mp hq
        apply Finset.mem_product.mpr
        constructor
        · apply mem_endFiber.mpr
          refine ⟨?_, ?_, ?_⟩
          · simpa only [Nat.add_zero] using sub_slice hq 0 k.val (by omega)
          · exact hx
          · simpa only [seg, Fin.val_last, Nat.zero_add] using hz
        · apply mem_endFiber.mpr
          refine ⟨sub_slice hq k.val (h-k.val) (by omega), ?_, ?_⟩
          · simpa only [seg, Fin.val_zero, Nat.add_zero] using hz
          · simpa only [seg, Fin.val_last, Fin.last, Nat.add_sub_of_le (show k.val ≤ h by omega)] using hy
      · intro p _ q _ he
        exact eq_of_split k (congrArg Prod.fst he) (congrArg Prod.snd he)
    _ = _ := Finset.card_product A B

/-- The left prefix has length one when `k=1`, so it costs no extra factor. -/
lemma tripleCount_slices_le [DecidableEq V] {m h F : ℕ} {P : Finset (Seq V m)}
    (hh : 2 ≤ h) (good : GoodSegs P (h-1) F) (i : ℕ) (hi : i+h ≤ m) (x z y : V) :
    tripleCount (slices P i h hi) (by omega) x z y ≤ F := by
  let k : Fin (h+1) := ⟨1, by omega⟩
  calc
    _ ≤ _ := card_midFiber_le P i h hi k x z y
    _ ≤ 1 * F := Nat.mul_le_mul (endsCount_one_le _ _ _) (good (h-1) (by omega) le_rfl _ _ _ _)
    _ = F := Nat.one_mul _

/-- A large enough endpoint fiber contains a path avoiding every prescribed
set of at most `R` internal vertices. All shorter-segment estimates here are
at their original positions (no union over starting positions). -/
lemma rich_of_large_fiber [DecidableEq V] {m h F R : ℕ} {P : Finset (Seq V m)}
    {G : SimpleGraph V} (valid : ∀ p ∈ P, MapPath G m p) (good : GoodSegs P (h-1) F)
    (i : ℕ) (hi : i+h ≤ m) (x y : V)
    (large : (h+1)*R*(F*F) < endsCount (slices P i h hi) x y) : Rich G h R x y := by
  classical
  intro B hB
  let Q := slices P i h hi
  let I : Finset (Fin (h+1)) := Finset.univ.filter (fun k ↦ 0 < k.val ∧ k.val < h)
  let A := I ×ˢ B
  let bad (t : Fin (h+1) × V) := midFiber Q t.1 x t.2 y
  have hbad : ∀ t ∈ A, (bad t).card ≤ F*F := by
    intro t ht
    obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp (Finset.mem_product.mp ht).1
    exact (card_midFiber_le P i h hi t.1 x t.2 y).trans
      (Nat.mul_le_mul (good _ (by omega) (by omega) _ _ _ _) (good _ (by omega) (by omega) _ _ _ _))
  have hA : A.card ≤ (h+1)*R := by
    have hI : I.card ≤ h+1 := by simpa only [Fintype.card_fin] using Finset.card_le_univ I
    exact (Finset.card_product I B).le.trans (Nat.mul_le_mul hI hB)
  have hlt : (A.biUnion bad).card < (endFiber Q x y).card :=
    (Finset.card_biUnion_le_card_mul A bad (F*F) hbad).trans_lt
      ((Nat.mul_le_mul_right (F*F) hA).trans_lt large)
  obtain ⟨p, hp, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hp, hx, hy⟩ := mem_endFiber.mp hp
  refine ⟨p, slices_valid valid i h hi p hp, hx, hy, ?_⟩
  intro k hk₀ hk₁ hhit
  apply hn
  exact Finset.mem_biUnion.mpr ⟨(k, p k), Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀, hk₁⟩, hhit⟩,
    mem_midFiber.mpr ⟨hp, hx, rfl, hy⟩⟩

end Erdos571.ApexPaths.Clean
