import Submission.Tree.Basic

namespace ErdosTree

/-- The contrast signature and the total together determine the assignment. -/
theorem eq_of_signature_eq_of_total_eq {h : ℕ} {x y : Tree h Bool}
    (hs : signature x = signature y) (ht : x.total = y.total) : x = y := by
  induction h with
  | zero =>
    cases x <;> cases y <;> simp_all [Tree.total]
  | succ h ih =>
    rcases x with ⟨b, l, r⟩
    rcases y with ⟨c, u, v⟩
    change (l.total - r.total, signature l, signature r) =
      (u.total - v.total, signature u, signature v) at hs
    rcases Prod.mk.inj hs with ⟨hk, hc⟩
    rcases Prod.mk.inj hc with ⟨hl, hr⟩
    have htl : l.total = u.total := by
      cases b <;> cases c <;>
        simp only [Tree.total, Bool.false_eq_true, if_false, if_true] at ht <;> omega
    have htr : r.total = v.total := by omega
    have hbc : b = c := by
      cases b <;> cases c <;> simp_all [Tree.total]
    exact Prod.ext hbc (Prod.ext (ih hl htl) (ih hr htr))

/-- Equivalently, encoding an assignment by its signature and total is injective. -/
theorem signature_total_injective (h : ℕ) :
    Function.Injective (fun x : Tree h Bool => (signature x, x.total)) := by
  intro x y hxy
  exact eq_of_signature_eq_of_total_eq (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)

/-- Within a signature fiber, every averaging weight tree is affine in the total. -/
theorem sum_sub_eq_root_mul_total_sub {h : ℕ} {w : Tree h ℤ}
    (hw : w.Averaging) {x y : Tree h Bool} (hs : signature x = signature y) :
    w.sum x - w.sum y = w.root * (x.total - y.total) := by
  induction h with
  | zero => cases x <;> cases y <;> simp [Tree.sum, Tree.total, Tree.root]
  | succ h ih =>
    rcases w with ⟨w, wl, wr⟩
    rcases x with ⟨b, l, r⟩
    rcases y with ⟨c, u, v⟩
    change (l.total - r.total, signature l, signature r) =
      (u.total - v.total, signature u, signature v) at hs
    rcases Prod.mk.inj hs with ⟨hk, hc⟩
    rcases Prod.mk.inj hc with ⟨hl, hr⟩
    rcases hw with ⟨hw, hwl, hwr⟩
    have il := ih hwl hl
    have ir := ih hwr hr
    have hd : l.total - u.total = r.total - v.total := by omega
    have hav : (wl.root + wr.root) * (l.total - u.total) =
        2 * w * (l.total - u.total) := congrArg (· * (l.total - u.total)) hw
    rw [← hd] at ir
    have hdw := congrArg (w * ·) hd
    cases b <;> cases c <;>
      simp only [Tree.sum, Tree.total, Tree.root, Bool.false_eq_true, if_false, if_true] <;>
      nlinarith [il, ir]

/-- Assignments realizing a fixed signature. -/
def signatureFiber {h : ℕ} (s : Signature h) : Finset (Tree h Bool) :=
  Finset.univ.filter (fun x => signature x = s)

/-- The set of totals feasible for a fixed signature. -/
def totalFiber {h : ℕ} (s : Signature h) : Finset ℤ :=
  (signatureFiber s).image Tree.total

@[simp] theorem mem_signatures {h : ℕ} {s : Signature h} :
    s ∈ signatures h ↔ ∃ x : Tree h Bool, signature x = s := by
  simp [signatures]

@[simp] theorem mem_signatureFiber {h : ℕ} {s : Signature h} {x : Tree h Bool} :
    x ∈ signatureFiber s ↔ signature x = s := by
  simp [signatureFiber]

@[simp] theorem mem_totalFiber {h : ℕ} {s : Signature h} {t : ℤ} :
    t ∈ totalFiber s ↔ ∃ x : Tree h Bool, signature x = s ∧ x.total = t := by
  simp [totalFiber]

/-- No multiplicity is lost when a signature fiber is mapped to its totals. -/
theorem card_totalFiber {h : ℕ} (s : Signature h) :
    (totalFiber s).card = (signatureFiber s).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  exact eq_of_signature_eq_of_total_eq
    ((mem_signatureFiber.mp hx).trans (mem_signatureFiber.mp hy).symm) hxy

/-- The lengths of all total fibers add up to the number of assignments. -/
theorem sum_card_totalFiber (h : ℕ) :
    ∑ s ∈ signatures h, (totalFiber s).card = mass h := by
  simp_rw [card_totalFiber]
  simpa [signatures, signatureFiber, card_bits] using
    (Finset.card_eq_sum_card_image (signature (h := h)) Finset.univ).symm

/-- Every realized signature has a nonempty integer interval of feasible totals. -/
theorem exists_totalFiber_eq_Icc {h : ℕ} {s : Signature h} (hs : s ∈ signatures h) :
    ∃ a b : ℤ, a ≤ b ∧ totalFiber s = Finset.Icc a b := by
  obtain ⟨x, rfl⟩ := mem_signatures.mp hs
  clear hs
  induction h with
  | zero =>
    refine ⟨0, 1, by omega, ?_⟩
    ext t
    simp only [mem_totalFiber, Finset.mem_Icc]
    constructor
    · rintro ⟨y, _, rfl⟩
      cases y <;> norm_num [Tree.total]
    · intro ht
      have ht' : t = 0 ∨ t = 1 := by omega
      rcases ht' with rfl | rfl
      · exact ⟨false, rfl, rfl⟩
      · exact ⟨true, rfl, rfl⟩
  | succ h ih =>
    rcases x with ⟨bit, l, r⟩
    obtain ⟨a, b, hab, hl⟩ := ih l
    obtain ⟨c, d, hcd, hr⟩ := ih r
    let k := l.total - r.total
    let lo := max c (a - k)
    let hi := min d (b - k)
    have hleft : a ≤ l.total ∧ l.total ≤ b := by
      rw [← Finset.mem_Icc, ← hl, mem_totalFiber]
      exact ⟨l, rfl, rfl⟩
    have hright : c ≤ r.total ∧ r.total ≤ d := by
      rw [← Finset.mem_Icc, ← hr, mem_totalFiber]
      exact ⟨r, rfl, rfl⟩
    have hlohi : lo ≤ hi := by dsimp [lo, hi, k]; omega
    refine ⟨2 * lo + k, 2 * hi + k + 1, by omega, ?_⟩
    ext t
    simp only [mem_totalFiber, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨e, u, v⟩, hs, rfl⟩
      change (u.total - v.total, signature u, signature v) =
        (k, signature l, signature r) at hs
      rcases Prod.mk.inj hs with ⟨hk, hchildren⟩
      rcases Prod.mk.inj hchildren with ⟨hu, hv⟩
      have hu' : a ≤ u.total ∧ u.total ≤ b := by
        rw [← Finset.mem_Icc, ← hl, mem_totalFiber]
        exact ⟨u, hu, rfl⟩
      have hv' : c ≤ v.total ∧ v.total ≤ d := by
        rw [← Finset.mem_Icc, ← hr, mem_totalFiber]
        exact ⟨v, hv, rfl⟩
      have hbounds : lo ≤ v.total ∧ v.total ≤ hi := by dsimp [lo, hi]; omega
      cases e <;> simp only [Tree.total, Bool.false_eq_true, if_false, if_true] <;> omega
    · intro ht
      let z := (t - k) / 2
      have hz : lo ≤ z ∧ z ≤ hi := by dsimp [z]; omega
      have huz : z + k ∈ totalFiber (signature l) := by
        rw [hl, Finset.mem_Icc]
        dsimp [lo, hi] at hz
        omega
      have hvz : z ∈ totalFiber (signature r) := by
        rw [hr, Finset.mem_Icc]
        dsimp [lo, hi] at hz
        omega
      obtain ⟨u, hu, htu⟩ := mem_totalFiber.mp huz
      obtain ⟨v, hv, htv⟩ := mem_totalFiber.mp hvz
      have hsig (e : Bool) : signature (h := h + 1) (e, u, v) =
          signature (h := h + 1) (bit, l, r) := by
        change (u.total - v.total, signature u, signature v) =
          (k, signature l, signature r)
        rw [hu, hv, htu, htv, add_sub_cancel_left]
      by_cases he : (t - k) % 2 = 0
      · refine ⟨(false, u, v), hsig false, ?_⟩
        simp only [Tree.total, Bool.false_eq_true, if_false, htu, htv]
        dsimp [z]
        omega
      · refine ⟨(true, u, v), hsig true, ?_⟩
        simp only [Tree.total, if_true, htu, htv]
        dsimp [z]
        omega

/-- Root contrasts compatible with a pair of child signatures. -/
def contrastFiber {h : ℕ} (s t : Signature h) : Finset ℤ :=
  ((totalFiber s).product (totalFiber t)).image (fun p => p.1 - p.2)

theorem mem_contrastFiber {h : ℕ} {s t : Signature h} {k : ℤ} :
    k ∈ contrastFiber s t ↔
      ∃ a b : ℤ, a ∈ totalFiber s ∧ b ∈ totalFiber t ∧ a - b = k := by
  simp only [contrastFiber, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hp, hk⟩
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    exact ⟨a, b, ha, hb, hk⟩
  · rintro ⟨a, b, ha, hb, hk⟩
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hk⟩

/-- Differences of two nonempty integer intervals form the expected interval. -/
theorem contrastFiber_eq_Icc {h : ℕ} {s t : Signature h} {a b c d : ℤ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hs : totalFiber s = Finset.Icc a b) (ht : totalFiber t = Finset.Icc c d) :
    contrastFiber s t = Finset.Icc (a - d) (b - c) := by
  ext k
  rw [mem_contrastFiber]
  simp only [hs, ht, Finset.mem_Icc]
  constructor
  · rintro ⟨u, v, hu, hv, hk⟩
    omega
  · intro hk
    refine ⟨max c (a - k) + k, max c (a - k), ?_, ?_, ?_⟩ <;> omega

/-- The number of root contrasts is the sum of the two fiber lengths minus one. -/
theorem card_contrastFiber_add_one {h : ℕ} {s t : Signature h}
    (hs : s ∈ signatures h) (ht : t ∈ signatures h) :
    (contrastFiber s t).card + 1 = (totalFiber s).card + (totalFiber t).card := by
  obtain ⟨a, b, hab, hs'⟩ := exists_totalFiber_eq_Icc hs
  obtain ⟨c, d, hcd, ht'⟩ := exists_totalFiber_eq_Icc ht
  rw [contrastFiber_eq_Icc hab hcd hs' ht', hs', ht']
  simp only [Int.card_Icc]
  omega

/-- A parent signature is feasible exactly when its root contrast is feasible. -/
theorem mem_signatures_succ {h : ℕ} {s t : Signature h} {k : ℤ} :
    ((k, s, t) : Signature (h + 1)) ∈ signatures (h + 1) ↔ k ∈ contrastFiber s t := by
  refine (mem_signatures (h := h + 1) (s := (k, s, t))).trans ?_
  rw [mem_contrastFiber]
  constructor
  · rintro ⟨⟨e, l, r⟩, hs⟩
    change (l.total - r.total, signature l, signature r) = (k, s, t) at hs
    rcases Prod.mk.inj hs with ⟨hk, hc⟩
    rcases Prod.mk.inj hc with ⟨hl, hr⟩
    exact ⟨l.total, r.total, mem_totalFiber.mpr ⟨l, hl, rfl⟩,
      mem_totalFiber.mpr ⟨r, hr, rfl⟩, hk⟩
  · rintro ⟨a, b, ha, hb, hk⟩
    obtain ⟨l, hl, rfl⟩ := mem_totalFiber.mp ha
    obtain ⟨r, hr, rfl⟩ := mem_totalFiber.mp hb
    refine ⟨(false, l, r), ?_⟩
    change (l.total - r.total, signature l, signature r) = (k, s, t)
    rw [hk, hl, hr]

theorem card_signatures_filter_children (h : ℕ) (s t : Signature h) :
    ((signatures (h + 1)).filter (fun z => z.2 = (s, t))).card =
      (contrastFiber s t).card := by
  have heq : (signatures (h + 1)).filter (fun z => z.2 = (s, t)) =
      (contrastFiber s t).image (fun k => ((k, s, t) : Signature (h + 1))) := by
    ext z
    rcases z with ⟨k, s', t'⟩
    constructor
    · intro hz
      rcases Finset.mem_filter.mp hz with ⟨hzmem, hc⟩
      change (s', t') = (s, t) at hc
      rcases Prod.mk.inj hc with ⟨rfl, rfl⟩
      exact Finset.mem_image.mpr ⟨k, mem_signatures_succ.mp hzmem, rfl⟩
    · intro hz
      obtain ⟨k', hk, he⟩ := Finset.mem_image.mp hz
      cases he
      exact Finset.mem_filter.mpr ⟨mem_signatures_succ.mpr hk, rfl⟩
  rw [heq]
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  exact congrArg Prod.fst hab

/-- Count parent signatures by first fixing their two child signatures. -/
theorem card_signatures_succ_eq_sum (h : ℕ) :
    (signatures (h + 1)).card =
      ∑ s ∈ signatures h, ∑ t ∈ signatures h, (contrastFiber s t).card := by
  have hmap : (↑(signatures (h + 1)) : Set (Signature (h + 1))).MapsTo
      (fun z => z.2) (↑((signatures h).product (signatures h))) := by
    intro z hz
    obtain ⟨x, rfl⟩ := mem_signatures.mp hz
    exact Finset.mem_product.mpr
      ⟨mem_signatures.mpr ⟨x.2.1, rfl⟩, mem_signatures.mpr ⟨x.2.2, rfl⟩⟩
  calc
    (signatures (h + 1)).card =
        ∑ p ∈ (signatures h).product (signatures h),
          ((signatures (h + 1)).filter (fun z => z.2 = p)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ = ∑ p ∈ (signatures h).product (signatures h),
          (contrastFiber p.1 p.2).card := by
      apply Finset.sum_congr rfl
      intro p hp
      exact card_signatures_filter_children h p.1 p.2
    _ = _ := Finset.sum_product _ _ _

/-- The subtraction-free form of the signature-count recurrence. -/
theorem card_signatures_succ_add_sq (h : ℕ) :
    (signatures (h + 1)).card + (signatures h).card * (signatures h).card =
      2 * mass h * (signatures h).card := by
  calc
    (signatures (h + 1)).card + (signatures h).card * (signatures h).card =
        ∑ s ∈ signatures h, ∑ t ∈ signatures h, ((contrastFiber s t).card + 1) := by
      simp [card_signatures_succ_eq_sum, Finset.sum_add_distrib]
    _ = ∑ s ∈ signatures h, ∑ t ∈ signatures h,
          ((totalFiber s).card + (totalFiber t).card) := by
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro t ht
      exact card_contrastFiber_add_one hs ht
    _ = (signatures h).card * (∑ s ∈ signatures h, (totalFiber s).card) +
          (signatures h).card * (∑ t ∈ signatures h, (totalFiber t).card) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 2 * mass h * (signatures h).card := by
      rw [sum_card_totalFiber]
      ring

/-- There are no more signatures than assignments. -/
theorem card_signatures_le_mass (h : ℕ) : (signatures h).card ≤ mass h := by
  calc
    (signatures h).card ≤ (Finset.univ : Finset (Tree h Bool)).card := Finset.card_image_le
    _ = mass h := by simp [card_bits]

/-- The exact multiplicative signature-count recurrence. -/
theorem card_signatures_succ (h : ℕ) :
    (signatures (h + 1)).card =
      (signatures h).card * (2 * mass h - (signatures h).card) := by
  have hle : (signatures h).card ≤ 2 * mass h := by
    have := card_signatures_le_mass h
    omega
  have heq : (signatures h).card * (2 * mass h - (signatures h).card) +
      (signatures h).card * (signatures h).card = 2 * mass h * (signatures h).card := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    ring
  have hrec := card_signatures_succ_add_sq h
  omega

@[simp] theorem card_signatures_zero : (signatures 0).card = 1 := by
  change ((Finset.univ : Finset Bool).image (fun _ => ())).card = 1
  simp

/-- The recursively defined code size is exactly the number of realized signatures. -/
@[simp] theorem card_signatures (h : ℕ) : (signatures h).card = codeSize h := by
  induction h with
  | zero => exact card_signatures_zero
  | succ h ih => rw [card_signatures_succ, codeSize_succ, ih]

end ErdosTree
