import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin

/-! # Finite transverse prices on literal integer product sheets

`U` and `V` are independent signed vertex banks; `W` is a signed bank of sheet
coefficients. A slot `(s,u,v)` tests the *integer* `h + s*u*v`. Slots, not their
image in `ℤ`, are counted throughout. No assumption of a covering or of random
or freely movable residues is made.
-/

namespace Erdos970.Research.Sheet57
open Finset

/-- Multiplicity of a numerical residue in a vertex or sheet bank. -/
def residueCount (A : Finset ℤ) (q : ℕ) (r : ZMod q) : ℕ :=
  (A.filter fun a : ℤ => (a : ZMod q) = r).card

/-- The literal product before any reduction modulo a prime. -/
def productValue (x : ℤ × ℤ) : ℤ := x.1 * x.2

/-- Number of ordered `(s,v)` representations of the numerical product residue `r`. -/
def productCount (W V : Finset ℤ) (q : ℕ) (r : ZMod q) : ℕ :=
  ((W ×ˢ V).filter fun x => (productValue x : ZMod q) = r).card

/-- Maximum over represented *nonzero* residues, zero if there are none. -/
def cap (W V : Finset ℤ) (q : ℕ) : ℕ :=
  (((W ×ˢ V).image fun x => (productValue x : ZMod q)).erase 0).sup (productCount W V q)

/-- Ordered two-bank hits at the literal origin. -/
def pairHits (U V : Finset ℤ) (h : ℤ) (q : ℕ) : Finset (ℤ × ℤ) :=
  (U ×ˢ V).filter fun x => (q : ℤ) ∣ h + x.1*x.2

/-- Slot order throughout the sheet API: `(s,u,v)` in `W × U × V`. -/
def slots (W U V : Finset ℤ) : Finset (ℤ × ℤ × ℤ) := W ×ˢ (U ×ˢ V)

/-- The tested integer, without rescaling the origin or the axes. -/
def site (h : ℤ) (x : ℤ × ℤ × ℤ) : ℤ := h + x.1*x.2.1*x.2.2

/-- Ordered three-bank hits at one prime. -/
def sheetHits (W U V : Finset ℤ) (h : ℤ) (q : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (slots W U V).filter fun x => (q : ℤ) ∣ site h x

/-- An aligned prime hits exactly the two coordinate axes modulo that prime. -/
theorem pairHit_aligned {q : ℕ} (hq : q.Prime) {h : ℤ} (hh : (q : ℤ) ∣ h) (u v : ℤ) :
    (q : ℤ) ∣ h + u*v ↔ (q : ℤ) ∣ u ∨ (q : ℤ) ∣ v := by
  rw [dvd_add_right hh, (Nat.prime_iff_prime_int.mp hq).dvd_mul]

/-- Alignment includes the sheet axis: a sheet divisible by `q` is hit in full. -/
theorem sheetHit_aligned {q : ℕ} (hq : q.Prime) {h : ℤ} (hh : (q : ℤ) ∣ h) (s u v : ℤ) :
    (q : ℤ) ∣ h + s*u*v ↔ (q : ℤ) ∣ s ∨ (q : ℤ) ∣ u ∨ (q : ℤ) ∣ v := by
  rw [pairHit_aligned hq hh, (Nat.prime_iff_prime_int.mp hq).dvd_mul, or_assoc]

private theorem dvd_shift_iff (q : ℕ) (h u t : ℤ) :
    (q : ℤ) ∣ h + u*t ↔ (u : ZMod q) * (t : ZMod q) = -(h : ZMod q) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul,
    add_comm, add_eq_zero_iff_eq_neg]

/-- Exact degree of the numerical target in the two-bank test (also at zero). -/
theorem pairHits_card_eq_productCount (U V : Finset ℤ) (h : ℤ) (q : ℕ) :
    (pairHits U V h q).card = productCount U V q (-(h : ZMod q)) := by
  unfold pairHits productCount
  apply congrArg Finset.card
  ext x
  simp only [mem_filter, dvd_shift_iff, productValue, Int.cast_mul]

/-- If the target is nonzero, a zero multiplier hits nothing; a unit multiplier
pulls it back to a single nonzero fibre. -/
private theorem scaled_row_le {α K : Type*} [Field K] [DecidableEq K]
    (A : Finset α) (f : α → K) (a : K) {r : K} (hr : r ≠ 0) {b : ℕ}
    (hb : ∀ t ≠ 0, (A.filter fun x => f x = t).card ≤ b) :
    (A.filter fun x => a * f x = r).card ≤ b := by
  by_cases ha : a = 0
  · simp [ha, Ne.symm hr]
  refine (card_le_card ?_).trans (hb (r/a) (div_ne_zero hr ha))
  intro x hx
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx, (eq_div_iff ha).mpr ((mul_comm ..).trans he)⟩

private theorem shift_row_le {α : Type*} (A : Finset α) (f : α → ℤ) (u : ℤ)
    {h : ℤ} {q b : ℕ} (hq : q.Prime) (hh : ¬ (q : ℤ) ∣ h)
    (hb : ∀ r : ZMod q, r ≠ 0 → (A.filter fun x => (f x : ZMod q) = r).card ≤ b) :
    (A.filter fun x => (q : ℤ) ∣ h + u * f x).card ≤ b := by
  let : Fact q.Prime := ⟨hq⟩
  have hn := mt (ZMod.intCast_zmod_eq_zero_iff_dvd h q).mp hh
  simpa only [dvd_shift_iff] using scaled_row_le A (fun x => (f x : ZMod q))
    (u : ZMod q) (neg_ne_zero.mpr hn) hb

private theorem rows_le {α β : Type*} (A : Finset α) (B : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] {k : ℕ}
    (hk : ∀ a ∈ A, (B.filter (P a)).card ≤ k) :
    ((A ×ˢ B).filter fun x => P x.1 x.2).card ≤ A.card * k := by
  calc
    _ = ∑ a ∈ A, (B.filter (P a)).card := by simp only [card_filter, sum_product]
    _ ≤ ∑ _a ∈ A, k := sum_le_sum hk
    _ = _ := by simp

/-- The zero fibre of `V` need not obey the multiplicity bound. -/
theorem pairHits_le (U V : Finset ℤ) {h : ℤ} {q b : ℕ} (hq : q.Prime)
    (hh : ¬ (q : ℤ) ∣ h) (hb : ∀ r : ZMod q, r ≠ 0 → residueCount V q r ≤ b) :
    (pairHits U V h q).card ≤ U.card * b :=
  rows_le U V (fun u v => (q : ℤ) ∣ h + u*v) fun u _ => shift_row_le V id u hq hh hb

theorem residueCount_le_one_of_injOn {A : Finset ℤ} {q : ℕ}
    (hinj : Set.InjOn (fun a : ℤ => (a : ZMod q)) (A : Set ℤ)) (r : ZMod q) :
    residueCount A q r ≤ 1 :=
  card_le_one.mpr fun _ hx _ hy => hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem pairHits_le_of_injOn (U V : Finset ℤ) {h : ℤ} {q : ℕ} (hq : q.Prime)
    (hh : ¬ (q : ℤ) ∣ h) (hinj : Set.InjOn (fun v : ℤ => (v : ZMod q)) (V : Set ℤ)) :
    (pairHits U V h q).card ≤ U.card := by
  simpa using pairHits_le U V hq hh (b := 1) fun r _ => residueCount_le_one_of_injOn hinj r

/-- Characterize the cap without having to enumerate even the unrepresented residues. -/
theorem cap_le_iff (W V : Finset ℤ) (q b : ℕ) :
    cap W V q ≤ b ↔ ∀ r : ZMod q, r ≠ 0 → productCount W V q r ≤ b := by
  constructor
  · intro h r hr
    by_cases he : ((W ×ˢ V).filter fun x => (productValue x : ZMod q) = r).Nonempty
    · obtain ⟨x, hx⟩ := he
      exact (Finset.sup_le_iff.mp h) r (mem_erase.mpr ⟨hr, mem_image.mpr ⟨x, mem_filter.mp hx⟩⟩)
    · simp [productCount, not_nonempty_iff_eq_empty.mp he]
  · exact fun hb => Finset.sup_le fun r hr => hb r (mem_erase.mp hr).1

theorem productCount_comm (W V : Finset ℤ) (q : ℕ) (r : ZMod q) :
    productCount W V q r = productCount V W q r := by
  simp only [productCount, card_filter]
  rw [sum_product, sum_product_right]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro v _
  simp [productValue, mul_comm]

theorem cap_comm (W V : Finset ℤ) (q : ℕ) : cap W V q = cap V W q := by
  suffices hs : ∀ A B : Finset ℤ, cap A B q ≤ cap B A q from le_antisymm (hs W V) (hs V W)
  intro A B
  apply (cap_le_iff ..).mpr
  intro r hr
  rw [productCount_comm]
  exact (cap_le_iff B A q _).mp le_rfl r hr

/-- At a prime, each individual sheet costs at most one nonzero vertex fibre. -/
theorem cap_le_card_mul (W V : Finset ℤ) {q b : ℕ} (hq : q.Prime)
    (hb : ∀ r : ZMod q, r ≠ 0 → residueCount V q r ≤ b) : cap W V q ≤ W.card * b := by
  let : Fact q.Prime := ⟨hq⟩
  apply (cap_le_iff ..).mpr
  intro r hr
  simpa only [productCount, productValue, Int.cast_mul] using
    rows_le W V (fun s v => (s : ZMod q) * (v : ZMod q) = r)
      fun s _ => scaled_row_le V (fun v => (v : ZMod q)) (s : ZMod q) hr hb

/-- Either factor can serve as the first coordinate of a product representation. -/
theorem cap_le_of_multiplicities (W V : Finset ℤ) {q a b : ℕ} (hq : q.Prime)
    (ha : ∀ r : ZMod q, r ≠ 0 → residueCount W q r ≤ a)
    (hb : ∀ r : ZMod q, r ≠ 0 → residueCount V q r ≤ b) :
    cap W V q ≤ min (W.card * b) (V.card * a) := by
  exact le_min (cap_le_card_mul W V hq hb) ((cap_comm W V q).le.trans (cap_le_card_mul V W hq ha))

/-- No factor `|W|`: two congruent *physical* products in `[L,R]` coincide
when `R-L < q`; injectivity then recovers the ordered pair. -/
theorem cap_le_one_of_short (W V : Finset ℤ) {q : ℕ} {L R : ℤ} (hdiam : R - L < (q : ℤ))
    (hbox : ∀ x ∈ W ×ˢ V, L ≤ productValue x ∧ productValue x ≤ R)
    (hinj : Set.InjOn productValue (↑(W ×ˢ V) : Set (ℤ × ℤ))) : cap W V q ≤ 1 := by
  apply (cap_le_iff ..).mpr
  intro r _
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx, hxr⟩ := mem_filter.mp hx
  obtain ⟨hy, hyr⟩ := mem_filter.mp hy
  apply hinj hx hy
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp (hyr.trans hxr.symm)
  apply Int.eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd ?_)
  obtain ⟨hxL, hxR⟩ := hbox x hx
  obtain ⟨hyL, hyR⟩ := hbox y hy
  rw [Int.natAbs_natCast, ← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, abs_lt]
  omega

/-- All hits on all sheets in a fixed `u`-row pull back to one nonzero
numerical residue of `s*v`, unless the row is empty. -/
theorem sheetRow_le_cap (W V : Finset ℤ) (u : ℤ) {h : ℤ} {q : ℕ}
    (hq : q.Prime) (hh : ¬ (q : ℤ) ∣ h) :
    ((W ×ˢ V).filter fun x => (q : ℤ) ∣ h + u * productValue x).card ≤ cap W V q :=
  shift_row_le (W ×ˢ V) productValue u hq hh ((cap_le_iff W V q _).mp le_rfl)

/-- Sum the rows, not the sheets. -/
theorem sheetHits_le (W U V : Finset ℤ) {h : ℤ} {q : ℕ} (hq : q.Prime) (hh : ¬ (q : ℤ) ∣ h) :
    (sheetHits W U V h q).card ≤ U.card * cap W V q := by
  calc
    _ = ∑ u ∈ U, ((W ×ˢ V).filter fun x => (q : ℤ) ∣ h + u * productValue x).card := by
      simp only [sheetHits, slots, card_filter, sum_product]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro v _
      simp [site, productValue, mul_assoc, mul_left_comm]
      rfl
    _ ≤ ∑ _u ∈ U, cap W V q := sum_le_sum fun u _ => sheetRow_le_cap W V u hq hh
    _ = _ := by simp

/-- The two possible vertex-row prices, with independent vertex banks. -/
def rowPrice (W U V : Finset ℤ) (q : ℕ) : ℕ :=
  min (U.card * cap W V q) (V.card * cap W U q)

theorem sheetHits_le_rowPrice (W U V : Finset ℤ) {h : ℤ} {q : ℕ}
    (hq : q.Prime) (hh : ¬ (q : ℤ) ∣ h) : (sheetHits W U V h q).card ≤ rowPrice W U V q := by
  refine le_min (sheetHits_le W U V hq hh) (le_trans ?_ (sheetHits_le W V U hq hh))
  apply card_le_card_of_injOn (fun x : ℤ × ℤ × ℤ => (x.1,x.2.2,x.2.1))
  · rintro ⟨s,u,v⟩ hx
    change (s,u,v) ∈ sheetHits W U V h q at hx
    change (s,v,u) ∈ sheetHits W V U h q
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    obtain ⟨hs, huv⟩ := mem_product.mp hx
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    exact mem_filter.mpr ⟨mk_mem_product hs (mk_mem_product hv hu), by
      simpa only [site, mul_right_comm] using hd⟩
  · intro x _ y _ he
    exact congrArg (fun z : ℤ × ℤ × ℤ => (z.1,z.2.2,z.2.1)) he

/-- Bought factors aligned at the literal origin. -/
def aligned (n : ℕ) (h : ℤ) : Finset ℕ := n.primeFactors.filter fun q => (q : ℤ) ∣ h

/-- Only these original factors are charged after aligned-axis erasure. -/
def nonaligned (n : ℕ) (h : ℤ) : Finset ℕ := n.primeFactors.filter fun q => ¬ (q : ℤ) ∣ h

/-- Keep elements of an axis having no aligned bought factor. -/
def keep (n : ℕ) (h : ℤ) (A : Finset ℤ) : Finset ℤ :=
  A.filter fun a => ∀ q ∈ aligned n h, ¬ (q : ℤ) ∣ a

theorem keep_eq_self_iff (n : ℕ) (h : ℤ) (A : Finset ℤ) :
    keep n h A = A ↔ ∀ a ∈ A, ∀ q ∈ aligned n h, ¬ (q : ℤ) ∣ a := filter_eq_self

/-- These are actual gcd-one tests against `n` on the original ordered slots. -/
def holes (W U V : Finset ℤ) (h : ℤ) (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (slots W U V).filter fun x => (site h x).natAbs.Coprime n

/-- Aligned-axis erasure is exact, including for a sheet coefficient sharing
an aligned bought prime. It is not a union estimate for the aligned primes. -/
theorem mem_keptSlots_iff (W U V : Finset ℤ) (h : ℤ) (n : ℕ) (x : ℤ × ℤ × ℤ) :
    x ∈ slots (keep n h W) (keep n h U) (keep n h V) ↔
      x ∈ slots W U V ∧ ∀ q ∈ aligned n h, ¬ (q : ℤ) ∣ site h x := by
  rcases x with ⟨s,u,v⟩
  have hit (q : ℕ) (hq : q ∈ aligned n h) := sheetHit_aligned
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1) (mem_filter.mp hq).2 s u v
  simp only [slots, mem_product, keep, mem_filter, site]
  constructor
  · rintro ⟨⟨hs, hsc⟩, ⟨hu, huc⟩, hv, hvc⟩
    refine ⟨⟨hs, hu, hv⟩, fun q hq hd => ?_⟩
    exact ((hit q hq).mp hd).elim (hsc q hq) (fun h' => h'.elim (huc q hq) (hvc q hq))
  · rintro ⟨⟨hs, hu, hv⟩, hc⟩
    exact ⟨⟨hs, fun q hq d => hc q hq ((hit q hq).mpr (.inl d))⟩,
      ⟨hu, fun q hq d => hc q hq ((hit q hq).mpr (.inr (.inl d)))⟩,
      hv, fun q hq d => hc q hq ((hit q hq).mpr (.inr (.inr d)))⟩

/-- Erasing axes neither loses nor creates a coprime slot. -/
theorem holes_eq_kept (W U V : Finset ℤ) (h : ℤ) (n : ℕ) :
    holes W U V h n = holes (keep n h W) (keep n h U) (keep n h V) h n := by
  ext x
  simp only [holes, mem_filter, mem_keptSlots_iff]
  refine ⟨fun ⟨hx, hc⟩ => ⟨⟨hx, ?_⟩, hc⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  intro q hq hd
  have hqn : q ∈ n.primeFactors := (mem_filter.mp hq).1
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, Nat.prime_of_mem_primeFactors hqn,
    Int.natCast_dvd.mp hd, Nat.dvd_of_mem_primeFactors hqn⟩ hc

/-- Union bound on an arbitrary slot type. A noncoprime test has a prime
witness in `n.primeFactors` since `n` is positive; after alignment erasure
this witness must be in `nonaligned n h`. No injectivity of `z` is needed. -/
private theorem charge {α : Type*} [DecidableEq α] (X : Finset α) (z : α → ℤ)
    (h : ℤ) {n : ℕ} (hn : 0 < n) (cost : ℕ → ℕ)
    (hc : ∀ x ∈ X, ∀ q ∈ aligned n h, ¬ (q : ℤ) ∣ z x)
    (hp : ∀ q ∈ nonaligned n h, (X.filter fun x => (q : ℤ) ∣ z x).card ≤ cost q) :
    X.card - (∑ q ∈ nonaligned n h, cost q) ≤ (X.filter fun x => (z x).natAbs.Coprime n).card := by
  let H (q : ℕ) := X.filter fun x => (q : ℤ) ∣ z x
  have sub : (X.filter fun x => ¬ (z x).natAbs.Coprime n) ⊆ (nonaligned n h).biUnion H := by
    intro x hx
    obtain ⟨hx, hb⟩ := mem_filter.mp hx
    obtain ⟨q, hq, hxq, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
    have hm := hq.mem_primeFactors hqn hn.ne'
    have hd := Int.natCast_dvd.mpr hxq
    have hh : ¬ (q : ℤ) ∣ h := fun ha => hc x hx q (mem_filter.mpr ⟨hm, ha⟩) hd
    exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hm, hh⟩, mem_filter.mpr ⟨hx, hd⟩⟩
  have hbad := ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum hp)
  have htotal := card_filter_add_card_filter_not (s := X) fun x => (z x).natAbs.Coprime n
  omega

/-- Unconditional finite price for the original `n`. Keep the exact product
of the three surviving axes; at each remaining original prime take the cheaper
of the two vertex-row bounds. Subtraction is in `ℕ` (zero if the bill is too large). -/
theorem original_hole_price (W U V : Finset ℤ) (h : ℤ) {n : ℕ} (hn : 0 < n) :
    let S := keep n h W
    let A := keep n h U
    let B := keep n h V
    S.card * (A.card * B.card) - (∑ q ∈ nonaligned n h, rowPrice S A B q) ≤
      (holes W U V h n).card := by
  let S := keep n h W
  let A := keep n h U
  let B := keep n h V
  have hc (x) (hx : x ∈ slots S A B) := ((mem_keptSlots_iff W U V h n x).mp hx).2
  have hp (q) (hq : q ∈ nonaligned n h) := sheetHits_le_rowPrice S A B
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1) (mem_filter.mp hq).2
  rw [holes_eq_kept W U V h n]
  simpa only [holes, slots, card_product, S, A, B] using charge (slots S A B) (site h) h hn (rowPrice S A B) hc hp

/-- An already clean bank of sheet coefficients `D` is retained in full;
only the two vertex banks need erasure. -/
theorem original_hole_price_clean_sheets (W U V : Finset ℤ) (h : ℤ) {n : ℕ} (hn : 0 < n)
    (hD : ∀ D ∈ W, ∀ q ∈ aligned n h, ¬ (q : ℤ) ∣ D) :
    let A := keep n h U
    let B := keep n h V
    W.card * (A.card * B.card) - (∑ q ∈ nonaligned n h, rowPrice W A B q) ≤
      (holes W U V h n).card := by
  simpa only [(keep_eq_self_iff n h W).mpr hD] using original_hole_price W U V h hn

/-- If the remaining sheet-vertex products are physically short and injective,
each remaining prime costs only `|A|`, regardless of the number of sheets. -/
theorem original_hole_price_short (W U V : Finset ℤ) (h : ℤ) {n : ℕ} (hn : 0 < n) {L R : ℤ}
    (hbox : ∀ x ∈ keep n h W ×ˢ keep n h V, L ≤ productValue x ∧ productValue x ≤ R)
    (hinj : Set.InjOn productValue (↑(keep n h W ×ˢ keep n h V) : Set (ℤ × ℤ)))
    (hdiam : ∀ q ∈ nonaligned n h, R - L < (q : ℤ)) :
    let S := keep n h W
    let A := keep n h U
    let B := keep n h V
    S.card * (A.card * B.card) - (nonaligned n h).card * A.card ≤ (holes W U V h n).card := by
  let S := keep n h W
  let A := keep n h U
  let B := keep n h V
  have hbill : (∑ q ∈ nonaligned n h, rowPrice S A B q) ≤ (nonaligned n h).card * A.card := calc
    _ ≤ ∑ _q ∈ nonaligned n h, A.card := by
      apply sum_le_sum
      intro q hq
      have hc := cap_le_one_of_short S B (hdiam q hq) hbox hinj
      calc
        rowPrice S A B q ≤ A.card * cap S B q := min_le_left ..
        _ ≤ A.card * 1 := Nat.mul_le_mul_left _ hc
        _ = _ := Nat.mul_one _
    _ = _ := by simp
  exact (Nat.sub_le_sub_left hbill _).trans (original_hole_price W U V h hn)

/-- A strict surplus gives a literal coprime site in the original banks. -/
theorem exists_coprime_slot_of_lt (W U V : Finset ℤ) (h : ℤ) {n : ℕ} (hn : 0 < n)
    (room : let S := keep n h W; let A := keep n h U; let B := keep n h V
            (∑ q ∈ nonaligned n h, rowPrice S A B q) < S.card * (A.card * B.card)) :
    ∃ s ∈ W, ∃ u ∈ U, ∃ v ∈ V, (h + s*u*v).natAbs.Coprime n := by
  obtain ⟨⟨s,u,v⟩, hx⟩ := card_pos.mp ((Nat.sub_pos_of_lt room).trans_le (original_hole_price W U V h hn))
  obtain ⟨hm, hc⟩ := mem_filter.mp hx
  obtain ⟨hs, huv⟩ := mem_product.mp hm
  obtain ⟨hu, hv⟩ := mem_product.mp huv
  exact ⟨s, hs, u, hu, v, hv, hc⟩

/-- Two-bank gcd-one slots, without taking an image of the product. -/
def pairHoles (U V : Finset ℤ) (h : ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  (U ×ˢ V).filter fun x => (h + x.1*x.2).natAbs.Coprime n

/-- For two banks one may charge the actual degree at `-h` at each prime. -/
theorem pair_degree_price (U V : Finset ℤ) (h : ℤ) {n : ℕ} (hn : 0 < n) :
    let A := keep n h U
    let B := keep n h V
    A.card * B.card - (∑ q ∈ nonaligned n h, productCount A B q (-(h : ZMod q))) ≤
      (pairHoles U V h n).card := by
  let A := keep n h U
  let B := keep n h V
  let z (x : ℤ × ℤ) := h + x.1*x.2
  have hc (x) (hx : x ∈ A ×ˢ B) (q) (hq : q ∈ aligned n h) : ¬ (q : ℤ) ∣ z x := by
    obtain ⟨hu, hv⟩ := mem_product.mp hx
    intro hd
    exact ((pairHit_aligned (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)
      (mem_filter.mp hq).2 x.1 x.2).mp hd).elim ((mem_filter.mp hu).2 q hq) ((mem_filter.mp hv).2 q hq)
  have hp (q : ℕ) (_ : q ∈ nonaligned n h) := (pairHits_card_eq_productCount A B h q).le
  have hsA : A ⊆ U := filter_subset _ U
  have hsB : B ⊆ V := filter_subset _ V
  refine le_trans ?_ (card_le_card (filter_subset_filter (fun x => (z x).natAbs.Coprime n)
    (product_subset_product hsA hsB)))
  simpa only [card_product] using charge (A ×ˢ B) z h hn (fun q => productCount A B q (-(h : ZMod q))) hc hp

/-- Pair version with a supplied bound `b q` on each nonzero vertex fibre. -/
theorem pair_hole_price (U V : Finset ℤ) (h : ℤ) {n : ℕ} (hn : 0 < n) (b : ℕ → ℕ)
    (hb : ∀ q ∈ nonaligned n h, ∀ r : ZMod q, r ≠ 0 → residueCount (keep n h V) q r ≤ b q) :
    let A := keep n h U
    let B := keep n h V
    A.card * B.card - (∑ q ∈ nonaligned n h, A.card * b q) ≤ (pairHoles U V h n).card := by
  refine (Nat.sub_le_sub_left (sum_le_sum ?_) _).trans (pair_degree_price U V h hn)
  intro q hq
  rw [← pairHits_card_eq_productCount]
  exact pairHits_le _ _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1) (mem_filter.mp hq).2 (hb q hq)

end Erdos970.Research.Sheet57
