import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Periodic

/-!
# Local native slot counts

A physical slot `[0,W)` has a low pad of radix `h`, a native digit of radix `p`,
and a coarse repeat index. Neither `h * p ∣ W` nor primality of `p` is required.
`T` is the **ordinary**, not modular, sum of the two slot values. The low-pad
borrow is computed from `T`; the outer carry is computed from the physical target `D`.

* `card_fiber` and `card_tagged_pads` give floor/ceiling estimates on the two scales.
* `digitCount_eq` gives the exact disjoint-fiber formula for the ordered antidiagonal;
  `digitCount_tagged_bounds` combines the two rounding estimates.
* `carryPairs_eq` handles underflow in the ordinary total, `true_carry_guard` identifies
  the physical carry, and `coarse_fiber_eq` handles an exceptional repeat exactly.
-/

namespace E66Slot

open Finset

/-- Natural-number form of the rounding estimate: between floor and ceiling,
so for positive period the error from the rational `length / period` is strictly less than one. -/
def Rounded (length period count : ℕ) : Prop :=
  length / period ≤ count ∧ count ≤ length ⌈/⌉ period

/-- The explicit one-unit error bound when division is taken in `ℕ`. -/
theorem Rounded.le_div_add_one {n q c : ℕ} (hc : Rounded n q c) (hq : 0 < q) : c ≤ n / q + 1 :=
  hc.2.trans ((ceilDiv_le_iff_le_mul hq).2 (Nat.lt_mul_div_succ n hq).le)

section Intervals

variable {q r : ℕ}

/-- A complete number of periods gives the exact count at *any* starting point. -/
theorem card_mod_blocks (a n : ℕ) (hr : r < q) :
    ((Ico a (a + n * q)).filter (fun v => v % q = r)).card = n := by
  have one (s : ℕ) : ((Ico s (s + q)).filter (fun v => v % q = r)).card = 1 := by
    rw [Nat.filter_Ico_card_eq_of_periodic s q _ (fun v => by simp),
      Nat.count_eq_card_filter_range]
    have hs : ((range q).filter (fun v => v % q = r)) = {r} := by
      ext v
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hv, he⟩; simpa [Nat.mod_eq_of_lt hv] using he
      · rintro rfl; exact ⟨hr, Nat.mod_eq_of_lt hr⟩
    simp [hs]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, ← Ico_union_Ico_eq_Ico (Nat.le_add_right a (n * q))
      (Nat.le_add_right (a + n * q) q), filter_union, card_union_of_disjoint, ih, one]
    exact (Ico_disjoint_Ico_consecutive ..).mono (filter_subset ..) (filter_subset ..)

/-- Sharp interval bound, including reversed/empty intervals and exact multiples. -/
theorem card_mod_Ico (a b : ℕ) (hr : r < q) :
    Rounded (b - a) q ((Ico a b).filter (fun v => v % q = r)).card := by
  have hq : 0 < q := Nat.zero_lt_of_lt hr
  by_cases hab : a ≤ b
  · have mono {j k : ℕ} (hjk : j ≤ k) :
        ((Ico a j).filter (fun v => v % q = r)).card ≤
        ((Ico a k).filter (fun v => v % q = r)).card :=
      card_le_card (filter_subset_filter _ (Ico_subset_Ico_right hjk))
    constructor
    · rw [← card_mod_blocks a ((b - a) / q) hr]
      apply mono
      have := Nat.div_mul_le_self (b - a) q
      omega
    · rw [← card_mod_blocks a ((b - a) ⌈/⌉ q) hr]
      apply mono
      have hl := (ceilDiv_le_iff_le_mul hq).1 (le_refl ((b - a) ⌈/⌉ q))
      rw [Nat.mul_comm] at hl
      omega
  · simp [Rounded, Ico_eq_empty_of_le (by omega : b ≤ a), Nat.sub_eq_zero_of_le (by omega : b ≤ a)]

end Intervals

/-- Possible first summands, in half-open form to avoid any nonempty-slot convention. -/
def sources (W T : ℕ) : Finset ℕ := Ico (T + 1 - W) (min W (T + 1))

@[simp] theorem mem_sources {W T v : ℕ} :
    v ∈ sources W T ↔ v < W ∧ T - v < W ∧ v ≤ T := by
  simp only [sources, mem_Ico, lt_min_iff]; omega

@[simp] theorem card_sources (W T : ℕ) :
    (sources W T).card = min W (T + 1) - (T + 1 - W) := Nat.card_Ico ..

private def graphMap (T : ℕ) : ℕ ↪ ℕ × ℕ :=
  ⟨fun v => (v, T - v), fun _ _ h => congrArg Prod.fst h⟩

/-- Ordered slot antidiagonal, enumerated without duplicates by its first projection. -/
def pairs (W T : ℕ) : Finset (ℕ × ℕ) := (sources W T).map (graphMap T)

@[simp] theorem mem_pairs {W T v w : ℕ} :
    (v, w) ∈ pairs W T ↔ v < W ∧ w < W ∧ v + w = T := by
  rw [pairs, mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    change (a, T - a) = (v, w) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hv, hw, hT⟩ := mem_sources.mp ha
    exact ⟨hv, hw, by omega⟩
  · rintro ⟨hv, hw, rfl⟩
    refine ⟨v, mem_sources.mpr (by simp [hv, hw]), ?_⟩
    change (v, v + w - v) = (v, w); simp

theorem pairs_eq_filter_antidiagonal (W T : ℕ) : pairs W T =
    (antidiagonal T).filter (fun z => z.1 < W ∧ z.2 < W) := by
  ext ⟨v, w⟩
  simp only [mem_pairs, mem_filter, mem_antidiagonal]; tauto

@[simp] theorem card_pairs (W T : ℕ) : (pairs W T).card = (sources W T).card := card_map _

theorem card_filter_pairs (W T : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((pairs W T).filter P).card = ((sources W T).filter (fun v => P (v, T - v))).card := by
  rw [pairs, filter_map, card_map]; rfl

def pad (h v : ℕ) := v % h
def data (h p v : ℕ) := v / h % p
def coarse (h p v : ℕ) := v / (h * p)

section Digits

variable {W T h p u x v w : ℕ}

/-- A native pad/digit fiber is one ordinary arithmetic progression. -/
theorem pad_data_iff (hu : u < h) :
    pad h v = u ∧ data h p v = x ↔ v % (h * p) = u + h * x := by
  constructor
  · rintro ⟨hu', hx'⟩; simp only [Nat.mod_mul, ← hu', ← hx', pad, data]
  · intro hv
    constructor
    · rw [pad, ← Nat.mod_mul_right_mod v h p, hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
    · rw [data, ← Nat.mod_mul_right_div_self v h p, hv,
        Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hu), Nat.div_eq_of_lt hu, Nat.zero_add]

private theorem residue_lt (hu : u < h) (hx : x < p) : u + h * x < h * p := calc
  _ < h + h * x := Nat.add_lt_add_right hu _
  _ = h * (x + 1) := by rw [Nat.mul_succ, Nat.add_comm]
  _ ≤ h * p := Nat.mul_le_mul_left _ hx

theorem pad_data_iff_modEq (hu : u < h) (hx : x < p) :
    pad h v = u ∧ data h p v = x ↔ v ≡ u + h * x [MOD h * p] := by
  rw [Nat.ModEq, Nat.mod_eq_of_lt (residue_lt hu hx), pad_data_iff hu]

/-- Sources with fixed native pad and data. -/
def fiber (W T h p u x : ℕ) := (sources W T).filter (fun v => pad h v = u ∧ data h p v = x)

/-- Local smoothing, with no uncounted end block. -/
theorem card_fiber (hu : u < h) (hx : x < p) :
    Rounded (sources W T).card (h * p) (fiber W T h p u x).card := by
  simpa only [fiber, sources, Nat.card_Ico, pad_data_iff hu] using
    card_mod_Ico (T + 1 - W) (min W (T + 1)) (residue_lt hu hx)

/-- `1` iff subtracting the source pad from the target pad borrows a unit. -/
def borrow (h T u : ℕ) := if T % h < u then 1 else 0

/-- Canonical residue of `T-u` modulo `q`, even when `T < u`. -/
def reflectDigit (q T u : ℕ) := (T % q + q - u % q) % q

theorem reflectDigit_add (hq : 0 < h) (T u : ℕ) :
    reflectDigit h T u + u ≡ T [MOD h] := by
  have hle : u % h ≤ T % h + h := by have := Nat.mod_lt u hq; omega
  calc
    _ ≡ (T % h + h - u % h) + u % h [MOD h] := (Nat.mod_modEq ..).add (Nat.mod_modEq ..).symm
    _ = T % h + h := Nat.sub_add_cancel hle
    _ ≡ T [MOD h] := by simp [Nat.ModEq]

theorem reflectDigit_lt {q : ℕ} (hq : 0 < q) (T u : ℕ) : reflectDigit q T u < q := Nat.mod_lt _ hq

theorem mod_eq_reflectDigit_iff {q : ℕ} (hq : 0 < q) :
    v % q = reflectDigit q T u ↔ v + u ≡ T [MOD q] := by
  have he := reflectDigit_add hq T u
  have hr := reflectDigit_lt hq T u
  constructor
  · intro hv
    have hv' : v ≡ reflectDigit q T u [MOD q] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hr] using hv
    exact (hv'.add_right u).trans he
  · intro hv
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using Nat.ModEq.add_right_cancel' u (hv.trans he.symm)

/-- The partner pad depends only on `T` and the source pad. -/
theorem partner_pad (hh : 0 < h) (hs : v + w = T) :
    pad h w = reflectDigit h T (pad h v) := by
  have hv : pad h v ≡ v [MOD h] := Nat.mod_modEq ..
  have hs' : w + v ≡ T [MOD h] := by rw [Nat.add_comm, hs]
  have he := (reflectDigit_add hh T (pad h v)).trans hs'.symm
  have hw := ((Nat.ModEq.add_right_cancel hv he).symm : w ≡ reflectDigit h T (pad h v) [MOD h])
  simpa [Nat.ModEq, pad, reflectDigit] using hw

/-- Exact identity *before* reduction modulo `p`. This is also the proof that
natural subtraction in `partner_data` below never underflows on a genuine pair. -/
theorem quotient_balance (hh : 0 < h) (hs : v + w = T) :
    v / h + w / h + borrow h T (pad h v) = T / h := by
  subst T
  by_cases hc : h ≤ v % h + w % h
  · have ht := Nat.add_mod_add_of_le_add_mod hc
    have hw := Nat.mod_lt w hh
    have hv : (v + w) % h < v % h := by omega
    rw [borrow, pad, if_pos hv, Nat.add_div_eq_of_le_mod_add_mod hc hh]
  · have hl := Nat.lt_of_not_ge hc
    have ht := Nat.add_mod_of_add_mod_lt hl
    have hv : ¬ (v + w) % h < v % h := by omega
    rw [borrow, pad, if_neg hv, Nat.add_zero, Nat.add_div_eq_of_add_mod_lt hl]

private theorem partner_congr (hh : 0 < h) (hs : v + w = T) :
    w / h + (data h p v + borrow h T (pad h v)) ≡ T / h [MOD p] := calc
  _ ≡ w / h + (v / h + borrow h T (pad h v)) [MOD p] :=
    ((Nat.mod_modEq (v / h) p).add_right _).add_left _
  _ = T / h := by rw [Nat.add_left_comm, ← Nat.add_assoc, quotient_balance hh hs]

/-- Canonical modular partner data, with no truncated subtraction. -/
theorem partner_data_reflect (hh : 0 < h) (hp : 0 < p) (hs : v + w = T) :
    data h p w = reflectDigit p (T / h) (data h p v + borrow h T (pad h v)) :=
  (mod_eq_reflectDigit_iff hp).2 (partner_congr hh hs)

/-- On a genuine pair the unreduced quotient can also be subtracted in `ℕ`. -/
theorem partner_data (hh : 0 < h) (hs : v + w = T) :
    data h p w = (T / h - data h p v - borrow h T (pad h v)) % p := by
  have hb := quotient_balance hh hs
  have hx : data h p v ≤ v / h := Nat.mod_le ..
  have hw : 0 ≤ w / h := Nat.zero_le _
  have he : T / h - data h p v - borrow h T (pad h v) + (data h p v + borrow h T (pad h v)) =
      T / h := by omega
  have hr : T / h - data h p v - borrow h T (pad h v) + (data h p v + borrow h T (pad h v)) ≡
      T / h [MOD p] := by rw [he]
  exact Nat.ModEq.add_right_cancel' _ ((partner_congr hh hs).trans hr.symm)

end Digits

section Pads

variable {h T m m' i k u v w : ℕ}

/-- Pad interval for a prescribed borrow (`false` includes the tie). -/
def pads (h T : ℕ) (e : Bool) : Finset ℕ :=
  if e then Ico (T % h + 1) h else Ico 0 (T % h + 1)

/-- Number of pad choices before imposing tags. -/
def nu (h T : ℕ) (e : Bool) := if e then h - 1 - T % h else T % h + 1

@[simp] theorem mem_pads (hh : 0 < h) (e : Bool) :
    u ∈ pads h T e ↔ u < h ∧ borrow h T u = e.toNat := by
  have := Nat.mod_lt T hh
  cases e <;> by_cases hb : T % h < u <;> simp [pads, borrow, hb]
  all_goals omega

@[simp] theorem card_pads (h T : ℕ) (e : Bool) : (pads h T e).card = nu h T e := by
  cases e <;> simp [pads, nu]
  omega

theorem nu_partition (hh : 0 < h) : nu h T false + nu h T true = h := by
  have := Nat.mod_lt T hh
  simp [nu]; omega

/-- If the tie is removed as an exceptional pad, the lower interval has length `T % h`. -/
theorem pads_erase_tie (h T : ℕ) : (pads h T false).erase (T % h) = Ico 0 (T % h) := by
  ext u; simp [pads]; omega

/-- Tagging a slot modulo a divisor of `h` really only tags its pad. -/
theorem pad_tag (hm : m ∣ h) (v : ℕ) : pad h v % m = v % m := Nat.mod_mod_of_dvd v hm

/-- Transfer a partner tag to the unique corresponding residue of the source. -/
theorem partner_tag_iff (hh : 0 < h) (hm : m ∣ h) (hk : k < m) :
    reflectDigit h T u % m = k ↔ u % m = reflectDigit m T k := by
  rw [mod_eq_reflectDigit_iff (Nat.zero_lt_of_lt hk)]
  have hs : u + reflectDigit h T u ≡ T [MOD m] := by
    rw [Nat.add_comm]; exact (reflectDigit_add hh T u).of_dvd hm
  constructor
  · intro he
    have hk' : k ≡ reflectDigit h T u [MOD m] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hk] using he.symm
    exact (hk'.add_left u).trans hs
  · intro he
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hk] using Nat.ModEq.add_left_cancel' u (hs.trans he.symm)

/-- Keep pad choices for source tag `i mod m` and **partner** tag `k mod m'`. -/
def taggedPads (h T m m' i k : ℕ) (U : Finset ℕ) :=
  U.filter (fun u => u % m = i ∧ reflectDigit h T u % m' = k)

theorem pair_tags (hh : 0 < h) (hm : m ∣ h) (hm' : m' ∣ h) (hs : v + w = T) (U : Finset ℕ) :
    pad h v ∈ taggedPads h T m m' i k U ↔ pad h v ∈ U ∧ v % m = i ∧ w % m' = k := by
  simp only [taggedPads, mem_filter, ← partner_pad hh hs, pad_tag hm, pad_tag hm']

/-- Nonempty tag fibers require `i+k ≡ T` at the smaller modulus. Once this is
satisfied, the two endpoint tests specify a single residue at the larger modulus. -/
theorem mem_taggedPads_iff (hh : 0 < h) (hd : m ∣ m') (hd' : m' ∣ h)
    (hi : i < m) (hk : k < m') (U : Finset ℕ) :
    u ∈ taggedPads h T m m' i k U ↔
      u ∈ U ∧ i + k ≡ T [MOD m] ∧ u % m' = reflectDigit m' T k := by
  simp only [taggedPads, mem_filter, partner_tag_iff hh hd' hk, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₁' : i ≡ u [MOD m] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hi] using h₁.symm
    exact ⟨(h₁'.add_right k).trans (((mod_eq_reflectDigit_iff (Nat.zero_lt_of_lt hk)).mp h₂).of_dvd hd), h₂⟩
  · rintro ⟨h₁, h₂⟩
    have hu := ((mod_eq_reflectDigit_iff (Nat.zero_lt_of_lt hk)).mp h₂).of_dvd hd
    refine ⟨?_, h₂⟩
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hi] using Nat.ModEq.add_right_cancel' k (hu.trans h₁.symm)

/-- Sharp per-compatible-tag bound on *any* pad interval (hence also the strict lower interval). -/
theorem card_tagged_Ico (hh : 0 < h) (hd : m ∣ m') (hd' : m' ∣ h) (hi : i < m) (hk : k < m')
    (hc : i + k ≡ T [MOD m]) (a b : ℕ) :
    Rounded (b - a) (max m m') (taggedPads h T m m' i k (Ico a b)).card := by
  have hs : taggedPads h T m m' i k (Ico a b) =
      (Ico a b).filter (fun u => u % m' = reflectDigit m' T k) := by
    ext u; simp only [mem_taggedPads_iff hh hd hd' hi hk, hc, true_and, mem_filter]
  rw [hs, max_eq_right (Nat.le_of_dvd (Nat.zero_lt_of_lt hk) hd)]
  exact card_mod_Ico a b (reflectDigit_lt (Nat.zero_lt_of_lt hk) T k)

theorem card_tagged_pads (hh : 0 < h) (hd : m ∣ m') (hd' : m' ∣ h) (hi : i < m) (hk : k < m')
    (hc : i + k ≡ T [MOD m]) (e : Bool) :
    Rounded (nu h T e) (max m m') (taggedPads h T m m' i k (pads h T e)).card := by
  cases e
  · simpa [pads, nu] using card_tagged_Ico hh hd hd' hi hk hc 0 (T % h + 1)
  · simpa [pads, nu, Nat.sub_sub, Nat.add_comm] using card_tagged_Ico hh hd hd' hi hk hc (T % h + 1) h

theorem taggedPads_eq_empty (hh : 0 < h) (hd : m ∣ m') (hd' : m' ∣ h) (hi : i < m)
    (hk : k < m') (hc : ¬ i + k ≡ T [MOD m]) (U : Finset ℕ) :
    taggedPads h T m m' i k U = ∅ := by
  ext u; simp only [mem_taggedPads_iff hh hd hd' hi hk, hc, false_and, and_false, notMem_empty]

end Pads

section Weights

variable {W T h p x y : ℕ} {U : Finset ℕ} {e : Bool}

/-- The modular native target, meaningful even for candidate digits with empty physical fibers. -/
def digitTarget (h p T : ℕ) (e : Bool) (x : ℕ) := reflectDigit p (T / h) (x + e.toNat)

theorem digitTarget_spec (hy : y < p) :
    digitTarget h p T e x = y ↔ x + y + e.toNat ≡ T / h [MOD p] := calc
  _ ↔ y % p = reflectDigit p (T / h) (x + e.toNat) := by rw [Nat.mod_eq_of_lt hy, digitTarget, eq_comm]
  _ ↔ y + (x + e.toNat) ≡ T / h [MOD p] := mod_eq_reflectDigit_iff (Nat.zero_lt_of_lt hy)
  _ ↔ _ := by rw [Nat.add_left_comm y, ← Nat.add_assoc]

/-- Ordered-pair antidiagonal count with specified native data on *both* endpoints
and an allowed set of source pads. `U` can already incorporate the two tag tests. -/
def digitCount (W T h p : ℕ) (U : Finset ℕ) (x y : ℕ) :=
  ((pairs W T).filter (fun z => pad h z.1 ∈ U ∧ data h p z.1 = x ∧ data h p z.2 = y)).card

/-- On a single borrow branch the partner digit is forced. On the correct digit
this is an exact sum of disjoint pad fibers; on every other digit the count is zero. -/
theorem digitCount_eq (hh : 0 < h) (hp : 0 < p) (hU : U ⊆ pads h T e) :
    digitCount W T h p U x y = if digitTarget h p T e x = y then
      ∑ u ∈ U, (fiber W T h p u x).card else 0 := by
  let S := (sources W T).filter fun v => pad h v ∈ U ∧ data h p v = x
  have hd {v : ℕ} (hv : v ∈ S) : data h p (T - v) = digitTarget h p T e x := by
    obtain ⟨hsrc, hu, hx⟩ := mem_filter.mp hv
    have hT := (mem_sources.mp hsrc).2.2
    rw [digitTarget, partner_data_reflect hh hp (by omega : v + (T - v) = T), hx, ((mem_pads hh e).mp (hU hu)).2]
  rw [digitCount, card_filter_pairs]
  by_cases hy : digitTarget h p T e x = y
  · rw [if_pos hy]
    have eqS : ((sources W T).filter (fun v => pad h v ∈ U ∧ data h p v = x ∧ data h p (T - v) = y)) = S := by
      ext v
      constructor
      · rintro hv
        obtain ⟨hs, hu, hx, _⟩ := mem_filter.mp hv; exact mem_filter.mpr ⟨hs, hu, hx⟩
      · intro hv
        obtain ⟨hs, hu, hx⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨hs, hu, hx, (hd hv).trans hy⟩
    rw [eqS, card_eq_sum_card_fiberwise (f := pad h) (t := U) (fun a ha => (mem_filter.mp ha).2.1)]
    apply sum_congr rfl; intro u hu
    congr 1
    ext v
    simp only [S, fiber, mem_filter]
    constructor
    · rintro ⟨⟨hs, _, hx⟩, he⟩; exact ⟨hs, he, hx⟩
    · rintro ⟨hs, he, hx⟩; exact ⟨⟨hs, he ▸ hu, hx⟩, he⟩
  · rw [if_neg hy, card_eq_zero, eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hs, hu, hx, hy'⟩ := mem_filter.mp hv
    exact hy ((hd (mem_filter.mpr ⟨hs, hu, hx⟩ : v ∈ S)).symm.trans hy')

/-- Summed smoothing bound: absolute rounding loss at most one per allowed pad,
not per physical repeat or per native data value. -/
theorem digitCount_bounds (hh : 0 < h) (hx : x < p) (hU : U ⊆ pads h T e)
    (hy : digitTarget h p T e x = y) :
    U.card * ((sources W T).card / (h * p)) ≤ digitCount W T h p U x y ∧
    digitCount W T h p U x y ≤ U.card * ((sources W T).card ⌈/⌉ (h * p)) := by
  rw [digitCount_eq hh (Nat.zero_lt_of_lt hx) hU, if_pos hy]
  have hr (u) (hu : u ∈ U) := card_fiber (W := W) (T := T) ((mem_pads hh e).mp (hU hu)).1 hx
  constructor
  · simpa using card_nsmul_le_sum U _ _ (fun u hu => (hr u hu).1)
  · simpa using sum_le_card_nsmul U _ _ (fun u hu => (hr u hu).2)

/-- The two local rounding estimates combined, in the units of actual ordered pairs. -/
theorem digitCount_tagged_bounds {m m' i k : ℕ} (hh : 0 < h) (hx : x < p) (hd : m ∣ m')
    (hd' : m' ∣ h) (hi : i < m) (hk : k < m') (hc : i + k ≡ T [MOD m])
    (hy : digitTarget h p T e x = y) :
    let U := taggedPads h T m m' i k (pads h T e)
    (nu h T e / max m m') * ((sources W T).card / (h * p)) ≤ digitCount W T h p U x y ∧
    digitCount W T h p U x y ≤ (nu h T e ⌈/⌉ max m m') * ((sources W T).card ⌈/⌉ (h * p)) := by
  have htag := card_tagged_pads hh hd hd' hi hk hc e
  have hU : taggedPads h T m m' i k (pads h T e) ⊆ pads h T e := filter_subset ..
  have hw := digitCount_bounds (W := W) hh hx hU hy
  exact ⟨(Nat.mul_le_mul_right _ htag.1).trans hw.1, hw.2.trans (Nat.mul_le_mul_right _ htag.2)⟩

end Weights

section Carries

variable {W D cout cin v w h p : ℕ}

/-- Ordinary total after fixing outer carries. Only use it for an antidiagonal when
`cin ≤ D + W * cout`; see `carryPairs_eq` for the impossible underflow case. -/
def slotTotal (W D cout cin : ℕ) := D + W * cout - cin

/-- Physical pairs at target `D`, with specified outgoing and incoming carries. -/
def carryPairs (W D cout cin : ℕ) :=
  ((range W) ×ˢ (range W)).filter (fun z => z.1 + z.2 + cin = D + W * cout)

theorem carryPairs_eq (W D cout cin : ℕ) : carryPairs W D cout cin =
    if cin ≤ D + W * cout then pairs W (slotTotal W D cout cin) else ∅ := by
  by_cases hc : cin ≤ D + W * cout
  · rw [if_pos hc]; ext ⟨v, w⟩
    simp only [carryPairs, mem_filter, mem_product, mem_range, mem_pairs, slotTotal]; omega
  · rw [if_neg hc]; apply filter_eq_empty_iff.mpr
    intro z _ he; change z.1 + z.2 + cin = D + W * cout at he; omega

/-- Summing over the two outgoing carries recovers one full physical slot. -/
theorem card_carryPairs_sum (hD : D < W) (hin : cin ≤ 1) :
    (carryPairs W D 0 cin).card + (carryPairs W D 1 cin).card = W := by
  have h₁ : cin ≤ D + W := by omega
  simp only [carryPairs_eq, Nat.mul_zero, Nat.add_zero, Nat.mul_one, if_pos h₁, card_pairs,
    card_sources, slotTotal]
  split <;> simp only [card_pairs, card_sources, card_empty] <;> omega

/-- Test for a carry using just one endpoint and the incoming bit. -/
def outBit (D v cin : ℕ) := if D < v + cin then 1 else 0

theorem carry_of_balance (hv : v < W) (hw : w < W) (hin : cin ≤ 1)
    (hs : v + w + cin = D + W * cout) : cout = outBit D v cin := by
  have hbit : cout ≤ 1 := by
    by_contra! hn
    have hm := Nat.mul_le_mul_left W (by omega : 2 ≤ cout)
    rw [Nat.mul_two] at hm; omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbit with rfl | rfl
  · simp at hs; simp [outBit, show ¬ D < v + cin by omega]
  · simp at hs; simp [outBit, show D < v + cin by omega]

/-- In particular `outBit` equals the Euclidean quotient in actual radix-`W` addition. -/
theorem true_carry (hv : v < W) (hw : w < W) (hin : cin ≤ 1) (hD : (v + w + cin) % W = D) :
    (v + w + cin) / W = outBit D v cin := by
  apply carry_of_balance hv hw hin
  rw [← hD, Nat.mod_add_div]

/-- Unequal coarse blocks determine the carry even without the incoming bit,
the source data, the pad, or the other endpoint. -/
theorem outBit_of_coarse_ne (hin : cin ≤ 1) (hne : coarse h p v ≠ coarse h p D) :
    outBit D v cin = if coarse h p D < coarse h p v then 1 else 0 := by
  have mono : Monotone (coarse h p) := fun _ _ hle => Nat.div_le_div_right hle
  by_cases hc : coarse h p D < coarse h p v
  · have hl : D < v := lt_of_not_ge (fun hle => hc.not_ge (mono hle))
    simp [outBit, hc, show D < v + cin by omega]
  · have hl : v < D := lt_of_not_ge (fun hle => hne ((le_of_not_gt hc).antisymm (mono hle)))
    simp [outBit, hc, show ¬ D < v + cin by omega]

theorem true_carry_guard (hv : v < W) (hw : w < W) (hin : cin ≤ 1) (hD : (v + w + cin) % W = D)
    (hne : coarse h p v ≠ coarse h p D) :
    (v + w + cin) / W = if coarse h p D < coarse h p v then 1 else 0 :=
  (true_carry hv hw hin hD).trans (outBit_of_coarse_ne hin hne)

end Carries

section Keys

variable {h p W T D cout cin v w r u x : ℕ}

/-- Stored local key, in the order `(coarse, pad, data)`. -/
def key (h p v : ℕ) := (coarse h p v, pad h v, data h p v)

/-- Reconstruct a physical value from a stored key. -/
def pack (h p r u x : ℕ) := u + h * x + (h * p) * r

@[simp] theorem pack_digits (h p v : ℕ) : pack h p (coarse h p v) (pad h v) (data h p v) = v := by
  rw [pack, pad, data, coarse, ← Nat.mod_mul, Nat.mod_add_div]

theorem key_injective (h p : ℕ) : Function.Injective (key h p) := by
  intro v w he
  simpa only [key, pack_digits] using congrArg (fun z : ℕ × ℕ × ℕ => pack h p z.1 z.2.1 z.2.2) he

@[simp] theorem key_pack (hu : u < h) (hx : x < p) (r : ℕ) :
    key h p (pack h p r u x) = (r, u, x) := by
  have hq := Nat.mul_pos (Nat.zero_lt_of_lt hu) (Nat.zero_lt_of_lt hx)
  have hr := residue_lt hu hx
  obtain ⟨hp, hd⟩ := (pad_data_iff (v := pack h p r u x) hu).2 (by
    rw [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr])
  have hc : coarse h p (pack h p r u x) = r := by
    rw [coarse, pack, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr, Nat.zero_add]
  simp only [key, hc, hp, hd]

/-- With carries fixed, a key of either endpoint reconstructs the *other physical value*,
not just its data modulo `p`. -/
theorem partner_of_key (hs : v + w + cin = D + W * cout) (hk : key h p v = (r, u, x)) :
    w = slotTotal W D cout cin - pack h p r u x := by
  have hv := congrArg (fun z : ℕ × ℕ × ℕ => pack h p z.1 z.2.1 z.2.2) hk
  change pack h p (coarse h p v) (pad h v) (data h p v) = pack h p r u x at hv
  rw [pack_digits] at hv
  dsimp [slotTotal]; omega

/-- Fixing the bad coarse block (or any block) in a native fiber leaves **zero or one**,
with the exact endpoint/truncation test for which case occurs. -/
theorem coarse_fiber_eq (hu : u < h) (hx : x < p) (r : ℕ) :
    (fiber W T h p u x).filter (fun v => coarse h p v = r) =
      if pack h p r u x ∈ sources W T then {pack h p r u x} else ∅ := by
  rw [← filter_eq', fiber, filter_filter]
  apply filter_congr; intro v _
  have hk := key_pack hu hx r
  constructor
  · rintro ⟨⟨h₁, h₂⟩,h₃⟩
    apply key_injective h p
    rw [hk]; simp only [key, h₁, h₂, h₃]
  · rintro rfl
    simp only [key, Prod.mk.injEq] at hk
    exact ⟨⟨hk.2.1, hk.2.2⟩, hk.1⟩

/-- Even if native data is ignored, the slice by coarse index is an explicit clipped block. -/
theorem coarse_slice (hq : 0 < h * p) (W T r : ℕ) :
    (sources W T).filter (fun v => coarse h p v = r) =
      Ico (max (T + 1 - W) (r * (h * p))) (min (min W (T + 1)) ((r + 1) * (h * p))) := by
  ext v
  rw [mem_filter]
  simp only [sources, mem_Ico, coarse, max_le_iff, lt_min_iff,
    ← Nat.le_div_iff_mul_le hq, ← Nat.div_lt_iff_lt_mul hq]; omega

/-- In particular, excluding the target's entire coarse block costs at most `h*p` raw sources. -/
theorem card_coarse_slice_le (hq : 0 < h * p) (W T r : ℕ) :
    ((sources W T).filter (fun v => coarse h p v = r)).card ≤ min (sources W T).card (h * p) := by
  refine le_min (card_filter_le ..) ?_
  rw [coarse_slice hq]
  calc
    _ ≤ (Ico (r * (h * p)) ((r + 1) * (h * p))).card :=
      card_le_card (Ico_subset_Ico (le_max_right ..) (min_le_right ..))
    _ = h * p := by simp [Nat.succ_mul]

/-- With native data and coarse block fixed, there is at most one source per allowed pad. -/
theorem card_coarse_data_le_pads (W T h p r x : ℕ) (U : Finset ℕ) :
    ((sources W T).filter (fun v => pad h v ∈ U ∧ data h p v = x ∧ coarse h p v = r)).card ≤ U.card := by
  apply card_le_card_of_injOn (pad h) (fun _ hv => (mem_filter.mp hv).2.1)
  intro v hv w hw he
  obtain ⟨_, _, h₁, h₂⟩ := mem_filter.mp hv
  obtain ⟨_, _, h₃, h₄⟩ := mem_filter.mp hw
  exact key_injective h p (by simp only [key, he, h₁, h₂, h₃, h₄])

/-- Exceptional repeat estimate on actual digit pairs; specialize `r = coarse h p D`.
This bound has no multiplicative repeat-count factor. -/
theorem digitCount_coarse_le (W T h p r x y : ℕ) (U : Finset ℕ) :
    ((pairs W T).filter (fun z => pad h z.1 ∈ U ∧ data h p z.1 = x ∧ data h p z.2 = y ∧
      coarse h p z.1 = r)).card ≤ U.card := by
  rw [card_filter_pairs]
  refine (card_le_card ?_).trans (card_coarse_data_le_pads W T h p r x U)
  intro v hv
  obtain ⟨hs, hu, hx, _, hr⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hs, hu, hx, hr⟩

/-- Fixing just one pad, with no condition on the data, costs one residue modulo `h`. -/
theorem card_fixed_pad (hu : u < h) :
    Rounded (sources W T).card h ((sources W T).filter (fun v => pad h v = u)).card := by
  rw [card_sources]; exact card_mod_Ico (T + 1 - W) (min W (T + 1)) hu

/-- On the digit antidiagonal, prescribing one pad replaces the pad factor by `1`. -/
theorem digitCount_singleton_le (hu : u < h) (hx : x < p) (y : ℕ) :
    digitCount W T h p {u} x y ≤ (sources W T).card ⌈/⌉ (h * p) := by
  rw [digitCount, card_filter_pairs]
  refine (card_le_card (t := fiber W T h p u x) ?_).trans (card_fiber hu hx).2
  intro v hv
  obtain ⟨hs, hu', hx', _⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hs, mem_singleton.mp hu', hx'⟩

end Keys

/-! ### Regression checks (kernel reduction or application of the public API) -/

-- An unaligned interval of length 33 and native period 24 realizes both roundings.
example : fiber 37 40 8 3 1 0 = {25} ∧ fiber 37 40 8 3 4 0 = {4, 28} := by decide

-- Borrowing pads, distinct endpoint tag moduli: the opposite tags pick pads 3 and 7.
example : taggedPads 8 40 2 4 1 1 (pads 8 40 true) = {3, 7} ∧
    digitCount 37 40 8 3 {3, 7} 0 1 = 3 ∧ digitCount 37 40 8 3 {3, 7} 0 2 = 0 := by decide

-- The borrow at a tie is zero. A candidate modular target wraps rather than truncating.
example : borrow 8 40 0 = 0 ∧ digitTarget 8 3 0 true 1 = 1 := by decide

-- Invalid ordinary total: truncating `0 - 1` to zero must not add a spurious pair.
example : carryPairs 37 0 0 1 = ∅ := by rw [carryPairs_eq]; decide

example {v w cin : ℕ} (hv : v < 37) (hw : w < 37) (hin : cin ≤ 1)
    (hD : (v + w + cin) % 37 = 3) (hc : coarse 8 3 v = 1) : (v + w + cin) / 37 = 1 := by
  have h₀ : coarse 8 3 3 = 0 := rfl
  rw [true_carry_guard hv hw hin hD (by rw [hc, h₀]; decide), hc, h₀]; decide

end E66Slot
