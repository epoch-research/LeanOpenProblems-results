import Submission.E66NearRow

/-!
# Metadata determined by a single endpoint's key

All readings refer to the literal `E66Layout.SitePlan` observation. We use the
`E66NearRow` carry across bit `j`: `(a % 2^j + b % 2^j) / 2^j`, with no guess
at any boundary. The conclusions concern two decompositions of the **same**
target; only the first endpoints' keys are compared. No independence of slots,
extra observations, shifts, or colors is assumed.
-/

namespace E66NearMeta
open E66Layout E66NearRow Finset

variable {P : SitePlan} {s t a b c d n : ℕ} {u : Slot}

/-- Exact reads in the `extra` component, addressed by the injective slot ID.
The two observation eras need not have been identified in advance. -/
theorem extra_of_keyAt_eq (hk : P.keyAt s a = P.keyAt t c) (hu : u ∈ P.extra s) :
    u.value a = u.value c := by
  have h := congrArg (fun o : Observation ↦ o.2.2.2.2.2) ((P.keyAt_eq_iff ..).mp hk)
  change (P.extra s).image (fun v ↦ (v.id, v.value a)) =
    (P.extra t).image (fun v ↦ (v.id, v.value c)) at h
  have hm := mem_image_of_mem (fun v : Slot ↦ (v.id, v.value a)) hu
  rw [h] at hm
  obtain ⟨v, _, he⟩ := mem_image.mp hm
  have hv : v = u := Slot.id_injective (congrArg Prod.fst he)
  subst v
  exact (congrArg Prod.snd he).symm

/-- Readouts, indexed by the *actual* slots/links/extra at `s`. -/
structure Readouts (P : SitePlan) (s t a c : ℕ) : Prop where
  era : s = t
  idx : P.idx s a = P.idx t c
  tag : P.tag s a = P.tag t c
  pad : ∀ u ∈ (P.layout s).slots, P.pad u a = P.pad u c
  rep : ∀ u ∈ (P.layout s).slots, P.rep u a = P.rep u c
  color : ∀ e ∈ (P.layout s).links,
    P.color e (P.tag s a) (P.dat e.xs a) = P.color e (P.tag t c) (P.dat e.xs c)
  extra : ∀ u ∈ P.extra s, u.value a = u.value c

theorem readouts_of_keyAt_eq (hk : P.keyAt s a = P.keyAt t c) : Readouts P s t a c := by
  obtain ⟨hs, hj, hi⟩ := SitePlan.keyAt_info hk
  exact ⟨hs, hj, hi, fun _ hu ↦ congrArg Prod.fst (wrap_of_keyAt_eq hk hu),
    fun _ hu ↦ congrArg Prod.snd (wrap_of_keyAt_eq hk hu),
    fun _ he ↦ color_of_keyAt_eq hk he, fun _ hu ↦ extra_of_keyAt_eq hk hu⟩

/-- Every physical bit of `u` occurs in at least one of the exact raw reads.
The reads may be split, overlapping, larger than `u`, or outside the native tiling. -/
def CoveredBy (R : Finset Slot) (u : Slot) : Prop :=
  ∀ j, u.contains j → ∃ v ∈ R, v.contains j

theorem coveredBy_of_mem {R : Finset Slot} (hu : u ∈ R) : CoveredBy R u :=
  fun _ hj ↦ ⟨u, hu, hj⟩

/-- Reassemble a raw slot even when it is not a single entry of `extra`. -/
theorem value_eq_of_covered {R : Finset Slot} (hcov : CoveredBy R u)
    (reads : ∀ v ∈ R, v.value a = v.value c) : u.value a = u.value c := by
  apply Nat.eq_of_testBit_eq
  intro i
  have bit (v : Slot) (z k : ℕ) (hk : k < v.bits) :
      (v.value z).testBit k = z.testBit (k + v.start) := by
    simp [Slot.value, Slot.radix, Nat.testBit_mod_two_pow, hk, Nat.testBit_div_two_pow]
  by_cases hi : i < u.bits
  · obtain ⟨v, hv, hlo, hhi⟩ := hcov (i + u.start) ⟨by omega, by unfold Slot.stop; omega⟩
    let k := i + u.start - v.start
    have hk : k < v.bits := by dsimp [k]; unfold Slot.stop at hhi; omega
    have he : k + v.start = i + u.start := Nat.sub_add_cancel hlo
    have hb := congrArg (fun z : ℕ ↦ z.testBit k) (reads v hv)
    simpa only [bit u a i hi, bit u c i hi, bit v a k hk, bit v c k hk, he] using hb
  · simp [Slot.value, Slot.radix, Nat.testBit_mod_two_pow, hi]

/-- The per-endpoint adaptive good condition: ties are permitted on raw slots.
It is only needed on one of the two first endpoints. -/
def Guarded (P : SitePlan) (s n a : ℕ) : Prop :=
  ∀ u ∈ (P.layout s).slots, P.rep u a ≠ P.rep u n ∨ CoveredBy (P.extra s) u

theorem guarded_of_coarse (hg : ∀ u ∈ (P.layout s).slots, P.rep u a ≠ P.rep u n) :
    Guarded P s n a := fun u hu ↦ Or.inl (hg u hu)

theorem guarded_of_extra (hg : ∀ u ∈ (P.layout s).slots, P.rep u a ≠ P.rep u n ∨ u ∈ P.extra s) :
    Guarded P s n a := fun u hu ↦ (hg u hu).imp_right coveredBy_of_mem

/-- Exact one-ended comparison with the target, given the *true* incoming bit. -/
theorem outgoing_eq_outBit (u : Slot) (hab : a + b = n) :
    (outgoing u a b).val = E66Slot.outBit (u.value n) (u.value a) (incoming u a b).val :=
  E66Slot.carry_of_balance (u.value_lt _) (u.value_lt _) (Nat.le_of_lt_succ (incoming u a b).isLt)
    (ordinary u hab)

/-- On unequal repeats the true outgoing bit does not need the incoming bit. -/
theorem outgoing_of_rep_ne (hab : a + b = n) (hg : P.rep u a ≠ P.rep u n) :
    (outgoing u a b).val = if P.rep u n < P.rep u a then 1 else 0 :=
  (outgoing_eq_outBit u hab).trans
    (E66Slot.outBit_of_coarse_ne (Nat.le_of_lt_succ (incoming u a b).isLt) hg)

theorem outgoing_eq_of_rep_ne (hab : a + b = n) (hcd : c + d = n)
    (hr : P.rep u a = P.rep u c) (hg : P.rep u a ≠ P.rep u n) :
    outgoing u a b = outgoing u c d := by
  apply Fin.ext
  rw [outgoing_of_rep_ne hab hg, outgoing_of_rep_ne hcd (hr ▸ hg), hr]

theorem outgoing_eq_of_raw (hab : a + b = n) (hcd : c + d = n)
    (hv : u.value a = u.value c) (hin : incoming u a b = incoming u c d) :
    outgoing u a b = outgoing u c d := by
  apply Fin.ext
  rw [outgoing_eq_outBit u hab, outgoing_eq_outBit u hcd, hv, hin]

/-- Propagate along an ordinary f58 tiling of **any** half-open interval.
At a non-bottom start `j`, cover `j-1`. Its slot ends exactly at `j`:
otherwise both slots would cover `j`. This also treats the empty interval. -/
theorem propagate {S : Finset Slot} {lo hi : ℕ} (ht : Layout.IsTiling S lo hi) (hlh : lo ≤ hi)
    {F : ℕ → Prop} (base : F lo) (step : ∀ v ∈ S, F v.start → F v.stop) :
    (∀ v ∈ S, F v.start ∧ F v.stop) ∧ F hi := by
  have starts (j : ℕ) : ∀ u ∈ S, u.start = j → F u.start := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rintro u hu rfl
      obtain ⟨hbits, hlo, hhi⟩ := ht.1 u hu
      have inside : u.start < u.stop := by unfold Slot.stop; omega
      by_cases bot : u.start = lo
      · rwa [bot]
      obtain ⟨v, ⟨hv, hvl, hvh⟩, _⟩ := ht.2 (u.start - 1) (by omega) (by omega)
      have ends : v.stop = u.start := by
        by_contra hne
        have same := (ht.2 u.start hlo (inside.trans_le hhi)).unique
          (y₁ := v) (y₂ := u) ⟨hv, by omega, by omega⟩ ⟨hu, le_rfl, inside⟩
        rw [same] at hvl; omega
      rw [← ends]
      exact step v hv (ih v.start (by omega) v hv rfl)
  have both (v) (hv : v ∈ S) := And.intro (starts v.start v hv rfl) (step v hv (starts v.start v hv rfl))
  refine ⟨both, ?_⟩
  by_cases he : hi = lo
  · rwa [he]
  obtain ⟨v, ⟨hv, _, hvh⟩, _⟩ := ht.2 (hi-1) (by omega) (by omega)
  have ends : v.stop = hi := by have := (ht.1 v hv).2.2; omega
  rw [← ends]; exact (both v hv).2

/-- All, and only, the native slot boundaries (and the own top) are required. -/
structure CarryAgreement (L : Layout) (a b c d : ℕ) : Prop where
  atSlot : ∀ u ∈ L.slots, incoming u a b = incoming u c d ∧ outgoing u a b = outgoing u c d
  top : carryAt a b (2*L.half) = carryAt c d (2*L.half)

/-- General comparison if any additional means of reading a raw physical value
is available. No regularity assumption on the *partner* layout. -/
theorem carries_of_reads (hab : a + b = n) (hcd : c + d = n) (hR : (P.layout s).Regular)
    (hr : ∀ u ∈ (P.layout s).slots, P.rep u a = P.rep u c)
    (hg : ∀ u ∈ (P.layout s).slots, P.rep u a ≠ P.rep u n ∨ u.value a = u.value c) :
    CarryAgreement (P.layout s) a b c d := by
  let F := fun j ↦ carryAt a b j = carryAt c d j
  have step (u : Slot) (hu : u ∈ (P.layout s).slots) (hin : F u.start) : F u.stop := by
    rcases hg u hu with good | raw
    · exact outgoing_eq_of_rep_ne hab hcd (hr u hu) good
    · exact outgoing_eq_of_raw hab hcd raw hin
  have hx := propagate (F := F) hR.xpos (Nat.zero_le _) (by simp [F])
    (fun u hu ↦ step u (mem_union_left _ hu))
  have hy := propagate hR.ypos (by omega) hx.2 (fun u hu ↦ step u (mem_union_right _ hu))
  refine ⟨?_, hy.2⟩
  intro u hu
  exact (mem_union.mp hu).elim (hx.1 u) (hy.1 u)

/-- The same OWN summary determines all true slot carries, by reading raw tied
slots exactly and comparing repeats on the others. No good test on `c`. -/
theorem carries_of_keyAt (hab : a + b = n) (hcd : c + d = n) (hk : P.keyAt s a = P.keyAt t c)
    (hR : (P.layout s).Regular) (hg : Guarded P s n a) : CarryAgreement (P.layout s) a b c d := by
  have h := readouts_of_keyAt_eq hk
  apply carries_of_reads hab hcd hR h.rep
  exact fun u hu ↦ (hg u hu).imp_right (fun raw ↦ value_eq_of_covered raw h.extra)

/-- Direct tiling-only entry point. If the whole own word is a tiling, no
separate x/y tilings, link-map injectivity, or link alignment are needed. -/
theorem carries_of_keyAt_tiling (hab : a+b=n) (hcd : c+d=n) (hk : P.keyAt s a = P.keyAt t c)
    (ht : Layout.IsTiling (P.layout s).slots 0 (2*(P.layout s).half)) (hg : Guarded P s n a) :
    CarryAgreement (P.layout s) a b c d := by
  have r := readouts_of_keyAt_eq hk
  let F := fun j ↦ carryAt a b j = carryAt c d j
  have step (u : Slot) (hu : u ∈ (P.layout s).slots) (hin : F u.start) : F u.stop := by
    rcases hg u hu with good | raw
    · exact outgoing_eq_of_rep_ne hab hcd (r.rep u hu) good
    · exact outgoing_eq_of_raw hab hcd (value_eq_of_covered raw r.extra) hin
  have h := propagate ht (Nat.zero_le _) (F := F) (by simp [F]) step
  exact ⟨h.1, h.2⟩

/-- From ordinary balance, same carries and own pad force the partner pad at
this slot, even if the guard does **not** divide the radix. -/
theorem partner_pad_of_carries (hab : a + b = n) (hcd : c + d = n) (hp : P.pad u a = P.pad u c)
    (hin : incoming u a b = incoming u c d) (hout : outgoing u a b = outgoing u c d) :
    P.pad u b = P.pad u d := by
  have h := ordinary u hab
  rw [hin, hout, ← ordinary u hcd] at h
  have he := Nat.add_right_cancel h
  exact Nat.ModEq.add_left_cancel (n := P.guard u.bits) hp (he ▸ Nat.ModEq.refl _)

/-- Supplies the **two-bit pose** in `E66NearRow.eq_values_of_keyAt`: its
second bit is the inner pad carry, not the incoming bit. -/
theorem pose_of_carries (hab : a + b = n) (hcd : c + d = n) (hp : P.pad u a = P.pad u c)
    (hin : incoming u a b = incoming u c d) (hout : outgoing u a b = outgoing u c d) :
    pose P u a b = pose P u c d := by
  apply Prod.ext hout
  apply Fin.ext
  change (_ + _ + (incoming u a b).val) / _ = (_ + _ + (incoming u c d).val) / _
  rw [hp, partner_pad_of_carries hab hcd hp hin hout, hin]

theorem pose_of_keyAt (hab : a + b = n) (hcd : c + d = n) (hk : P.keyAt s a = P.keyAt t c)
    (hc : CarryAgreement (P.layout s) a b c d) (hu : u ∈ (P.layout s).slots) :
    pose P u a b = pose P u c d :=
  pose_of_carries hab hcd ((readouts_of_keyAt_eq hk).pad u hu) (hc.atSlot u hu).1 (hc.atSlot u hu).2

/- ## Macros and era cuts -/

/-- The high quotient includes precisely the carry of the two actual low prefixes. -/
theorem div_add_carryAt (a b j : ℕ) :
    (a+b) / 2^j = a / 2^j + b / 2^j + (carryAt a b j).val := by
  let q := 2^j
  have hq : 0 < q := pow_pos (by decide) _
  have he : a + b = a % q + b % q + q * (a/q + b/q) := by
    rw [Nat.mul_add]; have := Nat.mod_add_div a q; have := Nat.mod_add_div b q; omega
  change (a+b) / q = _ + (a % q + b % q) / q
  rw [he, Nat.add_mul_div_left _ _ hq, Nat.add_comm]

/-- At fixed `n` the own macro and the top carry determine the partner's
quotient **on the own grid**, not necessarily on the partner's grid. -/
theorem partner_div_of_top (hab : a + b = n) (hcd : c + d = n) (hk : P.keyAt s a = P.keyAt t c)
    (htop : carryAt a b (2*(P.layout s).half) = carryAt c d (2*(P.layout s).half)) :
    b / (P.layout s).period = d / (P.layout s).period := by
  have r := readouts_of_keyAt_eq hk
  cases r.era
  let j := 2*(P.layout s).half
  have hi : a / 2^j = c / 2^j := r.idx
  have h := div_add_carryAt a b j
  rw [hab, ← hcd, div_add_carryAt c d j, hi, htop] at h
  exact Nat.add_left_cancel (Nat.add_right_cancel h.symm)

/-- Even on a coarse tie, there are only the two neighboring partner macro
indices on this grid (one can be infeasible). -/
theorem partner_div_mem_two (hab : a + b = n) (j : ℕ) : b / 2^j ∈
    ({n / 2^j - a / 2^j, n / 2^j - a / 2^j - 1} : Finset ℕ) := by
  have h := div_add_carryAt a b j
  rw [hab] at h
  have hc := (carryAt a b j).isLt
  rw [h]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hc) with he | he <;>
    simp [he, Nat.add_assoc]

/-- The cuts that can separate two points of the closed search window `[lo,hi]`
are the *successor* cuts in `(lo,hi]`. A cut at `lo` does not separate; one at
`hi` does. No assertion about cuts outside this window is needed. -/
def AlignedCuts (q : ℕ) (cut : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  ∀ e, lo < cut (e+1) → cut (e+1) ≤ hi → q ∣ cut (e+1)

/-- An aligned cut cannot lie strictly after one of two co-block sites and at
or before the other. This works in either endpoint orientation. -/
theorem not_cross_of_div_eq {q x y z : ℕ} (hq : 0 < q) (he : x/q = y/q) (hal : q ∣ z)
    (hx : x < z) (hy : z ≤ y) : False := by
  obtain ⟨k, rfl⟩ := hal
  have hl : x/q < k := (Nat.div_lt_iff_lt_mul hq).2 (by simpa only [Nat.mul_comm] using hx)
  have hr : k ≤ y/q := (Nat.le_div_iff_mul_le hq).2 (by simpa only [Nat.mul_comm] using hy)
  omega

/-- `desc` says exactly when a successor cut has been passed, only on the
bounded partner range. In particular even an initial era numbered 0 before
`cut 0` is harmless. `era` is not assumed to be an arbitrary function of a macro. -/
theorem era_eq_of_aligned_cuts {era cut : ℕ → ℕ} {q lo hi : ℕ} (hq : 0 < q)
    (desc : ∀ x ∈ Icc lo hi, ∀ e, e < era x ↔ cut (e+1) ≤ x)
    (hal : AlignedCuts q cut lo hi) (hb : b ∈ Icc lo hi) (hd : d ∈ Icc lo hi)
    (he : b/q = d/q) : era b = era d := by
  have bound {x y : ℕ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) (eq : x/q = y/q) : era y ≤ era x := by
    by_contra! hxy
    have right := (desc y hy (era x)).mp hxy
    have left := lt_of_not_ge (fun h ↦ (Nat.lt_irrefl (era x)) ((desc x hx _).mpr h))
    exact not_cross_of_div_eq hq eq (hal _ ((mem_Icc.mp hx).1.trans_lt left)
      (right.trans (mem_Icc.mp hy).2)) left right
  exact le_antisymm (bound hd hb he.symm) (bound hb hd he)

/-- Direct `SitePlan.era` conclusion for a fixed key and known true top carry. -/
theorem partner_era_of_top (hab : a + b = n) (hcd : c + d = n) (hk : P.keyAt s a = P.keyAt t c)
    (htop : carryAt a b (2*(P.layout s).half) = carryAt c d (2*(P.layout s).half))
    {cut : ℕ → ℕ} {lo hi : ℕ} (desc : ∀ x ∈ Icc lo hi, ∀ e, e < P.era x ↔ cut (e+1) ≤ x)
    (hal : AlignedCuts (P.layout s).period cut lo hi) (hb : b ∈ Icc lo hi) (hd : d ∈ Icc lo hi) :
    P.era b = P.era d :=
  era_eq_of_aligned_cuts (P.layout s).period_pos desc hal hb hd (partner_div_of_top hab hcd hk htop)

/- ## Bottom residues and possible partner tags (including bad pairs) -/

/-- The actual native bottom slot is observed in the key; it reads modulus
`m` on the original integer. Only `m ∣ guard` and `m ∣ radix` are needed, not
`guard ∣ radix`, nor any relation to the own tag modulus. -/
structure Bottom (P : SitePlan) (s : ℕ) (u : Slot) (m : ℕ) : Prop where
  mem : u ∈ (P.layout s).slots
  start : u.start = 0
  dvdGuard : m ∣ P.guard u.bits
  dvdRadix : m ∣ u.radix

variable {m k r : ℕ}

/-- A nonempty regular layout has a literal observed slot starting at zero. -/
theorem exists_bottom_slot {L : Layout} (hR : L.Regular) (hpos : 0 < L.half) :
    ∃ u ∈ L.slots, u.start = 0 := by
  obtain ⟨v, ⟨hv, hlo, _⟩, _⟩ := hR.xpos.2 0 (by decide) hpos
  exact ⟨v, mem_union_left _ hv, Nat.eq_zero_of_le_zero hlo⟩

theorem Bottom.pos (h : Bottom P s u m) : 0 < m := Nat.pos_of_dvd_of_pos h.dvdRadix u.radix_pos

theorem Bottom.of_dvd (h : Bottom P s u m) (hk : k ∣ m) : Bottom P s u k :=
  ⟨h.mem, h.start, hk.trans h.dvdGuard, hk.trans h.dvdRadix⟩

theorem Bottom.pad_mod (h : Bottom P s u m) (a : ℕ) : P.pad u a % m = a % m := by
  rw [Native.pad, E66Slot.pad_tag h.dvdGuard, Slot.value, h.start, pow_zero, Nat.div_one,
    Nat.mod_mod_of_dvd _ h.dvdRadix]

/-- Literal decoder: cyclic subtraction using the observed pad, valid even
when `n % m < P.pad u a % m`. -/
theorem partner_mod_eq_reflect (hab : a+b=n) (h : Bottom P s u m) :
    b % m = E66Slot.reflectDigit m n (P.pad u a) := by
  apply (E66Slot.mod_eq_reflectDigit_iff h.pos).2
  have hp : P.pad u a ≡ a [MOD m] := h.pad_mod a
  rw [← hab, Nat.add_comm a b]
  exact hp.add_left b

/-- Same partner residue from the SAME OWN key. No goodness, partner layout,
carrier membership, tag equality, or carry hypothesis. -/
theorem partner_mod_of_bottom (hab : a+b=n) (hcd : c+d=n) (hk : P.keyAt s a = P.keyAt t c)
    (h : Bottom P s u m) : b % m = d % m := by
  rw [partner_mod_eq_reflect hab h, partner_mod_eq_reflect hcd h, (readouts_of_keyAt_eq hk).pad _ h.mem]

theorem partner_tag_of_bottom (hab : a+b=n) (hcd : c+d=n) (hk : P.keyAt s a = P.keyAt t c)
    (h : Bottom P s u (P.tagMod r)) : P.tag r b = P.tag r d :=
  partner_mod_of_bottom hab hcd hk h

/-- All possible tags at candidate partner era `r`, **before** filtering by
`era b = r`, near range, carrier, or goodness. Thus it bounds any such subset.
`k` is one fixed literal own key; no representative site is needed. -/
noncomputable def partnerTags (P : SitePlan) (s r n k : ℕ) : Finset ℕ :=
  ((range (n+1)).filter (fun x ↦ P.keyAt s x = k)).image (fun x ↦ P.tag r (n-x))

@[simp] theorem mem_partnerTags {i : ℕ} : i ∈ partnerTags P s r n k ↔
    ∃ a b, a + b = n ∧ P.keyAt s a = k ∧ P.tag r b = i := by
  simp only [partnerTags, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨x, ⟨hle, hk⟩, he⟩; exact ⟨x, n-x, by omega, hk, he⟩
  · rintro ⟨a, b, hab, hk, he⟩; exact ⟨a, ⟨by omega, hk⟩, by rwa [show n-a=b by omega]⟩

/-- Even when the observed pad reads only a *divisor* of the partner pitch,
there are at most `pitch/m` tags in that one residue class. This counts actual
candidate tags and includes the empty-key case and all coarse ties. -/
theorem card_partner_tags_le (h : Bottom P s u m) (hm : m ∣ P.tagMod r) (hpos : 0 < P.tagMod r)
    (n k : ℕ) : (partnerTags P s r n k).card ≤ P.tagMod r / m := by
  by_cases hE : (partnerTags P s r n k).Nonempty
  · obtain ⟨i, hi⟩ := hE
    obtain ⟨a, b, hab, hka, _⟩ := mem_partnerTags.mp hi
    have sub : partnerTags P s r n k ⊆ (range (P.tagMod r)).filter (fun z ↦ z % m = b % m) := by
      intro j hj
      obtain ⟨c, d, hcd, hkc, rfl⟩ := mem_partnerTags.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hpos), (Nat.mod_mod_of_dvd d hm).trans
        (partner_mod_of_bottom hcd hab (hkc.trans hka.symm) h)⟩
    have count := E66Slot.card_mod_blocks 0 (P.tagMod r / m) (Nat.mod_lt b h.pos)
    rw [Nat.div_mul_cancel hm, zero_add, Nat.Ico_zero_eq_range] at count
    exact (card_le_card sub).trans_eq count
  · simp [not_nonempty_iff_eq_empty.mp hE]

theorem card_partner_tags_le_one (h : Bottom P s u (P.tagMod r)) (n k : ℕ) :
    (partnerTags P s r n k).card ≤ 1 :=
  (card_partner_tags_le h dvd_rfl h.pos n k).trans_eq (Nat.div_self h.pos)

/-- Convenient transfer to any literal set of eligible ordered pairs, with an
arbitrary restriction on it (e.g. actual partner era `r`). -/
theorem tag_image_subset_partnerTags (E : Finset (ℕ × ℕ)) (sums : ∀ z ∈ E, z.1 + z.2 = n)
    (keys : ∀ z ∈ E, P.keyAt s z.1 = k) :
    E.image (fun z ↦ P.tag r z.2) ⊆ partnerTags P s r n k := by
  intro i hi; obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
  exact mem_partnerTags.mpr ⟨z.1, z.2, sums z hz, keys z hz, rfl⟩

end E66NearMeta
