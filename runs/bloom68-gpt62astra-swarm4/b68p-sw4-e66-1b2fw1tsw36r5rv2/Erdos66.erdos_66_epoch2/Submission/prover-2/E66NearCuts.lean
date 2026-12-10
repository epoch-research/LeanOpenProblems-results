import Submission.E66BiGate

/-!
# Cutting the physical near antidiagonal

We use smaller endpoints `a < n-a`, so their exclusive upper endpoint is `(n+1)/2`,
including for odd `n`. Only the part of the midpoint's **own epoch and own macro**
on this half is removed. The four `piece`s are literal half-open intervals, not
arbitrary subsets on which a full-period estimate would be invalid.
-/
noncomputable section
open E66Layout E66Layout.SitePlan Finset
open scoped Classical
namespace E66Near

def depth (k : ℕ) : ℕ := (k.log2 + 1)^3
def nearStart (k : ℕ) : ℕ := 2 ^ (k - depth k)

/-- First actual site in the era containing `x` (including the initial prefix). -/
def eraStart (P : SitePlan) (x : ℕ) : ℕ :=
  Nat.find (show ∃ y, P.era y = P.era x from ⟨x,rfl⟩)

theorem eraStart_le {P : SitePlan} {x a : ℕ} (h : P.era a = P.era x) : eraStart P x ≤ a :=
  Nat.find_min' _ h

theorem era_eraStart (P : SitePlan) (x : ℕ) : P.era (eraStart P x) = P.era x :=
  Nat.find_spec (p := fun y ↦ P.era y = P.era x) _

/-- Identify the intrinsic boundary with a supplied physical calendar cut. -/
theorem eraStart_eq_cut {P : SitePlan} {x c : ℕ} (hc : P.era c = P.era x)
    (hfirst : ∀ a, P.era a = P.era x → c ≤ a) : eraStart P x = c :=
  le_antisymm (eraStart_le hc) (hfirst _ (era_eraStart P x))

def midEra (P : SitePlan) (n : ℕ) : ℕ := P.era (n/2)
def midQ (P : SitePlan) (n : ℕ) : ℕ := (P.layout (midEra P n)).period
def midIdx (P : SitePlan) (n : ℕ) : ℕ := P.idx (midEra P n) (n/2)

def centralStart (P : SitePlan) (n : ℕ) : ℕ :=
  max (eraStart P (n/2)) (midIdx P n * midQ P n)

def central (P : SitePlan) (n : ℕ) : Finset ℕ := Ico (centralStart P n) ((n+1)/2)

def leftnear (P : SitePlan) (n k : ℕ) (cutoff : ℕ → ℕ) : Finset ℕ :=
  Ico (cutoff k) (centralStart P n)

theorem centralStart_le (P : SitePlan) (n : ℕ) : centralStart P n ≤ n/2 :=
  max_le (eraStart_le rfl) (Nat.div_mul_le_self ..)

theorem mid_lt_next (P : SitePlan) (n : ℕ) : n/2 < (midIdx P n + 1) * midQ P n :=
  (Nat.div_lt_iff_lt_mul (P.layout (midEra P n)).period_pos).1 (Nat.lt_succ_self _)

theorem central_card_le (P : SitePlan) (n : ℕ) : (central P n).card ≤ midQ P n := by
  rw [central, Nat.card_Ico]
  have h := mid_lt_next P n
  rw [Nat.add_mul, Nat.one_mul] at h
  have h' := le_max_right (eraStart P (n/2)) (midIdx P n * midQ P n)
  unfold centralStart
  omega

/-- Literal characterization; in particular no macros from a previous, finer epoch
are removed by an overlapping, coarser right grid. -/
theorem mem_central_iff {P : SitePlan} (hmono : Monotone P.era) {n a : ℕ} :
    a ∈ central P n ↔ a < n-a ∧ P.era a = midEra P n ∧ P.idx (midEra P n) a = midIdx P n := by
  rw [central, mem_Ico, centralStart, max_le_iff]
  have hq := (P.layout (midEra P n)).period_pos
  change 0 < midQ P n at hq
  change _ ↔ _ ∧ _ ∧ a / midQ P n = midIdx P n
  constructor
  · rintro ⟨⟨he,hj⟩,ha⟩
    have hal : a ≤ n/2 := by omega
    refine ⟨by omega, le_antisymm (hmono hal) ?_, le_antisymm (Nat.div_le_div_right hal) ?_⟩
    · simpa only [era_eraStart, midEra] using hmono he
    · exact (Nat.le_div_iff_mul_le hq).2 hj
  · rintro ⟨ho,he,hj⟩
    exact ⟨⟨eraStart_le he, (Nat.le_div_iff_mul_le hq).1 hj.ge⟩, by omega⟩

theorem leftnear_ordered {P : SitePlan} {n k a : ℕ} {cutoff : ℕ → ℕ}
    (ha : a ∈ leftnear P n k cutoff) : a < n-a := by
  have h := (mem_Ico.mp ha).2
  have := centralStart_le P n
  omega

theorem mem_leftnear_iff {P : SitePlan} {n k a : ℕ} {cutoff : ℕ → ℕ} :
    a ∈ leftnear P n k cutoff ↔ cutoff k ≤ a ∧ a < n-a ∧ a ∉ central P n := by
  rw [leftnear, central, mem_Ico, mem_Ico]
  have := centralStart_le P n
  omega

/-- All left addresses are disjoint from all right addresses at the target, not just
from the address at the other end of their own pair. -/
theorem leftnear_sites {P : SitePlan} (hm : Monotone P.era) (n k : ℕ) (cutoff : ℕ → ℕ) :
    E66BiGate.Sites P n (leftnear P n k cutoff) := by
  apply E66BiGate.sites_of_midpoint (fun _ ha ↦ leftnear_ordered ha)
  intro a ha b hb he hj _
  have ha' := mem_leftnear_iff.mp ha
  have hb' := leftnear_ordered hb
  have hat : P.era a = midEra P n := le_antisymm (hm (show a ≤ n/2 by omega))
    ((hm (show n/2 ≤ n-b by omega)).trans_eq he.symm)
  exact (ha'.2.2 ((mem_central_iff hm).2 ⟨ha'.2.1, hat, by simpa only [hat, midIdx] using hj⟩)).elim

/-- The next era boundary in `[0,stop)` (sentinel `stop` if it is beyond this window). -/
def pivot (P : SitePlan) (s stop : ℕ) : ℕ :=
  Nat.find (show ∃ y, s < P.era y ∨ y = stop from ⟨stop,.inr rfl⟩)

theorem pivot_le_iff {P : SitePlan} (hm : Monotone P.era) {s stop a : ℕ} (ha : a < stop) :
    pivot P s stop ≤ a ↔ s < P.era a := by
  constructor
  · intro h
    have ht : s < P.era (pivot P s stop) ∨ pivot P s stop = stop :=
      Nat.find_spec (p := fun y ↦ s < P.era y ∨ y = stop) _
    exact ht.elim (fun hc ↦ hc.trans_le (hm h)) (fun hc ↦ by omega)
  · intro h
    exact Nat.find_min' _ (Or.inl h)

abbrev Side := Bool × Bool

def profile (n C a : ℕ) : Side := (decide (C ≤ a), decide (C ≤ n-a))

/-- `i.1` selects the left epoch at cut `C`, `i.2` the right epoch at the
reflected cut `n+1-C`. Empty and reversed windows are allowed. -/
def pieceLo (n H C : ℕ) (i : Side) : ℕ :=
  max (if i.1 then max H C else H) (if i.2 then 0 else n+1-C)

def pieceHi (n U C : ℕ) (i : Side) : ℕ :=
  min (if i.1 then U else min U C) (if i.2 then n+1-C else U)

def piece (n H U C : ℕ) (i : Side) : Finset ℕ :=
  Ico (pieceLo n H C i) (pieceHi n U C i)

theorem piece_eq_filter {n H U C : ℕ} (hU : U ≤ n+1) (i : Side) :
    piece n H U C i = (Ico H U).filter (fun a ↦ profile n C a = i) := by
  obtain ⟨i,j⟩ := i
  ext a
  cases i <;> cases j <;>
    simp [piece, pieceLo, pieceHi, profile] <;> omega

theorem sum_pieces {M : Type*} [AddCommMonoid M] {n H U C : ℕ} (hU : U ≤ n+1) (f : ℕ → M) :
    ∑ i : Side, ∑ a ∈ piece n H U C i, f a = ∑ a ∈ Ico H U, f a := by
  simp_rw [piece_eq_filter hU]
  exact sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _

def whichEra (s : ℕ) (i : Bool) : ℕ := if i then s+1 else s

/-- High-level *numerical* input from `eventually_near_dyads` (f83).
No cap at an epoch absent from the dyad; no estimate for a mask or a host here. -/
structure NearDyad (P : SitePlan) (k : ℕ) : Prop where
  menu : ∀ x, nearStart k ≤ x → x < 2^(k+1) →
    P.era x = P.era (nearStart k) ∨ P.era x = P.era (nearStart k) + 1
  buffer : ∀ x, nearStart k ≤ x → x < 2^(k+1) →
    2^(depth k) * (P.layout (P.era x)).period ≤ nearStart k

/-- The genuinely common period of the entire dyad window: a maximum taken over
*represented* epochs, never over a missing second menu entry. -/
def dyadQ (P : SitePlan) (k : ℕ) : ℕ :=
  (Ico (nearStart k) (2^(k+1))).sup (fun x ↦ (P.layout (P.era x)).period)

theorem dyadQ_attained (P : SitePlan) (k : ℕ) : ∃ x ∈ Ico (nearStart k) (2^(k+1)),
    dyadQ P k = (P.layout (P.era x)).period := by
  apply exists_mem_eq_sup
  apply nonempty_Ico.mpr
  exact Nat.pow_lt_pow_right (by decide) (by omega : k-depth k < k+1)

theorem period_le_dyadQ {P : SitePlan} {k x : ℕ} (hl : nearStart k ≤ x) (hu : x < 2^(k+1)) :
    (P.layout (P.era x)).period ≤ dyadQ P k :=
  le_sup (f := fun y ↦ (P.layout (P.era y)).period) (mem_Ico.mpr ⟨hl,hu⟩)

theorem NearDyad.buffer_dyadQ {P : SitePlan} {k : ℕ} (h : NearDyad P k) :
    2^depth k * dyadQ P k ≤ nearStart k := by
  obtain ⟨x,hx,he⟩ := dyadQ_attained P k
  rw [he]
  exact h.buffer x (mem_Ico.mp hx).1 (mem_Ico.mp hx).2

theorem NearDyad.epoch {P : SitePlan} {k : ℕ} (h : NearDyad P k) (hm : Monotone P.era)
    {x : ℕ} (hx : nearStart k ≤ x) (hu : x < 2^(k+1)) :
    P.era x = whichEra (P.era (nearStart k)) (decide (pivot P (P.era (nearStart k)) (2^(k+1)) ≤ x)) := by
  rcases h.menu x hx hu with he | he <;>
    simp [whichEra, pivot_le_iff hm hu, he]

def dyadCut (P : SitePlan) (k : ℕ) := pivot P (P.era (nearStart k)) (2^(k+1))

def nearPiece (P : SitePlan) (n k : ℕ) (i : Side) :=
  piece n (nearStart k) (centralStart P n) (dyadCut P k) i

theorem mem_nearPiece {P : SitePlan} {n k a : ℕ} {i : Side} :
    a ∈ nearPiece P n k i ↔ a ∈ leftnear P n k nearStart ∧ profile n (dyadCut P k) a = i := by
  rw [nearPiece, piece_eq_filter (show centralStart P n ≤ n+1 by have := centralStart_le P n; omega), mem_filter, leftnear]

theorem nearPiece_eras {P : SitePlan} (hm : Monotone P.era) {n k a : ℕ} (h : NearDyad P k)
    (hn : n < 2^(k+1)) {i : Side} (ha : a ∈ nearPiece P n k i) :
    P.era a = whichEra (P.era (nearStart k)) i.1 ∧
    P.era (n-a) = whichEra (P.era (nearStart k)) i.2 := by
  have hp := (mem_nearPiece (P := P) (n := n) (k := k) (a := a) (i := i)).mp ha
  have hH : nearStart k ≤ a := (mem_Ico.mp hp.1).1
  have ho : a < n-a := leftnear_ordered (P := P) (k := k) (cutoff := nearStart) hp.1
  have hleft := h.epoch hm hH ((ho.trans_le (Nat.sub_le n a)).trans hn)
  have hright := h.epoch hm (hH.trans ho.le) ((Nat.sub_le n a).trans_lt hn)
  have hpair := hp.2
  rw [← hpair]
  exact ⟨hleft, hright⟩

theorem sum_nearPiece {M : Type*} [AddCommMonoid M] (P : SitePlan) (n k : ℕ) (f : ℕ → M) :
    ∑ i : Side, ∑ a ∈ nearPiece P n k i, f a = ∑ a ∈ leftnear P n k nearStart, f a :=
  sum_pieces (by have := centralStart_le P n; omega) _


/-- Central *address pairs*, not central edges. For each represented right era there
are at most two right macros; a single wide tag encodes both reduced tags. To price
the raw pool one still needs an external per-address-pair geometry bound. -/
theorem card_central_addrPairs {P : SitePlan} (hmono : Monotone P.era) {n M : ℕ} {T S : Finset ℕ}
    (hS : S ⊆ central P n) (hM : 0 < M) (hl : P.tagMod (midEra P n) ∣ M)
    (ht : ∀ a ∈ S, P.era (n-a) ∈ T)
    (hr : ∀ a ∈ S, P.tagMod (P.era (n-a)) ∣ M)
    (hQ : ∀ a ∈ S, midQ P n ≤ (P.layout (P.era (n-a))).period) :
    (S.image (fun a ↦ (P.addr a, P.addr (n-a)))).card ≤ T.card * (2*M) := by
  let decode (y : ℕ × ℕ × ℕ) : Address × Address :=
    ((midEra P n, midIdx P n, y.2.2 % P.tagMod (midEra P n)),
     (y.1, (n-n/2) / (P.layout y.1).period + y.2.1, (n-y.2.2) % P.tagMod y.1))
  let codes := T ×ˢ (range 2 ×ˢ range M)
  have hc : (S.image (fun a ↦ (P.addr a, P.addr (n-a)))).card ≤ codes.card := by
    apply card_le_card_of_surjOn decode
    rintro _ hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨ho, he, hj⟩ := (mem_central_iff hmono).1 (hS ha)
    let t := P.era (n-a)
    let q := (P.layout t).period
    let base := (n-n/2)/q
    have hfloor : midIdx P n * midQ P n ≤ a := (le_max_right ..).trans (mem_Ico.mp (hS ha)).1
    have hs := mid_lt_next P n
    rw [Nat.add_mul, Nat.one_mul] at hs
    have hq : midQ P n ≤ q := hQ a ha
    have h₀ : base ≤ (n-a)/q := Nat.div_le_div_right (by omega)
    have h₁ : (n-a)/q ≤ base+1 := by
      calc
        _ ≤ (n-n/2+q)/q := Nat.div_le_div_right (by omega)
        _ = base+1 := Nat.add_div_right _ (show 0 < q from (P.layout t).period_pos)
    refine ⟨(t, (n-a)/q-base, a%M), mem_product.mpr ⟨ht a ha,
      mem_product.mpr ⟨mem_range.mpr (show (n-a)/q-base < 2 by omega), mem_range.mpr (Nat.mod_lt _ hM)⟩⟩, ?_⟩
    have hz : (n-a%M) % P.tagMod t = (n-a) % P.tagMod t :=
      (Nat.ModEq.sub_left ((Nat.mod_le a M).trans (by omega)) (by omega) (Nat.mod_modEq a M)).of_dvd (hr a ha)
    change ((midEra P n, midIdx P n, a%M % P.tagMod (midEra P n)),
      (t, base + ((n-a)/q-base), (n-a%M) % P.tagMod t)) =
      ((P.era a, P.idx (P.era a) a, a % P.tagMod (P.era a)), (t, (n-a)/q, (n-a) % P.tagMod t))
    rw [he, hj, Nat.mod_mod_of_dvd _ hl, Nat.add_sub_of_le h₀, hz]
  simpa [codes] using hc

end E66Near
