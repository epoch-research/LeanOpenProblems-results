import Submission.E66Site

/-!
# Deterministic smoothing of a fixed carry and borrow chart

`ι` is the finite type of active slots: use `ι := ↥S` for a `Finset Slot`.
`Row.ofNative` reads the literal radix, guard and prime from the layout/site API.
`T` is the **ordinary** slot total. An underflow in `carryPairs_eq` is an empty
chart, not the chart `T = 0`; selecting valid outer carries is external to this file.

`weight` is a product of actual ordered `E66Slot.digitCount`s. `admitted` sums
those weights over an arbitrary set of *joint* native source assignments, with
the partner forced at every slot. The error is absolute on the full-width scale,
not relative to the main term. In particular there is no lower bound on the
clipped source length, the pad multiplicity, the number of assignments or the main term.

* `weight_pads`, `admitted_pads`: exact pad-cardinality main and `Σ hp/W` loss.
* `weight_lowTag`, `admitted_lowTag`: divided main and an additional `M/h_low`
  loss per compatible tag class, in either orientation of nested moduli.
* `admitted_eq_card`: exact interpretation as a filtered Cartesian product of pairs.
* `admitted_rate`, `admitted_isLittleO`: dimension-explicit rates, also for varying charts.
* `coarse_cap`, `guard_cap`, `tagged_interval_caps`: exceptions on a specified source slot.
-/

noncomputable section
namespace E66ChartSmooth
open Finset

/-- One physical slot on the specified ordinary total and inner-borrow branch. -/
structure Row where
  W : ℕ
  h : ℕ
  p : ℕ
  T : ℕ
  e : Bool
  hpos : 0 < h
  ppos : 0 < p

namespace Row

def ofNative (N : E66Layout.Native) (s : E66Layout.Slot) (T : ℕ) (e : Bool) : Row :=
  ⟨s.radix, N.guard s.bits, N.prime s.bits, T, e, N.guard_pos _, (N.isPrime _).pos⟩

/-- When using the actual site tag, divisibility into both the guard and the
physical low radix is what identifies the pad residue with the *global* tag. -/
theorem low_pad_tag (P : E66Layout.SitePlan) (s : E66Layout.Slot) (t a : ℕ) (hlo : s.start = 0)
    (hh : P.tagMod t ∣ P.guard s.bits) (hW : P.tagMod t ∣ s.radix) :
    P.pad s a % P.tagMod t = P.tag t a := by
  rw [E66Layout.Native.pad, E66Slot.pad_tag hh, E66Layout.Slot.value, hlo, pow_zero, Nat.div_one,
    Nat.mod_mod_of_dvd _ hW]; rfl

def pads (r : Row) := E66Slot.pads r.h r.T r.e
def V (r : Row) := (E66Slot.sources r.W r.T).card
def q (r : Row) := r.h * r.p
def avg (r : Row) : ℝ := r.V / (r.q : ℝ)
def blocks (r : Row) : ℝ := r.W / (r.q : ℝ)
def loss (r : Row) : ℝ := r.q / (r.W : ℝ)
def Wide (r : Row) (H : ℝ) := H * r.q ≤ r.W

def count (r : Row) (U : Finset ℕ) (x : Fin r.p) : ℕ :=
  E66Slot.digitCount r.W r.T r.h r.p U x (E66Slot.digitTarget r.h r.p r.T r.e x)

theorem qpos (r : Row) : 0 < r.q := Nat.mul_pos r.hpos r.ppos

theorem avg_le_blocks (r : Row) : r.avg ≤ r.blocks := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (show r.V ≤ r.W by simp only [V, E66Slot.card_sources]; omega)

theorem blocks_mul_loss (r : Row) {H : ℝ} (hH : 0 < H) (hw : r.Wide H) :
    r.blocks * r.loss = 1 := by
  have hq : (0:ℝ) < r.q := by exact_mod_cast r.qpos
  have hW := (mul_pos hH hq).trans_le hw
  unfold blocks loss; field_simp

theorem loss_le (r : Row) {H : ℝ} (hH : 0 < H) (hw : r.Wide H) : r.loss ≤ 1/H := by
  have hq : (0:ℝ) < r.q := by exact_mod_cast r.qpos
  exact (div_le_div_iff₀ ((mul_pos hH hq).trans_le hw) hH).2 (by simpa [Wide, mul_comm] using hw)

end Row

private theorem div_round (n q : ℕ) (hq : 0 < q) :
    (n:ℝ)/q ≤ (↑(n/q) : ℝ) + 1 ∧ (↑(n ⌈/⌉ q) : ℝ) ≤ (n:ℝ)/q + 1 := by
  constructor
  · apply (div_le_iff₀ (Nat.cast_pos.mpr hq)).2
    rw [mul_comm]; exact_mod_cast (Nat.lt_mul_div_succ n hq).le
  · have hc := (ceilDiv_le_iff_le_mul hq).2 (Nat.lt_mul_div_succ n hq).le
    calc
      _ ≤ (↑(n/q) : ℝ) + 1 := by exact_mod_cast hc
      _ ≤ _ := by linarith [Nat.cast_div_le (α := ℝ) (m := n) (n := q)]

/-- Local pad model. `mass` enters the main term, `cap` the absolute scale, and
`extra` is the normalized pad-rounding loss. Use the proved constructors `keep`
and `tagged`, not ad hoc relative-error assumptions about short intervals. -/
structure Gate (r : Row) where
  U : Finset ℕ
  subset_pads : U ⊆ r.pads
  mass : ℝ
  cap : ℝ
  extra : ℝ
  mass_nonneg : 0 ≤ mass
  mass_le : mass ≤ cap
  card_le : (U.card : ℝ) ≤ cap
  extra_nonneg : 0 ≤ extra
  err : ∀ x : Fin r.p, |(r.count U x : ℝ) - mass * r.avg| ≤ cap + (extra * cap) * r.avg
  upper : ∀ x : Fin r.p, (r.count U x : ℝ) ≤ cap * (r.avg + 1)

namespace Gate

/-- Exact pad cardinality as main multiplicity. This includes `pads`, `taggedPads`
and any smaller allowed set contained in the one borrow branch. -/
def keep (r : Row) (U : Finset ℕ) (hU : U ⊆ r.pads) : Gate r := by
  refine ⟨U, hU, U.card, U.card, 0, Nat.cast_nonneg _, le_rfl, le_rfl, le_rfl, ?_, ?_⟩
  all_goals
    intro x
    obtain ⟨h₁, h₂⟩ := E66Slot.digitCount_bounds (W := r.W) r.hpos x.isLt hU rfl
    have hlo : (U.card:ℝ) * ↑(r.V / r.q) ≤ r.count U x := by exact_mod_cast h₁
    have hhi : (r.count U x : ℝ) ≤ (U.card:ℝ) * ↑(r.V ⌈/⌉ r.q) := by exact_mod_cast h₂
    obtain ⟨hd, hu⟩ := div_round r.V r.q r.qpos
    have upper := hhi.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg U.card))
  · have lower := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg U.card)
    simp only [zero_mul, add_zero]
    unfold Row.avg; rw [abs_le]; constructor <;> linarith
  · exact upper

theorem cap_nonneg {r : Row} (g : Gate r) : 0 ≤ g.cap := g.mass_nonneg.trans g.mass_le

end Gate

/-- A compatible gate class at nested moduli `m ∣ M ∣ h`. `i` is the tag at
`m`, `k` at `M`; `flip` below chooses which endpoint has the larger modulus. -/
structure Tags (r : Row) where
  m : ℕ
  M : ℕ
  i : ℕ
  k : ℕ
  nested : m ∣ M
  aligned : M ∣ r.h
  hi : i < m
  hk : k < M
  compat : i + k ≡ r.T [MOD m]

namespace Tags
variable {r : Row} (t : Tags r)

def restrict : Bool → Finset ℕ → Finset ℕ
  | true, A => E66Slot.taggedPads r.h r.T t.M t.m t.k t.i A
  | false, A => E66Slot.taggedPads r.h r.T t.m t.M t.i t.k A

theorem restrict_sub (flip : Bool) (A : Finset ℕ) : t.restrict flip A ⊆ A := by
  cases flip <;> exact filter_subset ..

/-- Literal tests on the two physical endpoints, also in the reversed order. -/
theorem pair_iff (flip : Bool) (A : Finset ℕ) {v w : ℕ} (hs : v + w = r.T) :
    E66Slot.pad r.h v ∈ t.restrict flip A ↔ E66Slot.pad r.h v ∈ A ∧
      (if flip then v % t.M = t.k ∧ w % t.m = t.i else v % t.m = t.i ∧ w % t.M = t.k) := by
  cases flip
  · exact E66Slot.pair_tags r.hpos (t.nested.trans t.aligned) t.aligned hs A
  · exact E66Slot.pair_tags r.hpos t.aligned (t.nested.trans t.aligned) hs A

/-- An incompatible gate class is empty, not a class to which one assigns a divided main. -/
theorem incompatible {m M i k : ℕ} (hd : m ∣ M) (hM : M ∣ r.h) (hi : i < m) (hk : k < M)
    (hc : ¬ i+k ≡ r.T [MOD m]) (A : Finset ℕ) :
    E66Slot.taggedPads r.h r.T m M i k A = ∅ ∧ E66Slot.taggedPads r.h r.T M m k i A = ∅ := by
  refine ⟨E66Slot.taggedPads_eq_empty r.hpos hd hM hi hk hc A, eq_empty_iff_forall_notMem.mpr ?_⟩
  intro u hu
  obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hu
  have he : u ≡ k [MOD M] := by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hk] using h₁
  have hf : E66Slot.reflectDigit r.h r.T u ≡ i [MOD m] := by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hi] using h₂
  exact hc ((hf.symm.add (he.of_dvd hd).symm).trans ((E66Slot.reflectDigit_add r.hpos r.T u).of_dvd (hd.trans hM)))

/-- If the source has the larger modulus, its tag fixes the other tag at that modulus too. -/
private def lifted : Tags r :=
  ⟨t.M, t.M, t.k, E66Slot.reflectDigit t.M r.T t.k, dvd_refl _, t.aligned, t.hk,
    E66Slot.reflectDigit_lt (Nat.zero_lt_of_lt t.hk) .., by
    rw [Nat.add_comm]; exact E66Slot.reflectDigit_add (Nat.zero_lt_of_lt t.hk) ..⟩

private theorem restrict_flip (A : Finset ℕ) : t.restrict true A = t.lifted.restrict false A := by
  ext u
  simp only [restrict, E66Slot.taggedPads, mem_filter]
  simp only [lifted]
  apply and_congr_right; intro _; apply and_congr_right; intro hu
  have he : u ≡ t.k [MOD t.M] := by simpa only [Nat.ModEq, Nat.mod_eq_of_lt t.hk] using hu
  have right {q a : ℕ} (hd : q ∣ r.h) (ha : a < q) (h : u + a ≡ r.T [MOD q]) :
      E66Slot.reflectDigit r.h r.T u % q = a :=
    (E66Slot.partner_tag_iff r.hpos hd ha).2 ((E66Slot.mod_eq_reflectDigit_iff (Nat.zero_lt_of_lt ha)).2 h)
  constructor <;> intro _
  · apply right t.aligned (E66Slot.reflectDigit_lt (Nat.zero_lt_of_lt t.hk) ..)
    exact (he.add_right _).trans t.lifted.compat
  · apply right (t.nested.trans t.aligned) t.hi
    exact ((he.of_dvd t.nested).add_right _).trans (by simpa only [Nat.add_comm t.k] using t.compat)

private theorem max_eq : max t.m t.M = t.M := max_eq_right (Nat.le_of_dvd (Nat.zero_lt_of_lt t.hk) t.nested)

theorem round_Ico (flip : Bool) (a b : ℕ) :
    E66Slot.Rounded (b-a) t.M (t.restrict flip (Ico a b)).card := by
  have f (u : Tags r) : E66Slot.Rounded (b-a) u.M (u.restrict false (Ico a b)).card := by
    simpa only [restrict, u.max_eq] using E66Slot.card_tagged_Ico r.hpos u.nested u.aligned u.hi u.hk u.compat a b
  cases flip with
  | false => exact f t
  | true => rw [t.restrict_flip]; exact f t.lifted

private theorem round_pads (flip : Bool) :
    E66Slot.Rounded (E66Slot.nu r.h r.T r.e) t.M (t.restrict flip r.pads).card := by
  cases he : r.e
  · simpa [Row.pads, E66Slot.pads, he, E66Slot.nu] using t.round_Ico flip 0 (r.T % r.h + 1)
  · simpa [Row.pads, E66Slot.pads, he, E66Slot.nu, Nat.sub_sub, Nat.add_comm] using
      t.round_Ico flip (r.T % r.h + 1) r.h

private theorem count_bounds (flip : Bool) (x : Fin r.p) :
    (E66Slot.nu r.h r.T r.e / t.M) * (r.V/r.q) ≤ r.count (t.restrict flip r.pads) x ∧
    r.count (t.restrict flip r.pads) x ≤ (E66Slot.nu r.h r.T r.e ⌈/⌉ t.M) * (r.V ⌈/⌉ r.q) := by
  have f (u : Tags r) := E66Slot.digitCount_tagged_bounds (W := r.W) (e := r.e)
    r.hpos x.isLt u.nested u.aligned u.hi u.hk u.compat rfl
  cases flip with
  | false => simpa only [restrict, Row.V, Row.q, Row.count, Row.pads, t.max_eq] using f t
  | true => rw [t.restrict_flip]; simpa only [restrict, Row.V, Row.q, Row.count, Row.pads, max_self, lifted] using f t.lifted

end Tags

/-- Divided tag main `ν/M`. Aligned nested moduli give `ceil(ν/M) ≤ h/M`, so the
extra **absolute** rate is just `M/h` on the divided full-width scale. In particular
we never need `ν ≥ M`, never mind a relative approximation to a tiny tag class. -/
def Gate.tagged {r : Row} (t : Tags r) (flip : Bool) : Gate r := by
  let n := E66Slot.nu r.h r.T r.e
  let K : ℝ := (r.h:ℝ)/t.M
  let μ : ℝ := (n:ℝ)/t.M
  have hM := Nat.zero_lt_of_lt t.hk
  have hn : n ≤ r.h := by
    have hp := E66Slot.nu_partition r.hpos (T := r.T)
    dsimp [n]; cases r.e <;> omega
  have hμ : μ ≤ K := div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg _)
  have hc : n ⌈/⌉ t.M ≤ r.h / t.M := (ceilDiv_le_iff_le_mul hM).2 (by rwa [Nat.mul_div_cancel' t.aligned])
  have hK : (↑(n ⌈/⌉ t.M) : ℝ) ≤ K := (Nat.cast_le.mpr hc).trans Nat.cast_div_le
  have cancel : ((t.M:ℝ)/r.h) * K = 1 := by
    have hh : (r.h:ℝ) ≠ 0 := (Nat.cast_pos.mpr r.hpos).ne'
    have hm : (t.M:ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
    dsimp [K]; field_simp
  have hf : (↑(n / t.M) : ℝ) ≤ μ := Nat.cast_div_le
  have hv : 0 ≤ r.avg := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨t.restrict flip r.pads, t.restrict_sub .., μ, K, (t.M:ℝ)/r.h,
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), hμ, (Nat.cast_le.mpr (t.round_pads flip).2).trans hK,
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_, ?_⟩
  all_goals
    intro x
    have h := t.count_bounds flip x
    have low : (↑(n/t.M) : ℝ) * ↑(r.V/r.q) ≤ r.count (t.restrict flip r.pads) x := by exact_mod_cast h.1
    have high : (r.count (t.restrict flip r.pads) x : ℝ) ≤ (↑(n ⌈/⌉ t.M) : ℝ) * ↑(r.V ⌈/⌉ r.q) := by exact_mod_cast h.2
    obtain ⟨h₁,h₂⟩ := div_round n t.M hM
    obtain ⟨h₃,h₄⟩ := div_round r.V r.q r.qpos
    change μ ≤ _ at h₁; change _ ≤ μ+1 at h₂
    change r.avg ≤ _ at h₃; change _ ≤ r.avg+1 at h₄
    have top := high.trans (mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg _))
  · rw [cancel, one_mul, abs_le]; constructor
    · nlinarith only [low, mul_le_mul_of_nonneg_right h₁ hv,
        mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (n/t.M)), hf.trans hμ]
    · nlinarith only [top, mul_le_mul_of_nonneg_right h₂ hv, hK]
  · exact top.trans (mul_le_mul_of_nonneg_right hK (by linarith))

abbrev Digits {ι : Type*} (D : ι → Row) := (s : ι) → Fin (D s).p

section Product
variable {ι : Type*} [Fintype ι]

def weight (D : ι → Row) (U : ι → Finset ℕ) (x : Digits D) := ∏ s, (D s).count (U s) (x s)
def admitted (D : ι → Row) (U : ι → Finset ℕ) (P : Finset (Digits D)) := ∑ x ∈ P, weight D U x
def main (D : ι → Row) (μ : ι → ℝ) := ∏ s, μ s * (D s).avg
/-- `(∏ W/p) * (∏ cap/h)`, retaining even very small or zero pad factors. -/
def nominal (D : ι → Row) (K : ι → ℝ) :=
  (∏ s, ((D s).W : ℝ) / (D s).p) * ∏ s, K s / (D s).h

theorem nominal_eq (D : ι → Row) (K : ι → ℝ) : nominal D K = ∏ s, K s * (D s).blocks := by
  unfold nominal; rw [← prod_mul_distrib]; apply prod_congr rfl; intro s _
  simp only [Row.blocks, Row.q, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]; ring

omit [Fintype ι] in
private theorem prod_error (I : Finset ι) (a b z δ : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hA : ∀ i, a i ≤ z i) (hB : ∀ i, b i ≤ z i)
    (hd : ∀ i, |a i - b i| ≤ δ i * z i) :
    |(∏ i ∈ I, a i) - ∏ i ∈ I, b i| ≤ (∑ i ∈ I, δ i) * ∏ i ∈ I, z i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    have hdelta := (abs_nonneg _).trans (hd i)
    calc
      _ ≤ |a i * (∏ j ∈ I, a j) - a i * (∏ j ∈ I, b j)| +
          |a i * (∏ j ∈ I, b j) - b i * (∏ j ∈ I, b j)| := abs_sub_le ..
      _ = a i * |(∏ j ∈ I, a j) - ∏ j ∈ I, b j| + |a i - b i| * (∏ j ∈ I, b j) := by
        rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (ha i),
          abs_of_nonneg (prod_nonneg fun j _ => hb j)]
      _ ≤ z i * ((∑ j ∈ I, δ j) * ∏ j ∈ I, z j) + (δ i * z i) * ∏ j ∈ I, z j :=
        add_le_add (mul_le_mul (hA i) ih (abs_nonneg _) ((ha i).trans (hA i)))
          (mul_le_mul (hd i) (prod_le_prod (fun j _ => hb j) (fun j _ => hB j))
            (prod_nonneg fun j _ => hb j) hdelta)
      _ = _ := by ring

variable {D : ι → Row}

private theorem slot_upper {r : Row} (g : Gate r) (x : Fin r.p) {H : ℝ}
    (hH : 0 < H) (hw : r.Wide H) :
    (r.count g.U x : ℝ) ≤ (1+1/H) * (g.cap * r.blocks) := calc
  _ ≤ g.cap * (r.avg+1) := g.upper x
  _ ≤ g.cap * (r.blocks+1) := mul_le_mul_of_nonneg_left (by linarith [r.avg_le_blocks]) g.cap_nonneg
  _ = (1+r.loss) * (g.cap * r.blocks) := by linear_combination -g.cap * (r.blocks_mul_loss hH hw)
  _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [r.loss_le hH hw])
    (mul_nonneg g.cap_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

/-- Absolute product bound for one admitted native assignment. No division by its weight. -/
theorem weight_bound (G : (s : ι) → Gate (D s)) (x : Digits D) {H : ℝ} (hH : 0 < H)
    (hw : ∀ s, (D s).Wide H) :
    |(weight D (fun s => (G s).U) x : ℝ) - main D (fun s => (G s).mass)| ≤
      (∑ s, ((D s).loss + (G s).extra)) * (1+1/H)^Fintype.card ι * nominal D (fun s => (G s).cap) := by
  let k (s : ι) := (G s).cap * (D s).blocks
  have hk s : 0 ≤ k s := mul_nonneg (G s).cap_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hC : 1 ≤ 1+1/H := by linarith [one_div_pos.mpr hH]
  have hk' s : k s ≤ (1+1/H)*k s := le_mul_of_one_le_left (hk s) hC
  have havg s : 0 ≤ (D s).avg := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hδ s : 0 ≤ (D s).loss + (G s).extra :=
    add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (G s).extra_nonneg
  unfold weight main
  rw [Nat.cast_prod, nominal_eq, mul_assoc]
  have he := prod_error (univ : Finset ι) _ _ (fun s => (1+1/H)*k s) _
    (fun s => Nat.cast_nonneg ((D s).count (G s).U (x s)))
    (fun s => mul_nonneg (G s).mass_nonneg (havg s))
    (fun s => slot_upper (G s) (x s) hH (hw s))
    (fun s => (mul_le_mul (G s).mass_le (D s).avg_le_blocks (havg s) (G s).cap_nonneg).trans (hk' s))
    (fun s => calc
      _ ≤ (G s).cap + ((G s).extra * (G s).cap) * (D s).avg := (G s).err (x s)
      _ ≤ (G s).cap + ((G s).extra * (G s).cap) * (D s).blocks := by
        exact add_le_add_right (mul_le_mul_of_nonneg_left (D s).avg_le_blocks
          (mul_nonneg (G s).extra_nonneg (G s).cap_nonneg)) _
      _ = ((D s).loss + (G s).extra) * k s := by
        dsimp [k]; linear_combination -(G s).cap * ((D s).blocks_mul_loss hH (hw s))
      _ ≤ _ := mul_le_mul_of_nonneg_left (hk' s) (hδ s))
  simpa only [prod_mul_distrib, prod_const, card_univ, k] using he

private theorem sum_error {α : Type*} (P : Finset α) (f : α → ℕ) (m E : ℝ)
    (he : ∀ x ∈ P, |(f x : ℝ) - m| ≤ E) :
    |((∑ x ∈ P, f x : ℕ) : ℝ) - P.card*m| ≤ P.card*E := by
  rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_card_nsmul P _ E he)

/-- The exact kernel cardinal `P.card` multiplies both the main term and its absolute budget.
The admission test may couple all source and partner digits. -/
theorem admitted_bound (G : (s : ι) → Gate (D s)) (P : Finset (Digits D)) {H : ℝ}
    (hH : 0 < H) (hw : ∀ s, (D s).Wide H) :
    |(admitted D (fun s => (G s).U) P : ℝ) - P.card * main D (fun s => (G s).mass)| ≤
      P.card * ((∑ s, ((D s).loss + (G s).extra)) * (1+1/H)^Fintype.card ι * nominal D (fun s => (G s).cap)) :=
  sum_error P _ _ _ (fun x _ => weight_bound G x hH hw)

/-- Literal `#U * V/(hp)` at each slot. Instantiate `U s = (D s).pads` for `ν`,
or put an exact tagged subset at the low slot without dividing its cardinal. -/
theorem weight_pads (U : ι → Finset ℕ) (hU : ∀ s, U s ⊆ (D s).pads) (x : Digits D)
    {H : ℝ} (hH : 0 < H) (hw : ∀ s, (D s).Wide H) :
    |(weight D U x : ℝ) - main D (fun s => (U s).card)| ≤
      (∑ s, (D s).loss) * (1+1/H)^Fintype.card ι * nominal D (fun s => (U s).card) := by
  simpa only [Gate.keep, add_zero] using weight_bound (fun s => Gate.keep _ _ (hU s)) x hH hw

theorem admitted_pads (U : ι → Finset ℕ) (hU : ∀ s, U s ⊆ (D s).pads) (P : Finset (Digits D))
    {H : ℝ} (hH : 0 < H) (hw : ∀ s, (D s).Wide H) :
    |(admitted D U P : ℝ) - P.card * main D (fun s => (U s).card)| ≤
      P.card * ((∑ s, (D s).loss) * (1+1/H)^Fintype.card ι * nominal D (fun s => (U s).card)) :=
  sum_error P _ _ _ (fun x _ => weight_pads U hU x hH hw)

/-- One low tagged slot, with the full borrow interval on every other slot. -/
def lowGates [DecidableEq ι] (D : ι → Row) (j : ι) (t : Tags (D j)) (flip : Bool) :
    (s : ι) → Gate (D s) :=
  Function.update (fun s => Gate.keep (D s) (D s).pads Subset.rfl) j (Gate.tagged t flip)

/-- Divided nominal scale; at the low slot the absolute cap is `h/M` regardless of `ν`. -/
def lowScale [DecidableEq ι] (D : ι → Row) (j : ι) (M : ℕ) :=
  ((∏ s, ((D s).W : ℝ)/(D s).p) / M) * ∏ s ∈ univ.erase j, (((D s).pads.card : ℝ)/(D s).h)

theorem low_formulas [DecidableEq ι] (j : ι) (t : Tags (D j)) (flip : Bool) :
    let G := lowGates D j t flip
    main D (fun s => (G s).mass) = main D (fun s => (D s).pads.card)/t.M ∧
    nominal D (fun s => (G s).cap) = lowScale D j t.M ∧
    (∑ s, (G s).extra) = (t.M:ℝ)/(D j).h := by
  let G := lowGates D j t flip
  have hj : G j = Gate.tagged t flip := Function.update_self ..
  have ho {s} (hs : s ≠ j) : G s = Gate.keep (D s) (D s).pads Subset.rfl := Function.update_of_ne hs ..
  have hh : ((D j).h : ℝ) ≠ 0 := (Nat.cast_pos.mpr (D j).hpos).ne'
  have hmj : (G j).mass = ((D j).pads.card:ℝ)/t.M := by
    rw [hj]; change _ = ((E66Slot.pads _ _ _).card:ℝ)/t.M
    rw [E66Slot.card_pads]; rfl
  have hcj : (G j).cap / (D j).h = 1/(t.M:ℝ) := by
    rw [hj]; change (((D j).h:ℝ)/t.M)/(D j).h = _; rw [div_right_comm, div_self hh]
  constructor
  · change (∏ s, (G s).mass * (D s).avg) = (∏ s, ((D s).pads.card:ℝ) * (D s).avg) / t.M
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ (fun s => ((D s).pads.card:ℝ) * (D s).avg) (mem_univ j)]
    have hprod := prod_congr (s₁ := univ.erase j) rfl (fun s hs =>
      congrArg (fun g : Gate (D s) => g.mass * (D s).avg) (ho (ne_of_mem_erase hs)))
    change (∏ s ∈ univ.erase j, (G s).mass * (D s).avg) = ∏ s ∈ univ.erase j, ((D s).pads.card:ℝ) * (D s).avg at hprod
    rw [hprod, hmj]; ring
  · constructor
    · change nominal D (fun s => (G s).cap) = _
      unfold nominal lowScale
      rw [← mul_prod_erase univ (fun s => (G s).cap / (D s).h) (mem_univ j)]
      have hprod := prod_congr (s₁ := univ.erase j) rfl (fun s hs =>
        congrArg (fun g : Gate (D s) => g.cap / (D s).h) (ho (ne_of_mem_erase hs)))
      change (∏ s ∈ univ.erase j, (G s).cap / (D s).h) = ∏ s ∈ univ.erase j, ((D s).pads.card:ℝ)/(D s).h at hprod
      rw [hprod, hcj]; ring
    · change (∑ s, (G s).extra) = _
      rw [sum_eq_single_of_mem j (mem_univ _) (fun s _ hs => by rw [ho hs]; rfl), hj]; rfl

/-- Per compatible tag class, in either endpoint order. The additional normalized loss
is **additive** `M/h_low`, not a relative error on `ν_low`. -/
theorem weight_lowTag [DecidableEq ι] (j : ι) (t : Tags (D j)) (flip : Bool) (x : Digits D)
    {H : ℝ} (hH : 0 < H) (hw : ∀ s, (D s).Wide H) :
    |(weight D (fun s => (lowGates D j t flip s).U) x : ℝ) - main D (fun s => (D s).pads.card)/t.M| ≤
      ((∑ s, (D s).loss) + (t.M:ℝ)/(D j).h) * (1+1/H)^Fintype.card ι * lowScale D j t.M := by
  obtain ⟨hm, hc, he⟩ := low_formulas j t flip
  simpa only [sum_add_distrib, hm, hc, he] using weight_bound (lowGates D j t flip) x hH hw

theorem admitted_lowTag [DecidableEq ι] (j : ι) (t : Tags (D j)) (flip : Bool) (P : Finset (Digits D))
    {H : ℝ} (hH : 0 < H) (hw : ∀ s, (D s).Wide H) :
    |(admitted D (fun s => (lowGates D j t flip s).U) P : ℝ) - P.card * (main D (fun s => (D s).pads.card)/t.M)| ≤
      P.card * (((∑ s, (D s).loss) + (t.M:ℝ)/(D j).h) * (1+1/H)^Fintype.card ι * lowScale D j t.M) :=
  sum_error P _ _ _ (fun x _ => weight_lowTag j t flip x hH hw)

/-- Explicit uniform threshold for `H ≥ 1`: `2^d (d/H + Σ extra)`, with
`extra = 0` for exact pad counts and `extra = M/h` for the one divided tag. -/
def rate (G : (s : ι) → Gate (D s)) (H : ℝ) :=
  (2:ℝ)^Fintype.card ι * ((Fintype.card ι : ℝ)/H + ∑ s, (G s).extra)

theorem rate_lowTag [DecidableEq ι] (j : ι) (t : Tags (D j)) (flip : Bool) (H : ℝ) :
    rate (lowGates D j t flip) H = (2:ℝ)^Fintype.card ι * ((Fintype.card ι : ℝ)/H + (t.M:ℝ)/(D j).h) := by
  rw [rate, (low_formulas j t flip).2.2]

theorem admitted_rate (G : (s : ι) → Gate (D s)) (P : Finset (Digits D)) {H : ℝ}
    (hH : 1 ≤ H) (hw : ∀ s, (D s).Wide H) :
    |(admitted D (fun s => (G s).U) P : ℝ) - P.card * main D (fun s => (G s).mass)| ≤
      rate G H * (P.card * nominal D (fun s => (G s).cap)) := by
  have hH' := zero_lt_one.trans_le hH
  have hsum : (∑ s, (D s).loss) ≤ (Fintype.card ι : ℝ)/H := calc
    _ ≤ ∑ _ : ι, 1/H := sum_le_sum fun s _ => (D s).loss_le hH' (hw s)
    _ = _ := by simp [div_eq_mul_inv]
  have hp : (1+1/H)^Fintype.card ι ≤ (2:ℝ)^Fintype.card ι := by
    apply pow_le_pow_left₀ (by positivity); linarith [one_div_le_one_div_of_le zero_lt_one hH]
  have hco : (∑ s, ((D s).loss + (G s).extra)) * (1+1/H)^Fintype.card ι ≤ rate G H := by
    rw [sum_add_distrib, rate, mul_comm ((2:ℝ)^_)]
    exact mul_le_mul (by linarith) hp (by positivity)
      (add_nonneg (by positivity) (sum_nonneg fun s _ => (G s).extra_nonneg))
  have hnom : 0 ≤ nominal D (fun s => (G s).cap) := by
    rw [nominal_eq]; exact prod_nonneg fun s _ => mul_nonneg (G s).cap_nonneg
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact (admitted_bound G P hH' hw).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hco hnom) (Nat.cast_nonneg P.card)).trans_eq (by ring))

end Product

section Physical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def menu (r : Row) (U : Finset ℕ) :=
  (E66Slot.pairs r.W r.T).filter fun z => E66Slot.pad r.h z.1 ∈ U

def readSource (r : Row) (z : ℕ × ℕ) : Fin r.p := ⟨E66Slot.data r.h r.p z.1, Nat.mod_lt _ r.ppos⟩

theorem read_partner {r : Row} {U : Finset ℕ} (hU : U ⊆ r.pads) {z : ℕ × ℕ} (hz : z ∈ menu r U) :
    E66Slot.data r.h r.p z.2 = E66Slot.digitTarget r.h r.p r.T r.e (readSource r z) := by
  obtain ⟨hp, hu⟩ := mem_filter.mp hz
  rw [E66Slot.partner_data_reflect r.hpos r.ppos (E66Slot.mem_pairs.mp hp).2.2,
    ((E66Slot.mem_pads r.hpos r.e).mp (hU hu)).2]; rfl

private theorem card_read {r : Row} {U : Finset ℕ} (hU : U ⊆ r.pads) (x : Fin r.p) :
    ((menu r U).filter fun z => readSource r z = x).card = r.count U x := by
  unfold Row.count E66Slot.digitCount; congr 1; ext z
  simp only [menu, mem_filter]
  constructor
  · rintro ⟨⟨hp, hu⟩, hx⟩
    exact ⟨hp, hu, congrArg Fin.val hx, hx ▸ read_partner hU (mem_filter.mpr ⟨hp,hu⟩)⟩
  · rintro ⟨hp, hu, hx, _⟩; exact ⟨⟨hp,hu⟩, Fin.ext hx⟩

/-- The sum over `P` is exactly the cardinal of the accepted physical tuples, not
an independent-slot approximation to a coupled predicate. -/
theorem admitted_eq_card (D : ι → Row) (U : ι → Finset ℕ) (hU : ∀ s, U s ⊆ (D s).pads)
    (P : Finset (Digits D)) : admitted D U P =
    ((Fintype.piFinset fun s => menu (D s) (U s)).filter
      (fun z => (fun s => readSource (D s) (z s)) ∈ P)).card := by
  classical
  rw [← sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl; intro x _
  have he : ((Fintype.piFinset fun s => menu (D s) (U s)).filter
      (fun z => (fun s => readSource (D s) (z s)) = x)) =
      Fintype.piFinset (fun s => (menu (D s) (U s)).filter fun z => readSource (D s) z = x s) := by
    ext z; simp only [mem_filter, Fintype.mem_piFinset, funext_iff, forall_and]
  rw [he, Fintype.card_piFinset]; exact prod_congr rfl fun s _ => (card_read (hU s) (x s)).symm

end Physical

section Bad
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → Row}

/-- Replace just one local count by its restriction `f`. No factor for that slot
is present in `rest`, even if the main term there is zero. -/
def withLocal (G : (s : ι) → Gate (D s)) (P : Finset (Digits D)) (j : ι) (f : Fin (D j).p → ℕ) :=
  ∑ x ∈ P, f (x j) * ∏ s ∈ univ.erase j, (D s).count (G s).U (x s)

def rest (G : (s : ι) → Gate (D s)) (j : ι) (H : ℝ) :=
  ∏ s ∈ univ.erase j, (1+1/H) * ((G s).cap * (D s).blocks)

theorem withLocal_le (G : (s : ι) → Gate (D s)) (P : Finset (Digits D)) (j : ι) {f : Fin (D j).p → ℕ}
    {K H : ℝ} (hK : ∀ x, (f x : ℝ) ≤ K) (hH : 0 < H) (hw : ∀ s, (D s).Wide H) :
    (withLocal G P j f : ℝ) ≤ P.card * (K * rest G j H) := by
  unfold withLocal; rw [Nat.cast_sum, ← nsmul_eq_mul]
  apply sum_le_card_nsmul; intro x _; rw [Nat.cast_mul, Nat.cast_prod]
  exact mul_le_mul (hK _) (prod_le_prod (fun s _ => Nat.cast_nonneg _)
    (fun s _ => slot_upper (G s) (x s) hH (hw s))) (prod_nonneg fun s _ => Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans (hK (x j)))

def coarseCount (r : Row) (U : Finset ℕ) (c : ℕ) (x : Fin r.p) :=
  ((E66Slot.pairs r.W r.T).filter (fun z => E66Slot.pad r.h z.1 ∈ U ∧ E66Slot.data r.h r.p z.1 = x ∧
    E66Slot.data r.h r.p z.2 = E66Slot.digitTarget r.h r.p r.T r.e x ∧ E66Slot.coarse r.h r.p z.1 = c)).card

/-- One bad coarse value (e.g. the target's coarse block) costs at most the pad
cap, **without** the repeat factor, also in a tagged chart. -/
theorem coarse_cap (G : (s : ι) → Gate (D s)) (P : Finset (Digits D)) (j : ι) (c : ℕ) {H : ℝ}
    (hH : 0 < H) (hw : ∀ s, (D s).Wide H) :
    (withLocal G P j (coarseCount (D j) (G j).U c) : ℝ) ≤ P.card * ((G j).cap * rest G j H) := by
  apply withLocal_le G P j _ hH hw; intro x
  exact (Nat.cast_le.mpr (E66Slot.digitCount_coarse_le ..)).trans (G j).card_le

/-- A bad guard equality retains at most one pad, whether or not it passes the gate. -/
theorem guard_cap (G : (s : ι) → Gate (D s)) (P : Finset (Digits D)) (j : ι) (u : ℕ) {H : ℝ}
    (hH : 0 < H) (hw : ∀ s, (D s).Wide H) :
    (withLocal G P j ((D j).count ((G j).U ∩ {u})) : ℝ) ≤
      P.card * (((D j).avg+1) * rest G j H) := by
  apply withLocal_le G P j _ hH hw; intro x
  let g := Gate.keep (D j) ((G j).U ∩ {u}) (inter_subset_left.trans (G j).subset_pads)
  have hc : g.cap ≤ 1 := by
    change (↑((G j).U ∩ {u}).card : ℝ) ≤ 1
    exact_mod_cast (card_le_card (inter_subset_right (s₁ := (G j).U) (s₂ := {u}))).trans_eq (card_singleton u)
  have ha : 0 ≤ (D j).avg := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact (g.upper x).trans (mul_le_of_le_one_left (by linarith) hc)

/-- Bad pad interval `[a,b)` at a compatible tagged slot, with or without a bad
coarse value at that *same* slot. The other slots use `G`; the local gate used at
`j` is explicitly `t.restrict flip (pads ∩ Ico a b)`. Reversed intervals are empty. -/
theorem tagged_interval_caps (G : (s : ι) → Gate (D s)) (P : Finset (Digits D)) (j : ι)
    (t : Tags (D j)) (flip : Bool) (a b c : ℕ) {H : ℝ} (hH : 0 < H) (hw : ∀ s, (D s).Wide H) :
    let A := t.restrict flip ((D j).pads ∩ Ico a b)
    let C : ℝ := ↑((b-a) ⌈/⌉ t.M)
    (withLocal G P j ((D j).count A) : ℝ) ≤ P.card * ((C*((D j).avg+1)) * rest G j H) ∧
    (withLocal G P j (coarseCount (D j) A c) : ℝ) ≤ P.card * (C * rest G j H) := by
  let A := t.restrict flip ((D j).pads ∩ Ico a b)
  have hsub : A ⊆ t.restrict flip (Ico a b) := by
    cases flip <;> exact filter_subset_filter _ inter_subset_right
  have hcard := (card_le_card hsub).trans (t.round_Ico flip a b).2
  let g := Gate.keep (D j) A ((t.restrict_sub ..).trans inter_subset_left)
  have hcap : g.cap ≤ ↑((b-a) ⌈/⌉ t.M) := Nat.cast_le.mpr hcard
  have ha : 0 ≤ (D j).avg := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  constructor <;> apply withLocal_le G P j _ hH hw <;> intro x
  · exact (g.upper x).trans (mul_le_mul_of_nonneg_right hcap (by linarith))
  · exact Nat.cast_le.mpr ((E66Slot.digitCount_coarse_le ..).trans hcard)

end Bad

open Asymptotics Filter Topology in
/-- Schedule-level use, allowing the number of slots and the admitted relation to vary.
The explicit rate must vanish and the nominal admitted mass must be `O(k)`; there is
no asymptotic hypothesis on the error itself, nor on a reciprocal main/count. -/
theorem admitted_isLittleO {τ : Type*} {l : Filter τ} {ι : τ → Type*} [∀ t, Fintype (ι t)]
    (D : (t : τ) → ι t → Row) (G : (t : τ) → (s : ι t) → Gate (D t s)) (P : (t : τ) → Finset (Digits (D t)))
    {H k : τ → ℝ} (hw : ∀ᶠ t in l, 1 ≤ H t ∧ ∀ s, (D t s).Wide (H t))
    (hr : Tendsto (fun t => rate (G t) (H t)) l (𝓝 0))
    (hm : (fun t => (P t).card * nominal (D t) (fun s => (G t s).cap)) =O[l] k) :
    (fun t => (admitted (D t) (fun s => (G t s).U) (P t) : ℝ) -
      (P t).card * main (D t) (fun s => (G t s).mass)) =o[l] k := by
  apply IsBigO.trans_isLittleO (g := fun t => rate (G t) (H t) * ((P t).card * nominal (D t) (fun s => (G t s).cap)))
  · apply IsBigO.of_bound 1; filter_upwards [hw] with t ht
    simpa only [one_mul, Real.norm_eq_abs] using (admitted_rate (G t) (P t) ht.1 ht.2).trans (le_abs_self _)
  · simpa only [one_mul] using ((isLittleO_one_iff ℝ).2 hr).mul_isBigO hm

end E66ChartSmooth
