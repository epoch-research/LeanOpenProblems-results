import Submission.Proof.DelMeso18

/-!
# From local line covers at deleted parents to a mesopivot book

`Catalog` is indexed by band, test, and signature. Its exceptional coordinates are
*strides* `m = g * y.1 * y.2`, not original pairs `(d,e)`. `Catalog.book` changes
only `exc`; see `Catalog.mem_book_exc` for exactly which parent pairs are charged.
`Catalog.assemble` gives the line, cloud, and obstruction bounds together.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Brun18.DelMeso.CloudBook
open Finset
noncomputable section

variable {ι κ σ : Type*}

/-- At a deletion `y = (d/q,e)` this uses `d/q`, not `d`. -/
abbrev stride (g : ℕ) (y : ℕ × ℕ) : ℕ := g * y.1 * y.2

/-- A true integer line at the very representative used by `Book.HasLines`. -/
def OnLine (C : ℕ → ℤ) (m : ℕ) (f : Form) : Prop :=
  ∃ t : ℤ, (f.1 : ℤ) * C m = f.2 + t * (m : ℤ)

/-- These are all parents for which `Book.HasLines` asks a question, before exceptions. -/
def heavy (a : Book ι κ ℕ) (A : ℕ) (S E : Finset ℕ) (θ : ℝ) (s : ι) (k : κ) :
    Finset (ℕ × ℕ) :=
  (parents A (a.level s) S ×ˢ E).filter fun y ↦ θ * (a.probes s).card < (a.found s k y).card

lemma mem_heavy {a : Book ι κ ℕ} {A : ℕ} {S E : Finset ℕ} {θ : ℝ} {s : ι} {k : κ}
    {y : ℕ × ℕ} : y ∈ heavy a A S E θ s k ↔
      y ∈ parents A (a.level s) S ×ˢ E ∧ θ * (a.probes s).card < (a.found s k y).card :=
  mem_filter

/-- Adapter for geometry stated only on deletions from `B`. If the counted detections
are actual children, a heavy parent really is `(d/q,e)` for an actual caught `q`. -/
theorem exists_deletion {a : Book ι κ ℕ} {A : ℕ} {S E : Finset ℕ} {θ : ℝ} {s : ι} {k : κ}
    {y : ℕ × ℕ} {B : Finset (ℕ × ℕ)} (hy : y ∈ heavy a A S E θ s k) (hθ : 0 ≤ θ)
    (hQ : ∀ q ∈ a.probes s, 0 < q) (hf : a.found s k y ⊆ children (a.probes s) B y) :
    ∃ x ∈ B, ∃ q ∈ a.probes s, q ∈ a.found s k y ∧ q ∣ x.1 ∧ y = (x.1 / q, x.2) := by
  have hp : 0 < ((a.found s k y).card : ℝ) :=
    lt_of_le_of_lt (mul_nonneg hθ (Nat.cast_nonneg _)) (mem_heavy.mp hy).2
  obtain ⟨q, hq⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  obtain ⟨hqQ, hx⟩ := mem_filter.mp (hf hq)
  exact ⟨(y.1 * q, y.2), hx, q, hqQ, hq, dvd_mul_left .., by simp [Nat.mul_div_cancel _ (hQ q hqQ)]⟩

/-- `group s k i y` can be equality with an actual signature, or membership of the
actual graph point in group `i`. No global disjointness or inhabited key type is needed. -/
structure Catalog (ι κ σ : Type*) where
  keys : ι → κ → Finset σ
  group : ι → κ → σ → ℕ × ℕ → Prop
  X : ι → κ → σ → Finset ℕ
  F : ι → κ → σ → Finset Form

/-- A positive stride has at most `τ(m)` parent pairs, even without any coprimality.
The map is `(v,e) ↦ (g*v,e)` into the divisor antidiagonal of `m`. -/
theorem card_stride_fiber_le (g : ℕ) (P : Finset (ℕ × ℕ)) {m : ℕ} (hm : 0 < m) :
    (P.filter fun y ↦ stride g y = m).card ≤ m.divisors.card := by
  calc
    _ ≤ m.divisorsAntidiagonal.card := by
      apply card_le_card_of_injOn (fun y : ℕ × ℕ ↦ (g * y.1, y.2))
      · intro y hy
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hy).2, hm.ne'⟩
      · intro x hx y _ he
        have hp : 0 < stride g x := by rwa [(mem_filter.mp hx).2]
        have hg := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hp)
        obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj he
        exact Prod.ext (Nat.mul_left_cancel hg hfirst) hsecond
    _ = m.divisors.card := by rw [← Nat.map_div_right_divisors, card_map]

/-- Prices only strides actually realized by positive-product parent pairs. -/
theorem card_le_sum_tau_image (g : ℕ) (P : Finset (ℕ × ℕ))
    (hp : ∀ y ∈ P, 0 < stride g y) :
    P.card ≤ ∑ m ∈ P.image (stride g), m.divisors.card := by
  rw [card_eq_sum_card_image (stride g) P]
  apply sum_le_sum
  intro m hm
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hm
  exact card_stride_fiber_le g P (hp y hy)

/-- Height of the exact pivoted cross product used by `DelMeso.obstruction`. -/
def crossSize (f h : Form) (q r : ℕ) : ℕ :=
  (((f.1 : ℤ) * h.2 - (h.1 : ℤ) * f.2) * (q : ℤ) * r).natAbs

lemma crossSize_le_of_box {f h : Form} {q r U V Q : ℕ}
    (hf : f.1 ≤ U ∧ f.2.natAbs ≤ V) (hh : h.1 ≤ U ∧ h.2.natAbs ≤ V) (hq : q ≤ Q) (hr : r ≤ Q) :
    crossSize f h q r ≤ 2 * U * V * Q^2 := by
  have hd := Int.natAbs_sub_le ((f.1 : ℤ) * h.2) ((h.1 : ℤ) * f.2)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hd
  have hd' := hd.trans (Nat.add_le_add (Nat.mul_le_mul hf.1 hh.2) (Nat.mul_le_mul hh.1 hf.2))
  calc
    _ = (((f.1 : ℤ) * h.2 - (h.1 : ℤ) * f.2).natAbs * q) * r := by
      simp only [crossSize, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ (U * V + U * V) * Q * Q := Nat.mul_le_mul (Nat.mul_le_mul hd' hq) hr
    _ = _ := by ring

/-- Unconditional finite divisor cap for a supplied numeric height. -/
def tauCap (H : ℕ) : ℕ := (range (H + 1)).sup fun m ↦ m.divisors.card

lemma tau_le_tauCap {m H : ℕ} (hm : m ≤ H) : m.divisors.card ≤ tauCap H :=
  le_sup (f := fun n : ℕ ↦ n.divisors.card) (mem_range.mpr (Nat.lt_succ_of_le hm))

namespace Catalog
variable (D : Catalog ι κ σ) (a : Book ι κ ℕ)

/-- Union, not a common catalog assumption: each key can give totally different forms. -/
def lines : Finset Form :=
  a.bands.biUnion fun s ↦ a.tests.biUnion fun k ↦ (D.keys s k).biUnion (D.F s k)

def formBudget : ℕ := ∑ s ∈ a.bands, ∑ k ∈ a.tests, ∑ i ∈ D.keys s k, (D.F s k i).card

lemma mem_lines {f : Form} : f ∈ D.lines a ↔
    ∃ s ∈ a.bands, ∃ k ∈ a.tests, ∃ i ∈ D.keys s k, f ∈ D.F s k i := by
  simp only [lines, mem_biUnion]

theorem card_lines_le : (D.lines a).card ≤ D.formBudget a :=
  card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le))

/-- Only a heavy parent in this very group with a *positive* exceptional stride is paid. -/
def charged (A g : ℕ) (S E : Finset ℕ) (θ : ℝ) (s : ι) (k : κ) (i : σ) :
    Finset (ℕ × ℕ) := by
  classical
  exact (heavy a A S E θ s k).filter fun y ↦
    D.group s k i y ∧ 0 < stride g y ∧ stride g y ∈ D.X s k i

lemma mem_charged {A g : ℕ} {S E : Finset ℕ} {θ : ℝ} {s : ι} {k : κ} {i : σ} {y : ℕ × ℕ} :
    y ∈ D.charged a A g S E θ s k i ↔ y ∈ heavy a A S E θ s k ∧
      D.group s k i y ∧ 0 < stride g y ∧ stride g y ∈ D.X s k i := by
  classical exact mem_filter

/-- The other five fields, including the original detector, are definitionally unchanged. -/
def book (A g : ℕ) (S E : Finset ℕ) (θ : ℝ) : Book ι κ ℕ :=
  { a with exc := fun s k ↦ (D.keys s k).biUnion (D.charged a A g S E θ s k) }

lemma mem_book_exc {A g : ℕ} {S E : Finset ℕ} {θ : ℝ} {s : ι} {k : κ} {y : ℕ × ℕ} :
    y ∈ (D.book a A g S E θ).exc s k ↔ y ∈ heavy a A S E θ s k ∧ 0 < stride g y ∧
      ∃ i ∈ D.keys s k, D.group s k i y ∧ stride g y ∈ D.X s k i := by
  change y ∈ (D.keys s k).biUnion _ ↔ _
  simp only [mem_biUnion, D.mem_charged a]
  constructor
  · rintro ⟨i, hi, hy, hg, hp, hx⟩
    exact ⟨hy, hp, i, hi, hg, hx⟩
  · rintro ⟨hy, hp, i, hi, hg, hx⟩
    exact ⟨i, hi, hy, hg, hp, hx⟩

/-- A heavy parent has a key and either a chargeable stride or a true line from that
same key. A zero stride can be handled by a true line, never by `τ(0)`. -/
def Covers (A g : ℕ) (S E : Finset ℕ) (C : ℕ → ℤ) (θ : ℝ) : Prop :=
  ∀ s ∈ a.bands, ∀ k ∈ a.tests, ∀ y ∈ heavy a A S E θ s k,
    ∃ i ∈ D.keys s k, D.group s k i y ∧
      ((0 < stride g y ∧ stride g y ∈ D.X s k i) ∨ ∃ f ∈ D.F s k i, OnLine C (stride g y) f)

/-- Usual positive-parent interface: key assignment and local geometry are separate.
The geometry for `i` is required only on its own heavy group. -/
theorem covers_of_groups {A g : ℕ} {S E : Finset ℕ} {C : ℕ → ℤ} {θ : ℝ} (hg : 0 < g)
    (hpos : ∀ s ∈ a.bands, ∀ k ∈ a.tests, ∀ y ∈ heavy a A S E θ s k, 0 < y.1 ∧ 0 < y.2)
    (hkey : ∀ s ∈ a.bands, ∀ k ∈ a.tests, ∀ y ∈ heavy a A S E θ s k,
      ∃ i ∈ D.keys s k, D.group s k i y)
    (hgeo : ∀ s ∈ a.bands, ∀ k ∈ a.tests, ∀ i ∈ D.keys s k, ∀ y ∈ heavy a A S E θ s k,
      D.group s k i y → stride g y ∈ D.X s k i ∨ ∃ f ∈ D.F s k i, OnLine C (stride g y) f) :
    D.Covers a A g S E C θ := by
  intro s hs k hk y hy
  obtain ⟨i, hi, hgrp⟩ := hkey s hs k hk y hy
  refine ⟨i, hi, hgrp, (hgeo s hs k hk i hi y hy hgrp).imp_left fun hx ↦ ⟨?_, hx⟩⟩
  obtain ⟨hv, he⟩ := hpos s hs k hk y hy
  exact Nat.mul_pos (Nat.mul_pos hg hv) he

theorem hasLines {A g : ℕ} {S E : Finset ℕ} {C : ℕ → ℤ} {θ : ℝ}
    (h : D.Covers a A g S E C θ) :
    (D.book a A g S E θ).HasLines A g S E C (D.lines a) θ := by
  intro s hs k hk y hy hout hrich
  have hy' := mem_heavy.mpr ⟨hy, hrich⟩
  obtain ⟨i, hi, hg, hx | ⟨f, hf, ht⟩⟩ := h s hs k hk y hy'
  · exact (hout ((D.mem_book_exc a).mpr ⟨hy', hx.1, i, hi, hg, hx.2⟩)).elim
  · exact ⟨f, (D.mem_lines a).mpr ⟨s, hs, k, hk, i, hi, hf⟩, ht⟩

/-- No payment for elements of `X` not hit by the actual, positive, heavy coordinates
of this key. In particular an empty group contributes zero, even if its `X` is large. -/
theorem card_exc_le_clipped (A g : ℕ) (S E : Finset ℕ) (θ : ℝ) (s : ι) (k : κ) :
    ((D.book a A g S E θ).exc s k).card ≤
      ∑ i ∈ D.keys s k, ∑ m ∈ (D.charged a A g S E θ s k i).image (stride g), m.divisors.card := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  exact card_le_sum_tau_image g _ fun _ hy ↦ ((D.mem_charged a).mp hy).2.2.1

theorem card_exc_le (A g : ℕ) (S E : Finset ℕ) (θ : ℝ) (s : ι) (k : κ) :
    ((D.book a A g S E θ).exc s k).card ≤ ∑ i ∈ D.keys s k, ∑ m ∈ D.X s k i, m.divisors.card := by
  apply (D.card_exc_le_clipped a A g S E θ s k).trans
  apply sum_le_sum
  intro i _
  apply sum_le_sum_of_subset
  intro m hm
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hm
  exact ((D.mem_charged a).mp hy).2.2.2

def cloudBudget : ℕ :=
  ∑ s ∈ a.bands, (a.probes s).card * ∑ k ∈ a.tests, ∑ i ∈ D.keys s k, ∑ m ∈ D.X s k i, m.divisors.card

theorem cloudCost_le (A g : ℕ) (S E : Finset ℕ) (θ : ℝ) :
    (D.book a A g S E θ).cloudCost ≤ (D.cloudBudget a : ℝ) := by
  let b := D.book a A g S E θ
  have hn : ∑ s ∈ a.bands, ∑ k ∈ a.tests, (b.exc s k).card * (a.probes s).card ≤ D.cloudBudget a := by
    apply sum_le_sum
    intro s _
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (D.card_exc_le a A g S E θ s k)
  change ∑ s ∈ a.bands, ∑ k ∈ a.tests, ((b.exc s k).card : ℝ) * (a.probes s).card ≤ _
  exact_mod_cast hn

/-- A property of all forms of all *active* keys. For example `P f := 0 < f.1`
gives exactly the denominator hypothesis needed by `Book.one_host`. -/
def Every (P : Form → Prop) : Prop :=
  ∀ s ∈ a.bands, ∀ k ∈ a.tests, ∀ i ∈ D.keys s k, ∀ f ∈ D.F s k i, P f

lemma every_iff {P : Form → Prop} : D.Every a P ↔ ∀ f ∈ D.lines a, P f := by
  constructor
  · intro h f hf
    obtain ⟨s, hs, k, hk, i, hi, hf'⟩ := (D.mem_lines a).mp hf
    exact h s hs k hk i hi f hf'
  · intro h s hs k hk i hi f hf
    exact h f ((D.mem_lines a).mpr ⟨s, hs, k, hk, i, hi, hf⟩)

/-- Crosses include forms from *different* keys. A bound only on within-key crosses
would not in general survive the union. The two pivots include the dummy `1`. -/
def OnCrosses (T : Finset ℕ) (P : ℕ → Prop) : Prop :=
  D.Every a fun f ↦ D.Every a fun h ↦
    ∀ q ∈ insert 1 T, ∀ r ∈ insert 1 T, P (crossSize f h q r)

lemma onCrosses_iff {T : Finset ℕ} {P : ℕ → Prop} : D.OnCrosses a T P ↔
    ∀ f ∈ D.lines a, ∀ h ∈ D.lines a, ∀ q ∈ insert 1 T, ∀ r ∈ insert 1 T, P (crossSize f h q r) := by
  simp only [OnCrosses, D.every_iff a]

/-- A common local coordinate box suffices for a *mixed*-key cross-height bound. -/
theorem crosses_of_box {U V Q : ℕ} {T : Finset ℕ}
    (hF : D.Every a fun f ↦ f.1 ≤ U ∧ f.2.natAbs ≤ V) (hQ : ∀ q ∈ insert 1 T, q ≤ Q) :
    D.OnCrosses a T (fun n ↦ n ≤ 2 * U * V * Q^2) := by
  have h := (D.every_iff a).mp hF
  exact (D.onCrosses_iff a).mpr fun f hf f' hf' q hq r hr ↦
    crossSize_le_of_box (h f hf) (h f' hf') (hQ q hq) (hQ r hr)

/-- The existing obstruction, priced with the *sum of local form counts* and a
mixed-key divisor bound. `T` may in particular be the unchanged `a.pool`. -/
theorem obstruction_le (T : Finset ℕ) (K : ℕ) (hK : D.OnCrosses a T fun n ↦ n.divisors.card ≤ K) :
    (obstruction (D.lines a) T).card ≤ (D.formBudget a)^2 * (T.card + 1)^2 * K :=
  (obstruction_bound _ _ K ((D.onCrosses_iff a).mp hK)).trans
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (D.card_lines_le a) 2)))

theorem obstruction_le_of_height (T : Finset ℕ) {H : ℕ} (hH : D.OnCrosses a T (· ≤ H)) :
    (obstruction (D.lines a) T).card ≤ (D.formBudget a)^2 * (T.card + 1)^2 * tauCap H :=
  D.obstruction_le a T _ ((D.onCrosses_iff a).mpr fun f hf h hh q hq r hr ↦
    tau_le_tauCap (((D.onCrosses_iff a).mp hH) f hf h hh q hq r hr))

/-- Direct inputs to the line/cloud/obstruction part of `Book.one_host`. Both outputs
are named definitions, so downstream users retain definitional equality of raw fields. -/
theorem assemble {A g : ℕ} {S E : Finset ℕ} {C : ℕ → ℤ} {θ : ℝ}
    (hc : D.Covers a A g S E C θ) (K : ℕ) (hK : D.OnCrosses a a.pool fun n ↦ n.divisors.card ≤ K) :
    let b := D.book a A g S E θ
    let L := D.lines a
    b.HasLines A g S E C L θ ∧ L.card ≤ D.formBudget a ∧ b.cloudCost ≤ (D.cloudBudget a : ℝ) ∧
      (obstruction L b.pool).card ≤ (D.formBudget a)^2 * (a.pool.card + 1)^2 * K :=
  ⟨D.hasLines a hc, D.card_lines_le a, D.cloudCost_le a A g S E θ, D.obstruction_le a a.pool K hK⟩

end Catalog
end
end Brun18.DelMeso.CloudBook
