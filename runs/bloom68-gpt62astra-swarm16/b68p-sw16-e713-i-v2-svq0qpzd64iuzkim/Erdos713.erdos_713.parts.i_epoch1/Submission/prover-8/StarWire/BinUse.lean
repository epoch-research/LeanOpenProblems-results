import Submission.StarWire.BinScalars

/-!
# Applying the density test to an original-degree bin

`eventually_window` gives one host-order threshold, uniform in the atom and state types,
selected bin, degrees, and loads. `Window.of_bin` uses exactly the selected mass, the
two image-card bounds and the per-state bounds from `BinFind.exists_bin`. The load
hypotheses are on **original** fibres and only above the trim floor. Its `Certificate`
gives the degree/load caps on the actual finset subtypes, and the denominator-free
`Nat.card` inequality, without any trace, blocker, or bad-route definitions.

In `hitX m a`, label `a` is exposed *arriving at the left state* of `m` (opposite
state labels or traversed footprint); `hitY` is the other direction. The cost takes
arguments in the same order `DX DY tY tX` as `WireConflict.Bip.cost`.
-/

noncomputable section
open Filter Finset
open scoped Classical

namespace Erdos713.BinUse

/-- The coefficient of the trace comparison at half-length `j = k+1`. -/
def cost (j b DX DY tY tX : ℕ) : ℕ :=
  (4 * (2*j+1))^2 * j * b * max (DX*tY) (DY*tX)

theorem cost_eq (j b DX DY tY tX : ℕ) :
    cost j b DX DY tY tX = 16*(2*j+1)^2*j*b*max (DX*tY) (DY*tX) := by
  unfold cost
  ring

/-- A numerical host order that works for *every* bin with relative load at most `r`.
`E` counts original atoms; `m`, `x`, `y` are cardinalities **after** restriction. -/
structure Window (p j b n : ℕ) (δ r : ℝ) : Prop where
  density_pos : 0 < δ
  rate_nonneg : 0 ≤ r
  test {E m x y DX DY tY tX : ℕ} :
    0 < E → E ≤ n^p → x+y ≤ n^6 →
    δ * (E : ℝ) ≤ 2*(1+(Nat.log 2 E : ℝ))^2*(m : ℝ) →
    x*DX ≤ 2*E → y*DY ≤ 2*E →
    (tX : ℝ) ≤ DX*r → (tY : ℝ) ≤ DY*r →
    (x+y)*(x*y*cost j b DX DY tY tX)^j < m^(2*j)

/-- Fixed multiplicative losses `K` are allowed in the per-state load bounds.
There is no assumption on the existence, positivity or monotonicity of a chosen bin
*sequence*. In particular the choice of the bad family may depend on `n`. -/
theorem eventually_window (p b : ℕ) {j : ℕ} (hj : 1000 ≤ j) {δ η K : ℝ}
    (hδ : 0 < δ) (hη : 0.01 ≤ η) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, Window p j b n δ (K * (n : ℝ)^(-η)) := by
  let C : ℝ := ((4*(2*j+1))^2*j*b : ℕ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  filter_upwards [BinScalars.eventually_bin_power_lt p hj hδ hη
    (show 0 ≤ 4*C*K by positivity)] with n hn
  refine ⟨hδ, by positivity, ?_⟩
  intro E m x y DX DY tY tX hE hpoly horder hmass hx hy htX htY
  let r := K*(n : ℝ)^(-η)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hcross : ((max (DX*tY) (DY*tX) : ℕ) : ℝ) ≤ DX*DY*r := by
    rw [Nat.cast_max, Nat.cast_mul, Nat.cast_mul]
    apply max_le
    · simpa only [r, mul_assoc] using mul_le_mul_of_nonneg_left htY (Nat.cast_nonneg (α := ℝ) DX)
    · simpa only [r, mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left htX (Nat.cast_nonneg (α := ℝ) DY)
  have hxy : ((x : ℝ)*DX)*((y : ℝ)*DY) ≤ (2*(E : ℝ))*(2*(E : ℝ)) :=
    mul_le_mul (by exact_mod_cast hx) (by exact_mod_cast hy) (by positivity) (by positivity)
  have hB : ((x*y*cost j b DX DY tY tX : ℕ) : ℝ) ≤ 4*C*K*E*E*(n : ℝ)^(-η) := calc
    _ = (x : ℝ)*y*(C*(max (DX*tY) (DY*tX) : ℕ)) := by simp only [cost, C, Nat.cast_mul]
    _ ≤ (x : ℝ)*y*(C*(DX*DY*r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcross hC) (by positivity)
    _ = ((x : ℝ)*DX*((y : ℝ)*DY))*(C*r) := by ring
    _ ≤ (2*(E : ℝ)*(2*(E : ℝ)))*(C*r) := mul_le_mul_of_nonneg_right hxy (mul_nonneg hC hr)
    _ = _ := by dsimp [r]; ring
  have hR : δ^2*E*E / (64*(1+(Nat.log 2 E : ℝ))^4) ≤ (m : ℝ)^2 := by
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ = (δ*(E : ℝ))^2 := by ring
      _ ≤ (2*(1+(Nat.log 2 E : ℝ))^2*m)^2 := pow_le_pow_left₀ (by positivity) hmass 2
      _ = 4*((m : ℝ)^2*(1+(Nat.log 2 E : ℝ))^4) := by ring
      _ ≤ 64*((m : ℝ)^2*(1+(Nat.log 2 E : ℝ))^4) := by gcongr; norm_num
      _ = _ := by ring
  have he : 0 < (E : ℝ) := by exact_mod_cast hE
  have h := hn hpoly horder he he (Nat.cast_nonneg _) hB hR
  rw [← pow_mul] at h
  exact_mod_cast h

/-- The common case with no extra constant in the polynomial decay. -/
theorem eventually_window_one (p b : ℕ) {j : ℕ} (hj : 1000 ≤ j) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0.01 ≤ η) :
    ∀ᶠ n : ℕ in atTop, Window p j b n δ ((n : ℝ)^(-η)) := by
  simpa only [one_mul] using eventually_window p b hj hδ hη (K := 1) zero_le_one

variable {M X Y L : Type*}

/-- A shore type after restriction; isolated ambient states do not contribute. -/
abbrev Shore [DecidableEq X] (S : Finset M) (f : M → X) := ↥(S.image f)

/-- The actual incidence map on finset subtypes. -/
def endpoint [DecidableEq X] (S : Finset M) (f : M → X) (m : S) : Shore S f :=
  ⟨f m, mem_image_of_mem f m.property⟩

/-- These two transparent counts are stated on the *original* atoms. In particular
`degree E f x` unfolds to the defining expression for `BinFind.deg E f x`. -/
abbrev degree [DecidableEq X] (E : Finset M) (f : M → X) (x : X) : ℕ :=
  (E.filter fun m => f m = x).card

abbrev incoming [DecidableEq X] (E : Finset M) (f : M → X) (hit : M → L → Prop)
    (x : X) (a : L) : ℕ :=
  (E.filter fun m => f m = x ∧ hit m a).card

/-- A per-label hypothesis, required only at supported states above the trim floor.
No finiteness or count of the label alphabet is used. -/
def SmallLoads [DecidableEq X] [Fintype X] (E : Finset M) (f : M → X)
    (hit : M → L → Prop) (δ r : ℝ) : Prop :=
  ∀ x ∈ E.image f, δ*(E.card : ℝ) ≤ 4*(Fintype.card X : ℝ)*degree E f x →
    ∀ a, (incoming E f hit x a : ℝ) ≤ degree E f x * r

/-- Downward rounding gives actual integral load bounds without a `+1` loss. -/
def cap (D : ℕ) (r : ℝ) : ℕ := ⌊(D : ℝ)*r⌋₊

/-- Transport a filtered count on a bin into any original filter containing it. -/
theorem restrict_count_le {E S : Finset M} (hSE : S ⊆ E) {P : S → Prop} {Q : M → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ m : S, P m → Q m.val) :
    ((univ : Finset S).filter P).card ≤ (E.filter Q).card :=
  card_le_card_of_injOn Subtype.val
    (fun m hm => mem_filter.mpr ⟨hSE m.property, h m (mem_filter.mp hm).2⟩)
    Subtype.val_injective.injOn

/-- The two kinds of count needed on one restricted shore. -/
structure SideCaps [DecidableEq X] (S : Finset M) (f : M → X) (hit : M → L → Prop)
    (D t : ℕ) : Prop where
  deg : ∀ x : Shore S f, ((univ : Finset S).filter fun m => endpoint S f m = x).card ≤ D
  load : ∀ (x : Shore S f) (a : L), ((univ : Finset S).filter fun m =>
    endpoint S f m = x ∧ hit m.val a).card ≤ t

/-- Transport original state estimates to uniform degree and load caps on `S`. -/
theorem sideCaps_of_bin [DecidableEq X] [Fintype X] {E S : Finset M} (f : M → X)
    (hit : M → L → Prop) {δ r : ℝ} {D : ℕ} (hSE : S ⊆ E) (hr : 0 ≤ r)
    (hside : ∀ x ∈ S.image f,
      δ*(E.card : ℝ) ≤ 4*(Fintype.card X : ℝ)*degree E f x ∧ degree E f x ≤ D)
    (hsmall : SmallLoads E f hit δ r) : SideCaps S f hit D (cap D r) := by
  constructor
  · intro x
    exact (restrict_count_le hSE (Q := fun m => f m = x.val)
      (fun _ he => congrArg Subtype.val he)).trans (hside x.val x.property).2
  · intro x a
    obtain ⟨hhigh, hdeg⟩ := hside x.val x.property
    have hsub := restrict_count_le hSE
      (P := fun m : S => endpoint S f m = x ∧ hit m.val a)
      (Q := fun m => f m = x.val ∧ hit m a)
      (fun _ he => ⟨congrArg Subtype.val he.1, he.2⟩)
    apply hsub.trans (Nat.le_floor _)
    exact (hsmall x.val (image_mono f hSE x.property) hhigh a).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg) hr)

/-- All the cardinal and degree/load hypotheses for the density criterion on a
selected bin. For `hitY m a` use `a ∈ vx (f m) ∪ foot m`, and interchange for `hitX`.
Only tag-budget/disjointness and bad-route transport remain in the caller. -/
structure Certificate [DecidableEq X] [DecidableEq Y] (S : Finset M) (f : M → X) (g : M → Y)
    (hitX hitY : M → L → Prop) (j b DX DY tY tX : ℕ) : Prop where
  edges_nonempty : Nonempty ↥S
  left : SideCaps S f hitX DX tX
  right : SideCaps S g hitY DY tY
  density : (Nat.card (Shore S f) + Nat.card (Shore S g)) *
    (Nat.card (Shore S f) * Nat.card (Shore S g) * cost j b DX DY tY tX)^j <
    (Nat.card ↥S)^(2*j)

/-- Use `hSE := hSB.trans hBE` for a bin selected in a bad subset `B ⊆ E`. Only the
cardinality of the *selected* image sum is needed, so an upper bound on the whole
ambient-state sum can also be used (via `Finset.card_le_univ` on each shore).
Neither the original atom type nor the label type needs to be finite. -/
theorem Window.of_bin [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    {p j b n DX DY : ℕ} {δ r : ℝ} (w : Window p j b n δ r)
    {E S : Finset M} (f : M → X) (g : M → Y) (hitX hitY : M → L → Prop)
    (hE : 0 < E.card) (hSE : S ⊆ E) (hpoly : E.card ≤ n^p)
    (horder : (S.image f).card + (S.image g).card ≤ n^6)
    (hmass : δ*(E.card : ℝ) ≤ 2*(1+(Nat.log 2 E.card : ℝ))^2*(S.card : ℝ))
    (hx : (S.image f).card*DX ≤ 2*E.card) (hy : (S.image g).card*DY ≤ 2*E.card)
    (hleft : ∀ x ∈ S.image f,
      δ*(E.card : ℝ) ≤ 4*(Fintype.card X : ℝ)*degree E f x ∧ degree E f x ≤ DX)
    (hright : ∀ y ∈ S.image g,
      δ*(E.card : ℝ) ≤ 4*(Fintype.card Y : ℝ)*degree E g y ∧ degree E g y ≤ DY)
    (hX : SmallLoads E f hitX δ r) (hY : SmallLoads E g hitY δ r) :
    Certificate S f g hitX hitY j b DX DY (cap DY r) (cap DX r) := by
  have hm : 0 < S.card := by
    by_contra! hz
    have hz' : S.card = 0 := Nat.eq_zero_of_le_zero hz
    rw [hz', Nat.cast_zero, mul_zero] at hmass
    exact (mul_pos w.density_pos (by exact_mod_cast hE)).not_ge hmass
  refine ⟨(card_pos.mp hm).coe_sort,
    sideCaps_of_bin f hitX hSE w.rate_nonneg hleft hX,
    sideCaps_of_bin g hitY hSE w.rate_nonneg hright hY, ?_⟩
  have hcap (D : ℕ) : (cap D r : ℝ) ≤ D*r := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) w.rate_nonneg)
  simpa only [Shore, Nat.card_eq_fintype_card, Fintype.card_coe] using
    w.test hE hpoly horder hmass hx hy (hcap DX) (hcap DY)

end Erdos713.BinUse
