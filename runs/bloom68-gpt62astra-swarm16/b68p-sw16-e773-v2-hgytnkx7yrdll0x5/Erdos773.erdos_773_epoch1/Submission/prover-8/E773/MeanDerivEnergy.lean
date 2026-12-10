import Submission.E773.Base

/-!
# Finite derivative energy and reciprocal row lists

All sums are over actual integer translates, not cyclic translates. In a reciprocal row
with signed step `x = 2*n*d`, the physical index of an ordered pair is `(m-l)*x`.
Nonzero indices can be charged to signed divisors; zero indices must be accounted for
separately. The sets of available `m` may depend arbitrarily on the row.
-/

noncomputable section

namespace E773.MeanDerivEnergy

open Finset

/-- The self-derivative energy, normalized by `rootN`, not by `rootBox.card`. -/
def E (Y : ℕ) (v : Wave) (h : ℤ) : ℝ :=
  (∑ z ∈ rootBox Y, ‖v (z+h)‖ ^ 2 * ‖v z‖ ^ 2) / (rootN Y : ℝ)

/-- The form used by `ReciprocalRowsGrid.incEnergy` and the differenced-wave `massSq`. -/
theorem E_eq_massSq (Y : ℕ) (v : Wave) (h : ℤ) :
    E Y v h = massSq Y (fun z ↦ v (z+h) * star (v z)) := by
  simp [E, massSq, mul_pow]

theorem E_nonneg (Y : ℕ) (v : Wave) (h : ℤ) : 0 ≤ E Y v h := by
  unfold E
  positivity

private theorem shift_sum_le {Y : ℕ} {v : Wave} (hv : Supported Y v) (H : Finset ℤ) (z : ℤ) :
    ∑ h ∈ H, ‖v (z+h)‖ ^ 2 ≤ ∑ w ∈ rootBox Y, ‖v w‖ ^ 2 := by
  let S := H.image (z+·)
  calc
    _ = ∑ w ∈ S, ‖v w‖ ^ 2 := (sum_image (f := fun w ↦ ‖v w‖^2) (add_right_injective z).injOn).symm
    _ = ∑ w ∈ S ∩ rootBox Y, ‖v w‖ ^ 2 := by
      apply (sum_subset inter_subset_left ?_).symm
      intro w hw hw'
      have hoff : w ∉ rootBox Y := fun h ↦ hw' (mem_inter.mpr ⟨hw, h⟩)
      simp [hv w hoff]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ ↦ sq_nonneg _)

/-- No size, symmetry or multiplicity hypothesis on the finite set of signed gaps. -/
theorem sum_E_le {Y : ℕ} {v : Wave} (hv : Supported Y v) (H : Finset ℤ) :
    ∑ h ∈ H, E Y v h ≤ (rootN Y : ℝ) * (massSq Y v) ^ 2 := by
  by_cases hN : rootN Y = 0
  · simp [E, massSq, hN]
  have hraw : (∑ h ∈ H, ∑ z ∈ rootBox Y, ‖v (z+h)‖^2 * ‖v z‖^2) ≤
      (∑ z ∈ rootBox Y, ‖v z‖^2)^2 := by
    rw [sum_comm, pow_two, mul_sum]
    apply sum_le_sum
    intro z _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (shift_sum_le hv H z) (sq_nonneg _)
  unfold E massSq
  rw [← sum_div]
  refine (div_le_div_of_nonneg_right hraw (by positivity)).trans_eq ?_
  field_simp [Nat.cast_ne_zero.mpr hN]

/-- A positive energy can only occur at a difference of two points of the root box. -/
theorem E_eq_zero_of_notMem {Y : ℕ} {v : Wave} (hv : Supported Y v) {h : ℤ}
    (ho : h ∉ intBox (2 * rootN Y)) : E Y v h = 0 := by
  unfold E
  rw [sum_eq_zero, zero_div]
  intro z hz
  have hoff : z+h ∉ rootBox Y := by
    intro hzh
    have a := mem_Icc.mp (mem_erase.mp hz).2
    have b := mem_Icc.mp (mem_erase.mp hzh).2
    apply ho
    apply mem_Icc.mpr
    push_cast
    constructor <;> linarith
  simp [hv _ hoff]

private theorem natAbs_le_box {h : ℤ} {k : ℕ} (hh : h ∈ intBox k) : h.natAbs ≤ k := by
  have hb := abs_le.mpr (mem_Icc.mp hh)
  rw [← Int.natCast_natAbs] at hb
  exact_mod_cast hb

/-- Arbitrary labels, including repeated physical values: only maximal fiber size costs. -/
theorem sum_label_le {ι : Type*} {Y : ℕ} {v : Wave} (hv : Supported Y v)
    (A : Finset ι) (k : ι → ℤ) {M : ℕ}
    (hm : ∀ h ∈ A.image k, (A.filter (fun a ↦ k a = h)).card ≤ M) :
    ∑ a ∈ A, E Y v (k a) ≤ (M : ℝ) * ((rootN Y : ℝ) * (massSq Y v)^2) := by
  rw [← sum_fiberwise_of_maps_to' (fun a ha ↦ mem_image_of_mem k ha) (E Y v)]
  calc
    _ ≤ ∑ h ∈ A.image k, (M : ℝ) * E Y v h := by
      apply sum_le_sum
      intro h hh
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm h hh) (E_nonneg _ _ _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_E_le hv _) (by positivity)

/-- Labelled Markov bound at a weak threshold, in division-free form. -/
theorem label_markov {ι : Type*} {Y : ℕ} {v : Wave} (hv : Supported Y v)
    (A : Finset ι) (k : ι → ℤ) {M : ℕ}
    (hm : ∀ h ∈ A.image k, (A.filter (fun a ↦ k a = h)).card ≤ M) (G : ℝ) :
    ((A.filter (fun a ↦ G ≤ E Y v (k a))).card : ℝ) * G ≤
      (M : ℝ) * ((rootN Y : ℝ) * (massSq Y v)^2) := by
  let B := A.filter (fun a ↦ G ≤ E Y v (k a))
  calc
    _ = ∑ _ ∈ B, G := by simp [B]
    _ ≤ ∑ a ∈ B, E Y v (k a) := sum_le_sum fun _ ha ↦ (mem_filter.mp ha).2
    _ ≤ ∑ a ∈ A, E Y v (k a) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ E_nonneg _ _ _)
    _ ≤ _ := sum_label_le hv A k hm

/-- Nonzero high-energy indices. The strict inequality agrees with the row grid's `excluded`. -/
def highGaps (Y : ℕ) (v : Wave) (G : ℝ) : Finset ℤ :=
  (intBox (2 * rootN Y)).filter (fun h ↦ h ≠ 0 ∧ G < E Y v h)

theorem mem_highGaps {Y : ℕ} {v : Wave} (hv : Supported Y v) {G : ℝ} (hG : 0 ≤ G) {h : ℤ} :
    h ∈ highGaps Y v G ↔ h ≠ 0 ∧ G < E Y v h := by
  refine ⟨fun hh ↦ (mem_filter.mp hh).2, fun hh ↦ mem_filter.mpr ⟨?_, hh⟩⟩
  by_contra hn
  exact (not_lt_of_ge hG) ((E_eq_zero_of_notMem hv hn) ▸ hh.2)

theorem highGaps_markov {Y : ℕ} {v : Wave} (hv : Supported Y v) (G : ℝ) :
    ((highGaps Y v G).card : ℝ) * G ≤ (rootN Y : ℝ) * (massSq Y v)^2 := by
  calc
    _ = ∑ _ ∈ highGaps Y v G, G := by simp
    _ ≤ ∑ h ∈ highGaps Y v G, E Y v h :=
      sum_le_sum fun h hh ↦ ((mem_filter.mp hh).2.2 : G < E Y v h).le
    _ ≤ _ := sum_E_le hv _

/-- Signed divisors are needed because `d`, `m-l` and the physical gap may have either sign. -/
def signedDivisors (h : ℤ) : Finset ℤ :=
  h.natAbs.divisors.image (fun j : ℕ ↦ (j : ℤ)) ∪ h.natAbs.divisors.image (fun j : ℕ ↦ -(j : ℤ))

theorem mem_signedDivisors {x h : ℤ} (hh : h ≠ 0) : x ∈ signedDivisors h ↔ x ∣ h := by
  have hn := Int.natAbs_ne_zero.mpr hh
  constructor
  · intro hx
    rcases mem_union.mp hx with hp | hm
    · obtain ⟨n, hd, rfl⟩ := mem_image.mp hp
      exact Int.natCast_dvd.mpr (Nat.mem_divisors.mp hd).1
    · obtain ⟨n, hd, rfl⟩ := mem_image.mp hm
      exact neg_dvd.mpr (Int.natCast_dvd.mpr (Nat.mem_divisors.mp hd).1)
  · intro hd
    have hx := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd, hn⟩
    rcases Int.natAbs_eq x with hp | hm
    · exact mem_union_left _ (mem_image.mpr ⟨_, hx, hp.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_, hx, hm.symm⟩)

theorem card_signedDivisors_le (h : ℤ) : (signedDivisors h).card ≤ 2 * h.natAbs.divisors.card := by
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)

/-- Ordered pair fiber in a single, possibly very sparse, row. -/
def pairFiber (M : Finset ℤ) (x h : ℤ) : Finset (ℤ × ℤ) :=
  (M ×ˢ M).filter (fun p ↦ (p.1 - p.2) * x = h)

theorem pairFiber_card_le (M : Finset ℤ) {x : ℤ} (hx : x ≠ 0) (h : ℤ) :
    (pairFiber M x h).card ≤ M.card := by
  apply card_le_card_of_injOn Prod.fst (fun _ hp ↦ (mem_product.mp (mem_filter.mp hp).1).1)
  intro p hp q hq hpq
  have hs := mul_right_cancel₀ hx ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  apply Prod.ext hpq
  omega

theorem pairFiber_eq_empty {x h : ℤ} (hxd : ¬ x ∣ h) (M : Finset ℤ) : pairFiber M x h = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  apply hxd
  rw [← (mem_filter.mp hp).2]
  exact dvd_mul_left _ _

/-- Summed multiplicity over a family of actual pair lists. `D` bounds the row multiplicity
at each signed divisor `t` of `h`; no global ambient set for the columns is needed. -/
theorem sum_pairFiber_le {ι : Type*} (R : Finset ι) (M : ι → Finset ℤ) (x : ι → ℤ)
    {h : ℤ} (hh : h ≠ 0) {L D : ℕ} (hL : ∀ r ∈ R, (M r).card ≤ L)
    (hD : ∀ t ∈ signedDivisors h, (R.filter (fun r ↦ x r = t)).card ≤ D) :
    (∑ r ∈ R, (pairFiber (M r) (x r) h).card) ≤ 2 * L * D * h.natAbs.divisors.card := by
  let T := signedDivisors h
  let F := fun r ↦ (pairFiber (M r) (x r) h).card
  calc
    ∑ r ∈ R, F r = ∑ t ∈ T, ∑ r ∈ R with x r = t, F r := by
      rw [sum_fiberwise_eq_sum_filter]
      apply (sum_subset (filter_subset _ _) ?_).symm
      intro r hr hr'
      have hxd : ¬ x r ∣ h := fun hd ↦ hr' (mem_filter.mpr ⟨hr, (mem_signedDivisors hh).mpr hd⟩)
      simp [F, pairFiber_eq_empty hxd]
    _ ≤ ∑ _ ∈ T, D * L := by
      apply sum_le_sum
      intro t ht
      have ht0 : t ≠ 0 := by
        intro he
        exact hh (zero_dvd_iff.mp (he ▸ (mem_signedDivisors hh).mp ht))
      calc
        _ ≤ (R.filter (fun r ↦ x r = t)).card • L := by
          apply sum_le_card_nsmul
          intro r hr
          obtain ⟨hrR, hrt⟩ := mem_filter.mp hr
          exact (pairFiber_card_le _ (hrt ▸ ht0) h).trans (hL r hrR)
        _ ≤ _ := Nat.mul_le_mul_right L (hD t ht)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      calc
        _ ≤ (2 * h.natAbs.divisors.card) * (D * L) := Nat.mul_le_mul_right _ (card_signedDivisors_le h)
        _ = _ := by ring

/-- Step of a reciprocal row `(n,d)`; `d` is signed and has no size restriction here. -/
def step (r : ℕ × ℤ) : ℤ := 2 * (r.1 : ℤ) * r.2

private theorem rowAxis_dvd (r : ℕ × ℤ) : r.1 ∣ (step r).natAbs :=
  Int.natCast_dvd.mp ⟨2 * r.2, by unfold step; ring⟩

private theorem step_fiber_card_le {R : Finset (ℕ × ℤ)} {x : ℤ} (hx : x ≠ 0)
    (A : Finset ℕ) (hA : ∀ r ∈ R, step r = x → r.1 ∈ A) :
    (R.filter (fun r ↦ step r = x)).card ≤ A.card := by
  apply card_le_card_of_injOn Prod.fst (fun r hr ↦ hA r (mem_filter.mp hr).1 (mem_filter.mp hr).2)
  rintro ⟨n, d⟩ hr ⟨n', d'⟩ hr' he
  change n = n' at he
  subst n'
  have h1 : 2*(n:ℤ)*d = x := (mem_filter.mp hr).2
  have h2 : 2*(n:ℤ)*d' = x := (mem_filter.mp hr').2
  have hn : 2*(n:ℤ) ≠ 0 := fun h0 ↦ hx (by simpa [h0] using h1.symm)
  rw [mul_left_cancel₀ hn (h1.trans h2.symm)]

theorem step_fiber_divisors (R : Finset (ℕ × ℤ)) {x : ℤ} (hx : x ≠ 0) :
    (R.filter (fun r ↦ step r = x)).card ≤ x.natAbs.divisors.card := by
  apply step_fiber_card_le hx
  intro r _ hr
  exact Nat.mem_divisors.mpr ⟨hr ▸ rowAxis_dvd r, Int.natAbs_ne_zero.mpr hx⟩

/-- A reciprocal physical index costs one free column and at most two divisor choices
(the leading factor two accounts for the sign of the physical step). -/
theorem reciprocal_fiber_divisors (R : Finset (ℕ × ℤ)) (M : ℕ × ℤ → Finset ℤ) {h : ℤ}
    (hh : h ≠ 0) {L : ℕ} (hL : ∀ r ∈ R, (M r).card ≤ L) :
    (∑ r ∈ R, (pairFiber (M r) (step r) h).card) ≤ 2 * L * h.natAbs.divisors.card^2 := by
  simpa only [sq, Nat.mul_assoc] using sum_pairFiber_le R M step hh hL (D := h.natAbs.divisors.card) (by
    intro t ht
    have hd := (mem_signedDivisors hh).mp ht
    have ht0 : t ≠ 0 := fun he ↦ hh (zero_dvd_iff.mp (he ▸ hd))
    exact (step_fiber_divisors R ht0).trans (card_le_card (Nat.divisors_subset_of_dvd
      (Int.natAbs_ne_zero.mpr hh) (Int.natAbs_dvd_natAbs.mpr hd))))

/-- The dyadic palette primes which divide `a`. -/
def primeChoices (Y a : ℕ) : Finset ℕ := (palette Y).filter (fun p ↦ p ∣ a)

/-- A uniform large-prime budget at polynomial scale. Each palette prime `p` has
`Y ≤ 2p ≤ p²`, and the product of all the distinct prime choices divides `a`. -/
theorem card_primeChoices_le {Y a j : ℕ} (ha : a ≠ 0) (haY : a ≤ 2 * Y^j) :
    (primeChoices Y a).card ≤ 2*j+1 := by
  let T := primeChoices Y a
  change T.card ≤ _
  by_contra! hc
  have ht : T.Nonempty := card_pos.mp (by omega)
  let p := T.min' ht
  have hpT : p ∈ T := min'_mem T ht
  have hp := (mem_filter.mp (mem_filter.mp hpT).1).2
  have hp2 : 2 ≤ p := hp.1.two_le
  have hY : Y ≤ p^2 := hp.2.trans (by nlinarith)
  have hd : (∏ t ∈ T, t) ∣ a := prod_primes_dvd a
    (fun t h ↦ Nat.prime_iff.mp (mem_filter.mp (mem_filter.mp h).1).2.1)
    (fun _ h ↦ (mem_filter.mp h).2)
  have hpow : p^(2*j+2) ≤ a := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 2*j+2 ≤ T.card)).trans
    ((pow_card_le_prod T id p (fun t h ↦ T.min'_le t h)).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hd))
  have hbig : 2 * Y^j < p^(2*j+2) := calc
    _ ≤ 2 * (p^2)^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hY _)
    _ < p^2 * (p^2)^j := (Nat.mul_lt_mul_right (by positivity : 0 < (p^2)^j)).mpr (by nlinarith)
    _ = _ := by rw [pow_add, pow_mul]; ac_rfl
  omega

/-- In the `Y^100` root chart, any nonzero physical step of size at most `2N` has
at most **201** preimages `(n,d)` when `n` is in the palette. No sign choice for `d`
remains after `n` and the signed physical step are known. -/
theorem step_fiber_palette {Y : ℕ} (R : Finset (ℕ × ℤ)) (hR : ∀ r ∈ R, r.1 ∈ palette Y)
    {x : ℤ} (hx : x ≠ 0) (hb : x.natAbs ≤ 2 * rootN Y) :
    (R.filter (fun r ↦ step r = x)).card ≤ 201 := by
  refine (step_fiber_card_le hx (primeChoices Y x.natAbs) ?_).trans
    (card_primeChoices_le (j := 100) (Int.natAbs_ne_zero.mpr hx) hb)
  intro r hr hxr
  exact mem_filter.mpr ⟨hR r hr, hxr ▸ rowAxis_dvd r⟩

/-- The actual dependent reciprocal pair-list bound on the prime dyad; only **one**
divisor-count loss, and no density or primeness assumption on the column sets `M r`. -/
theorem reciprocal_fiber_palette {Y : ℕ} (R : Finset (ℕ × ℤ)) (M : ℕ × ℤ → Finset ℤ)
    (hR : ∀ r ∈ R, r.1 ∈ palette Y) {h : ℤ} (hh : h ≠ 0) (hb : h.natAbs ≤ 2 * rootN Y)
    {L : ℕ} (hL : ∀ r ∈ R, (M r).card ≤ L) :
    (∑ r ∈ R, (pairFiber (M r) (step r) h).card) ≤ 402 * L * h.natAbs.divisors.card := by
  convert sum_pairFiber_le R M step hh hL (D := 201) (fun t ht ↦ by
    have hd := (mem_signedDivisors hh).mp ht
    exact step_fiber_palette R hR (fun he ↦ hh (zero_dvd_iff.mp (he ▸ hd)))
      ((Int.natAbs_le_of_dvd_ne_zero hd hh).trans hb)) using 1; ring

/-- Same step on integer-indexed rows, as in the reciprocal-to-ray assembly. -/
def zstep (r : ℤ × ℤ) : ℤ := 2 * r.1 * r.2

/-- The first coordinate of each row is an actual positive palette prime (as an integer). -/
def PaletteRows (Y : ℕ) (R : Finset (ℤ × ℤ)) : Prop :=
  ∀ r ∈ R, ∃ n ∈ palette Y, r.1 = (n : ℤ)

theorem zstep_fiber_palette {Y : ℕ} (R : Finset (ℤ × ℤ)) (hR : PaletteRows Y R)
    {x : ℤ} (hx : x ≠ 0) (hb : x.natAbs ≤ 2 * rootN Y) :
    (R.filter (fun r ↦ zstep r = x)).card ≤ 201 := by
  let f := fun r : ℤ × ℤ ↦ (r.1.toNat, r.2)
  have heq (r : ℤ × ℤ) (hr : r ∈ R) : (r.1.toNat : ℤ) = r.1 := by
    obtain ⟨n, _, hn⟩ := hR r hr
    rw [hn, Int.toNat_natCast]
  apply (card_le_card_of_injOn f (t := (R.image f).filter (fun t ↦ step t = x)) ?_ ?_).trans
    (step_fiber_palette _ ?_ hx hb)
  · intro r hr
    obtain ⟨h, hx'⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨mem_image_of_mem f h, ?_⟩
    simpa only [f, step, zstep, heq r h] using hx'
  · intro r hr s hs hrs
    refine Prod.ext ?_ (show r.2 = s.2 from congrArg (fun p : ℕ × ℤ ↦ p.2) hrs)
    rw [← heq r (mem_filter.mp hr).1, ← heq s (mem_filter.mp hs).1]
    exact_mod_cast (congrArg (fun p : ℕ × ℤ ↦ p.1) hrs : r.1.toNat = s.1.toNat)
  · intro t ht
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
    obtain ⟨n, hn, he⟩ := hR r hr
    simpa [f, he] using hn

theorem reciprocal_fiber_zpalette {Y : ℕ} (R : Finset (ℤ × ℤ)) (M : ℤ × ℤ → Finset ℤ)
    (hR : PaletteRows Y R) {h : ℤ} (hh : h ≠ 0) (hb : h.natAbs ≤ 2 * rootN Y)
    {L : ℕ} (hL : ∀ r ∈ R, (M r).card ≤ L) :
    (∑ r ∈ R, (pairFiber (M r) (zstep r) h).card) ≤ 402 * L * h.natAbs.divisors.card := by
  convert sum_pairFiber_le R M zstep hh hL (D := 201) (fun t ht ↦ by
    have hd := (mem_signedDivisors hh).mp ht
    exact zstep_fiber_palette R hR (fun he ↦ hh (zero_dvd_iff.mp (he ▸ hd)))
      ((Int.natAbs_le_of_dvd_ne_zero hd hh).trans hb)) using 1; ring

/-- The first differencing index, before the reciprocal CS step. -/
def tripleGap (a : ℕ × ℕ × ℤ) : ℤ := 2 * (a.1 : ℤ) * (a.2.1 : ℤ) * a.2.2

/-- With both axes in the palette, *no* divisor-function loss is necessary at the first
energy deletion. Both primes divide `|h|`, after which `d` is forced. -/
theorem triple_fiber_palette {Y : ℕ} (S : Finset (ℕ × ℕ × ℤ))
    (hS : ∀ a ∈ S, a.1 ∈ palette Y ∧ a.2.1 ∈ palette Y)
    {h : ℤ} (hh : h ≠ 0) (hb : h.natAbs ≤ 2 * rootN Y) :
    (S.filter (fun a ↦ tripleGap a = h)).card ≤ 40401 := by
  let P := primeChoices Y h.natAbs
  let f := fun a : ℕ × ℕ × ℤ ↦ (a.1, a.2.1)
  have hP : P.card ≤ 201 := card_primeChoices_le (j := 100) (Int.natAbs_ne_zero.mpr hh) hb
  calc
    _ ≤ (P ×ˢ P).card := by
      apply card_le_card_of_injOn f
      · intro a ha
        obtain ⟨haS, he⟩ := mem_filter.mp ha
        obtain ⟨hm, hn⟩ := hS a haS
        apply mem_product.mpr
        constructor
        · refine mem_filter.mpr ⟨hm, Int.natCast_dvd.mp ⟨2 * (a.2.1 : ℤ) * a.2.2, ?_⟩⟩
          rw [← he]; unfold tripleGap; ring
        · refine mem_filter.mpr ⟨hn, Int.natCast_dvd.mp ⟨2 * (a.1 : ℤ) * a.2.2, ?_⟩⟩
          rw [← he]; unfold tripleGap; ring
      · rintro ⟨m, n, d⟩ ha ⟨m', n', d'⟩ ha' hpair
        change (m, n) = (m', n') at hpair
        cases hpair
        have hd : 2 * (m : ℤ) * (n : ℤ) * d = h := (mem_filter.mp ha).2
        have hd' : 2 * (m : ℤ) * (n : ℤ) * d' = h := (mem_filter.mp ha').2
        have hmn : 2 * (m : ℤ) * (n : ℤ) ≠ 0 := fun hz ↦ hh (by simpa [hz] using hd.symm)
        rw [mul_left_cancel₀ hmn (hd.trans hd'.symm)]
    _ ≤ _ := by rw [card_product]; exact Nat.mul_le_mul hP hP

theorem triple_markov {Y : ℕ} {v : Wave} (hv : Supported Y v) (S : Finset (ℕ × ℕ × ℤ))
    (hS : ∀ a ∈ S, a.1 ∈ palette Y ∧ a.2.1 ∈ palette Y) {G : ℝ} (hG : 0 < G) :
    ((S.filter (fun a ↦ tripleGap a ≠ 0 ∧ G ≤ E Y v (tripleGap a))).card : ℝ) * G ≤
      40401 * ((rootN Y : ℝ) * (massSq Y v)^2) := by
  let B := S.filter (fun a ↦ tripleGap a ≠ 0 ∧ G ≤ E Y v (tripleGap a))
  calc
    _ = ∑ _ ∈ B, G := by simp [B]
    _ ≤ ∑ a ∈ B, E Y v (tripleGap a) := sum_le_sum fun _ ha ↦ (mem_filter.mp ha).2.2
    _ ≤ _ := sum_label_le hv B tripleGap (M := 40401) (by
      intro h hh
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hh
      have h0 := (mem_filter.mp ha).2.1
      have hp := hG.trans_le (mem_filter.mp ha).2.2
      have hb : tripleGap a ∈ intBox (2 * rootN Y) := by
        by_contra hn
        exact hp.ne' (E_eq_zero_of_notMem hv hn)
      exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (triple_fiber_palette S hS h0 (natAbs_le_box hb)))

/-- The entire row list discarded by the reciprocal grid; unlike `highGaps`, this includes
high-energy diagonal pairs. -/
def excluded (Y : ℕ) (v : Wave) (M : Finset ℤ) (x : ℤ) (G : ℝ) : Finset (ℤ × ℤ) :=
  (M ×ˢ M).filter (fun p ↦ G < E Y v ((p.1 - p.2) * x))

theorem excluded_card_le {Y : ℕ} {v : Wave} (hv : Supported Y v) (M : Finset ℤ) {x : ℤ}
    (hx : x ≠ 0) {G : ℝ} (hG : 0 ≤ G) : (excluded Y v M x G).card ≤
      M.card + ∑ h ∈ highGaps Y v G, (pairFiber M x h).card := by
  let k := fun p : ℤ × ℤ ↦ (p.1 - p.2)*x
  have hs : excluded Y v M x G ⊆ pairFiber M x 0 ∪ (M ×ˢ M).filter (fun p ↦ k p ∈ highGaps Y v G) := by
    intro p hp
    obtain ⟨hm, he⟩ := mem_filter.mp hp
    by_cases hz : k p = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hm, hz⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm, (mem_highGaps hv hG).mpr ⟨hz, he⟩⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  exact hc.trans (Nat.add_le_add (pairFiber_card_le _ hx _) (sum_card_fiberwise_eq_card_filter
    (M ×ˢ M) (highGaps Y v G) k).symm.le)

/-- Fubini with the genuine (row-dependent) pair fibers. Diagonals cost at most one copy of
each column list, regardless of how large `E₀` is. -/
theorem sum_excluded_le {ι : Type*} {Y : ℕ} {v : Wave} (hv : Supported Y v) (R : Finset ι)
    (M : ι → Finset ℤ) (x : ι → ℤ) (hx : ∀ r ∈ R, x r ≠ 0) {G : ℝ} (hG : 0 ≤ G) :
    (∑ r ∈ R, (excluded Y v (M r) (x r) G).card) ≤ (∑ r ∈ R, (M r).card) +
      ∑ h ∈ highGaps Y v G, ∑ r ∈ R, (pairFiber (M r) (x r) h).card := by
  calc
    _ ≤ ∑ r ∈ R, ((M r).card + ∑ h ∈ highGaps Y v G, (pairFiber (M r) (x r) h).card) :=
      sum_le_sum fun r hr ↦ excluded_card_le hv _ (hx r hr) hG
    _ = _ := by rw [sum_add_distrib, sum_comm (s := R) (t := highGaps Y v G)]

/-- Cleared-threshold aggregate Markov estimate. A multiplicity bound is needed only at
*nonzero high-energy indices*, not at zero or arbitrarily large integer indices. -/
theorem sum_excluded_markov {ι : Type*} {Y : ℕ} {v : Wave} (hv : Supported Y v) (R : Finset ι)
    (M : ι → Finset ℤ) (x : ι → ℤ) (hx : ∀ r ∈ R, x r ≠ 0) {G : ℝ} (hG : 0 ≤ G) {D : ℕ}
    (hD : ∀ h ∈ highGaps Y v G, (∑ r ∈ R, (pairFiber (M r) (x r) h).card) ≤ D) :
    ((∑ r ∈ R, (excluded Y v (M r) (x r) G).card : ℕ) : ℝ) * G ≤
      ((∑ r ∈ R, (M r).card : ℕ) : ℝ) * G + (D : ℝ) * ((rootN Y : ℝ) * (massSq Y v)^2) := by
  have hbad := (sum_excluded_le hv R M x hx hG).trans (Nat.add_le_add_left
    (sum_le_card_nsmul (highGaps Y v G) _ D hD) _)
  change (∑ r ∈ R, (excluded Y v (M r) (x r) G).card) ≤
    (∑ r ∈ R, (M r).card) + (highGaps Y v G).card * D at hbad
  have hr : ((∑ r ∈ R, (excluded Y v (M r) (x r) G).card : ℕ) : ℝ) ≤
    ((∑ r ∈ R, (M r).card : ℕ) : ℝ) + ((highGaps Y v G).card : ℝ) * D := by exact_mod_cast hbad
  have h1 := mul_le_mul_of_nonneg_right hr hG
  have h2 := mul_le_mul_of_nonneg_left (highGaps_markov hv G) (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  linarith only [h1, h2]

/-- Finite, deterministic divisor budget. A caller with a subpower estimate can use any
larger bound, without computing this maximum. -/
def tauCap (Y : ℕ) : ℕ := (range (2 * rootN Y + 1)).sup (fun a ↦ a.divisors.card)

theorem divisors_card_le_tauCap {Y a : ℕ} (ha : a ≤ 2 * rootN Y) : a.divisors.card ≤ tauCap Y :=
  le_sup (f := fun a : ℕ ↦ a.divisors.card) (mem_range.mpr (by omega : a < 2 * rootN Y + 1))

/-- Exception bound with no prime hypothesis or size bound on `(n,d)` (rows of zero step
are not admissible). If `τ ≤ T`, this costs `2 L T²` rather than the size of the row box. -/
theorem reciprocal_markov_divisors {Y : ℕ} {v : Wave} (hv : Supported Y v)
    (R : Finset (ℕ × ℤ)) (M : ℕ × ℤ → Finset ℤ) (hx : ∀ r ∈ R, step r ≠ 0) {G : ℝ} (hG : 0 ≤ G)
    {L T : ℕ} (hL : ∀ r ∈ R, (M r).card ≤ L) (hT : ∀ a ≤ 2 * rootN Y, a.divisors.card ≤ T) :
    ((∑ r ∈ R, (excluded Y v (M r) (step r) G).card : ℕ) : ℝ) * G ≤
      ((∑ r ∈ R, (M r).card : ℕ) : ℝ) * G + ((2*L*T^2 : ℕ) : ℝ) * ((rootN Y : ℝ)*(massSq Y v)^2) := by
  apply sum_excluded_markov hv R M step hx hG
  intro h hh
  obtain ⟨hb, hn, _⟩ := mem_filter.mp hh
  exact (reciprocal_fiber_divisors R M hn hL).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hT h.natAbs (natAbs_le_box hb)) _))

/-- Aggregate exception count for the actual integer-indexed reciprocal rows. On the
prime palette the off-diagonal multiplicity is `402 L T`, with only one divisor budget. -/
theorem reciprocal_markov {Y : ℕ} {v : Wave} (hv : Supported Y v) (R : Finset (ℤ × ℤ))
    (M : ℤ × ℤ → Finset ℤ) (hR : PaletteRows Y R) (hx : ∀ r ∈ R, zstep r ≠ 0) {G : ℝ} (hG : 0 ≤ G)
    {L T : ℕ} (hL : ∀ r ∈ R, (M r).card ≤ L) (hT : ∀ a ≤ 2 * rootN Y, a.divisors.card ≤ T) :
    ((∑ r ∈ R, (excluded Y v (M r) (zstep r) G).card : ℕ) : ℝ) * G ≤
      ((∑ r ∈ R, (M r).card : ℕ) : ℝ) * G + ((402*L*T : ℕ) : ℝ) * ((rootN Y : ℝ)*(massSq Y v)^2) := by
  apply sum_excluded_markov hv R M zstep hx hG
  intro h hh
  obtain ⟨hb, hn, _⟩ := mem_filter.mp hh
  exact (reciprocal_fiber_zpalette R M hR hn (natAbs_le_box hb) hL).trans
    (Nat.mul_le_mul_left _ (hT h.natAbs (natAbs_le_box hb)))

/-- Cleared natural-number budget for the reciprocal row pruning input. For row density
`U ≤ K #R`, mass square at most `A`, and divisor cap `T`, it suffices that
`Y ≥ 8P` and `G ≥ 3216 P K T A²` with `G > 0`. No restrictions on the sizes of the
nonzero `d`, no frequency or Wigner hypotheses, and no lower bound on individual row sizes.
Use `T := tauCap Y` and `fun _ ↦ divisors_card_le_tauCap` for an unconditional finite cap. -/
theorem reciprocal_budget {Y P K T A G : ℕ} {v : Wave} (hv : Supported Y v)
    (hmass : massSq Y v ≤ (A : ℝ)) (R : Finset (ℤ × ℤ)) (M : ℤ × ℤ → Finset ℤ)
    (hR : PaletteRows Y R) (hd : ∀ r ∈ R, r.2 ≠ 0) (hM : ∀ r ∈ R, M r ⊆ Icc (0 : ℤ) (Y : ℤ))
    (hrich : longU Y ≤ K * R.card) (hT : ∀ a ≤ 2 * rootN Y, a.divisors.card ≤ T)
    (hY : 0 < Y) (hsize : 8 * P ≤ Y) (hG : 0 < G) (hbudget : 3216*P*K*T*A^2 ≤ G) :
    2 * P * (∑ r ∈ R, (excluded Y v (M r) (zstep r) G).card) ≤ Y^2 * R.card := by
  have hx (r) (hr : r ∈ R) : zstep r ≠ 0 := by
    obtain ⟨p, hp, he⟩ := hR r hr
    have hp' := (mem_filter.mp hp).2.1.ne_zero
    exact (by simpa only [zstep, he] using
      mul_ne_zero (mul_ne_zero (by decide : (2 : ℤ) ≠ 0) (Int.natCast_ne_zero.mpr hp')) (hd r hr))
  have hL (r) (hr : r ∈ R) : (M r).card ≤ 2*Y := calc
    _ ≤ (Icc (0 : ℤ) (Y : ℤ)).card := card_le_card (hM r hr)
    _ = Y+1 := by simp [Int.card_Icc]
    _ ≤ _ := by omega
  have hm0 : 0 ≤ massSq Y v := by unfold massSq; positivity
  have hcap := pow_le_pow_left₀ hm0 hmass 2
  let B := ∑ r ∈ R, (excluded Y v (M r) (zstep r) G).card
  let C := ∑ r ∈ R, (M r).card
  have hraw := reciprocal_markov hv R M hR hx (Nat.cast_nonneg G) hL hT
  have hbound : B*G ≤ C*G + (402*(2*Y)*T) * (rootN Y * A^2) := by
    exact_mod_cast (hraw.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (rootN Y)))
        (Nat.cast_nonneg (402*(2*Y)*T))) _))
  have hc : C ≤ R.card * (2*Y) := sum_le_card_nsmul R _ _ hL
  have hdiag : 4*P*C ≤ Y^2 * R.card := calc
    _ ≤ 4*P*(R.card*(2*Y)) := Nat.mul_le_mul_left _ hc
    _ = (8*P)*(Y*R.card) := by ring
    _ ≤ Y*(Y*R.card) := Nat.mul_le_mul_right _ hsize
    _ = _ := by ring
  have hN : rootN Y = Y * longU Y := by rw [rootN, longU, show 100=99+1 by decide, pow_succ, mul_comm]
  have herr : 4*P*((402*(2*Y)*T)*(rootN Y*A^2)) ≤ G*(Y^2*R.card) := calc
    _ = (3216*P*T*A^2*Y^2) * longU Y := by rw [hN]; ring
    _ ≤ (3216*P*T*A^2*Y^2) * (K*R.card) := Nat.mul_le_mul_left _ hrich
    _ = (3216*P*K*T*A^2)*(Y^2*R.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hbudget
  change 2*P*B ≤ _
  apply Nat.le_of_mul_le_mul_left (c := 2*G) _ (by omega)
  nlinarith only [Nat.mul_le_mul_left (4*P) hbound, Nat.mul_le_mul_left G hdiag, herr]

end E773.MeanDerivEnergy
