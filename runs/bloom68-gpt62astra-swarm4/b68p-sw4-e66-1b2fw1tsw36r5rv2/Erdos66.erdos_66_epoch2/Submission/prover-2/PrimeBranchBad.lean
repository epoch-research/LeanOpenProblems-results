import Submission.PrimeGridSeparator
import Submission.E66Parabola

/-!
# Actual bad roots in a fixed parabola chart

`BadLeft col a d X Y` tests colors on the normalized first coordinates `x/a`
of two **distinct members of the actual fiber**, not on arbitrarily chosen
square roots. `BadRight` tests their companions `(X-x)/d`. Fixing a nonzero
slope sum `h` gives a common center and (unless the fiber is degenerate) a
common direction for all these tests. The endpoints may query different rows
of the same larger slope grid.
-/

open Filter E66Parabola
open scoped Classical

namespace PrimeColor

variable {F κ : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Two distinct solutions of the field equation with equal normalized left colors. -/
def BadLeft (col : F → κ) (a d X Y : F) : Prop :=
  ∃ x ∈ fiber a d X Y, ∃ y ∈ fiber a d X Y, x ≠ y ∧ col (x/a) = col (y/a)

/-- Same test on the normalized right inputs of the two solutions. -/
def BadRight (col : F → κ) (a d X Y : F) : Prop :=
  ∃ x ∈ fiber a d X Y, ∃ y ∈ fiber a d X Y, x ≠ y ∧ col ((X-x)/d) = col ((X-y)/d)

/-- A double solution cannot be a witness for a bad pair. -/
theorem BadLeft.discr_ne_zero {col : F → κ} {a d X Y : F} (hbad : BadLeft col a d X Y)
    (ha : a ≠ 0) (hd : d ≠ 0) (hh : a+d ≠ 0) : discr (a+d) X Y ≠ 0 := by
  obtain ⟨x, hx, y, hy, hxy, _⟩ := hbad
  intro h0
  apply hxy ((div_left_inj' ha).mp ?_)
  exact (normalized_eq_of_discr_zero ha hd hh (mem_fiber.mp hx) h0).trans
    (normalized_eq_of_discr_zero ha hd hh (mem_fiber.mp hy) h0).symm

/-- A true collision forces equality of colors on the two opposite branches,
regardless of which root is listed first. -/
theorem BadLeft.antipodal {col : F → κ} {a d X Y u v Z : F} (hbad : BadLeft col a d X Y)
    (ha : a ≠ 0) (hd : d ≠ 0) (hh : a+d ≠ 0)
    (hu : u^2 = (quadraticChar F a : F)*a) (hv : v^2 = (quadraticChar F d : F)*d)
    (hZ : Z^2 = (quadraticChar F (discr (a+d) X Y) : F) * discr (a+d) X Y / (a+d)^2) :
    col (X/(a+d) + (v/u)*Z) = col (X/(a+d) - (v/u)*Z) := by
  have hD := hbad.discr_ne_zero ha hd hh
  obtain ⟨x, hx, y, hy, hxy, hc⟩ := hbad
  have hy' := normalized_reflect ha hd hh (mem_fiber.mp hx) (mem_fiber.mp hy) hxy
  rcases branch_signed ha hd hh hD hu hv hZ (mem_fiber.mp hx) with h | h
  · have hy'' : y/a = X/(a+d) - (v/u)*Z := by rw [hy', h]; ring
    simpa only [h, hy''] using hc
  · have hy'' : y/a = X/(a+d) + (v/u)*Z := by rw [hy', h]; ring
    simpa only [h, hy''] using hc.symm

/-- Swapping the two graphs and taking the companion `X-x` identifies right
collisions with left collisions. -/
theorem badRight_iff_swap {col : F → κ} {a d X Y : F} :
    BadRight col a d X Y ↔ BadLeft col d a X Y := by
  have swap {u v x : F} (hx : x ∈ fiber u v X Y) : X-x ∈ fiber v u X Y := by
    simpa only [mem_fiber, sub_sub_cancel, add_comm] using hx
  constructor
  · rintro ⟨x, hx, y, hy, hxy, hc⟩
    exact ⟨X-x, swap hx, X-y, swap hy, fun he ↦ hxy (sub_right_inj.mp he), hc⟩
  · rintro ⟨x, hx, y, hy, hxy, hc⟩
    exact ⟨X-x, swap hx, X-y, swap hy, fun he ↦ hxy (sub_right_inj.mp he),
      by simpa only [sub_sub_cancel] using hc⟩

variable [DecidableEq κ] {m b : ℕ} {col : F → κ} {r : Fin m → F}

omit [Fintype F] [DecidableEq F] in
/-- Reindex by any finite test set; injectivity is required only for those
labels actually being counted. -/
private theorem card_le_of_collisions (hsep : SeparatesRatios b col r) {τ : Type*}
    (T : Finset τ) (pair : τ → Fin m × Fin m) {c Z : F} (hZ : Z ≠ 0)
    (hi : Set.InjOn (fun t ↦ r (pair t).2 / r (pair t).1) T)
    (hc : ∀ t ∈ T, col (c + (r (pair t).2 / r (pair t).1) * Z) =
      col (c - (r (pair t).2 / r (pair t).1) * Z)) : T.card ≤ 2*b-1 := by
  classical
  let S := T.image pair
  have hinj : Set.InjOn (fun ij : Fin m × Fin m ↦ r ij.2 / r ij.1) S := by
    intro ij hij ij' hij' he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hij
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hij'
    exact congrArg pair (hi ht ht' he)
  refine (Finset.card_le_card_of_injOn pair ?_ ?_).trans (hsep c Z hZ S hinj)
  · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem pair ht, hc t ht⟩
  · intro t ht t' ht' he; exact hi ht ht' (congrArg (fun ij : Fin m × Fin m ↦ r ij.2 / r ij.1) he)

/-- Count actual bad labels in one chart, allowing different left and right
rows in the master grid. It suffices for either the squared coefficients or
the left slopes to distinguish the labels. Solvability is read from the fiber
itself; no common sign, ordering or choice of roots of its equations is an input. -/
theorem SeparatesRatios.card_bad_left (hsep : SeparatesRatios b col r)
    (hns : quadraticChar F (-1) = -1) (a : Fin m → F) (ha : ∀ i, a i ≠ 0)
    (hr : ∀ i, r i^2 = (quadraticChar F (a i) : F) * a i)
    {τ : Type*} (S : Finset τ) (I J : τ → Fin m) {h X Y : F} (hh : h ≠ 0)
    (hsum : ∀ t ∈ S, a (I t) + a (J t) = h)
    (hinj : Set.InjOn (fun t ↦ (r (J t) / r (I t))^2) S ∨ Set.InjOn (fun t ↦ a (I t)) S) :
    (S.filter fun t ↦ BadLeft col (a (I t)) (a (J t)) X Y).card ≤ 2*b-1 := by
  classical
  let B := S.filter fun t ↦ BadLeft col (a (I t)) (a (J t)) X Y
  change B.card ≤ _
  rcases B.eq_empty_or_nonempty with he | ⟨t₀, ht₀⟩
  · simp [he]
  have mem {t} (ht : t ∈ B) : t ∈ S ∧ BadLeft col (a (I t)) (a (J t)) X Y :=
    Finset.mem_filter.mp ht
  have hD : discr h X Y ≠ 0 := by
    have hs := hsum t₀ (mem ht₀).1
    rw [← hs]
    exact (mem ht₀).2.discr_ne_zero (ha _) (ha _) (hs ▸ hh)
  obtain ⟨Z, hZn, hZ⟩ := exists_direction hns hh hD
  apply card_le_of_collisions hsep B (fun t ↦ (I t, J t)) (c := X/h) hZn
  · intro t ht t' ht' he
    have htS := (mem ht).1
    have htS' := (mem ht').1
    have hsq := congrArg (fun v : F ↦ v^2) he
    rcases hinj with hi | hi
    · exact hi htS htS' hsq
    · apply hi htS htS'
      obtain ⟨x, hx, _⟩ := (mem ht).2
      obtain ⟨x', hx', _⟩ := (mem ht').2
      have hs := hsum t htS
      exact injective_sq_coeff (ha _) (ha _) (hs ▸ hh) (ha _) (ha _)
        ((hsum t' htS').trans hs.symm) (hs ▸ hD) (hr _) (hr _) (hr _) (hr _)
        (mem_fiber.mp hx) (mem_fiber.mp hx') hsq
  · intro t ht
    have hs := hsum t (mem ht).1
    simpa only [hs] using
      (mem ht).2.antipodal (ha _) (ha _) (hs ▸ hh) (hr _) (hr _) (hs ▸ hZ)

/-- The corresponding count on the right, by reversing the two endpoint rows. -/
theorem SeparatesRatios.card_bad_right (hsep : SeparatesRatios b col r)
    (hns : quadraticChar F (-1) = -1) (a : Fin m → F) (ha : ∀ i, a i ≠ 0)
    (hr : ∀ i, r i^2 = (quadraticChar F (a i) : F) * a i)
    {τ : Type*} (S : Finset τ) (I J : τ → Fin m) {h X Y : F} (hh : h ≠ 0)
    (hsum : ∀ t ∈ S, a (I t) + a (J t) = h)
    (hinj : Set.InjOn (fun t ↦ (r (I t) / r (J t))^2) S ∨ Set.InjOn (fun t ↦ a (J t)) S) :
    (S.filter fun t ↦ BadRight col (a (I t)) (a (J t)) X Y).card ≤ 2*b-1 := by
  simpa only [badRight_iff_swap] using hsep.card_bad_left hns a ha hr S J I (X := X) (Y := Y)
    hh (fun t ht ↦ (add_comm ..).trans (hsum t ht)) hinj

/-- All ordered pairs of grid slopes with a specified field sum. -/
def pairsOnSum (a : Fin m → F) (h : F) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun ij ↦ a ij.1 + a ij.2 = h

/-- The bound for the full grid, for the two endpoints separately. -/
def BoundsBadRoots (b : ℕ) (col : F → κ) (a : Fin m → F) : Prop :=
  ∀ h X Y : F,
    ((pairsOnSum a h).filter fun ij ↦ BadLeft col (a ij.1) (a ij.2) X Y).card ≤ 2*b-1 ∧
    ((pairsOnSum a h).filter fun ij ↦ BadRight col (a ij.1) (a ij.2) X Y).card ≤ 2*b-1

omit [DecidableEq κ] in
/-- Read the bound on any desired subset of ordered pairs. For a natural
slope sum `H`, take `h = (H : ZMod p)` and cast the integer sum identities. -/
theorem BoundsBadRoots.on_pairs {a : Fin m → F} (hbad : BoundsBadRoots b col a)
    (S : Finset (Fin m × Fin m)) (h X Y : F) (hsum : ∀ ij ∈ S, a ij.1 + a ij.2 = h) :
    (S.filter fun ij ↦ BadLeft col (a ij.1) (a ij.2) X Y).card ≤ 2*b-1 ∧
    (S.filter fun ij ↦ BadRight col (a ij.1) (a ij.2) X Y).card ≤ 2*b-1 := by
  have hs : S ⊆ pairsOnSum a h := fun ij hij ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum ij hij⟩
  exact ⟨(Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (hbad h X Y).1,
    (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (hbad h X Y).2⟩

/-- On an injective grid, either endpoint slope determines the entire ordered
pair on `pairsOnSum`. The hypothesis on sums only excludes the singular chart
`h = 0` when there really are slope pairs on it. -/
theorem SeparatesRatios.boundsBadRoots (hsep : SeparatesRatios b col r)
    (hns : quadraticChar F (-1) = -1) (a : Fin m → F) (ha : ∀ i, a i ≠ 0)
    (hr : ∀ i, r i^2 = (quadraticChar F (a i) : F) * a i)
    (hi : Function.Injective a) (hs : ∀ i j, a i + a j ≠ 0) : BoundsBadRoots b col a := by
  intro h X Y
  let S := pairsOnSum a h
  have hsum (ij) (ht : ij ∈ S) : a ij.1 + a ij.2 = h := (Finset.mem_filter.mp ht).2
  rcases S.eq_empty_or_nonempty with he | ⟨ij, ht⟩
  · change (S.filter _).card ≤ _ ∧ (S.filter _).card ≤ _
    simp [he]
  have hh : h ≠ 0 := hsum ij ht ▸ hs ij.1 ij.2
  constructor
  · apply hsep.card_bad_left hns a ha hr S Prod.fst Prod.snd hh hsum
    right
    intro u hu v hv he
    change a u.1 = a v.1 at he
    have he' := (hsum u hu).trans (hsum v hv).symm
    rw [he] at he'
    exact Prod.ext (hi he) (hi (add_left_cancel he'))
  · apply hsep.card_bad_right hns a ha hr S Prod.fst Prod.snd hh hsum
    right
    intro u hu v hv he
    change a u.2 = a v.2 at he
    have he' := (hsum u hu).trans (hsum v hv).symm
    rw [he] at he'
    exact Prod.ext (hi (add_right_cancel he')) (hi he)

private theorem nat_grid_injective (a : Fin m → ℕ) (σ : Fin m → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hpriv : PrimeRadicals.PrivatePrimes (fun i ↦ σ i * (a i : ℤ))) : Function.Injective a := by
  intro i j he
  by_contra hn
  obtain ⟨q, _, hodd, hex⟩ := hpriv i
  have hq : (q : ℤ) ∣ σ i * (a i : ℤ) := by
    by_contra hnd
    simp only [padicValInt.eq_zero_of_not_dvd hnd, Nat.not_odd_zero] at hodd
  have hqa : (q : ℤ) ∣ (a i : ℤ) := by rcases hσ i with h | h <;> simpa [h] using hq
  apply hex j (Ne.symm hn)
  change (q : ℤ) ∣ σ j * (a j : ℤ)
  rw [← he]
  exact dvd_mul_of_dvd_right hqa _

/-- Prime specialization for the original parabola fiber. The same coloring
works at both endpoints, for all slope sums and all targets `(X,Y)`. There are
no external injectivity or normalized-solvability assumptions: private primes
make the natural slopes distinct, and for large `p` they and their sums do not
wrap. One counts ordered *pairs of slopes* admitting a collision, not ordered
pairs of solutions within a fiber. -/
theorem exists_prime_branch_separator {m : ℕ} (a : Fin m → ℕ) (σ : Fin m → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hpriv : PrimeRadicals.PrivatePrimes (fun i ↦ σ i * (a i : ℤ))) (b : ℕ) (hb : 0 < b) :
    ∃ L : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p % 4 = 3 →
      (∀ i, legendreSym p (a i) = σ i) →
      ∃ (k : ℕ) (col : ZMod p → Fin k) (r : Fin m → ZMod p),
        k^(b*b) ≤ L*p^2 ∧ (∀ i, r i ≠ 0 ∧ r i^2 = (σ i : ZMod p) * a i) ∧
          SeparatesRatios b col r ∧ BoundsBadRoots b col (fun i ↦ (a i : ZMod p)) := by
  classical
  obtain ⟨L, hL⟩ := exists_prime_grid_separator a σ hσ hpriv b hb
  let M := Finset.univ.sup a
  have hM (i : Fin m) : a i ≤ M := Finset.le_sup (Finset.mem_univ i)
  refine ⟨L, ?_⟩
  filter_upwards [hL, eventually_gt_atTop (2*M)] with p hp hpM
  intro _ hp4 hleg
  obtain ⟨k, col, r, hsize, hr, hsep⟩ := hp hp4 hleg
  refine ⟨k, col, r, hsize, hr, hsep, ?_⟩
  let A (i : Fin m) : ZMod p := a i
  have ha (i : Fin m) : A i ≠ 0 := by
    intro he
    exact pow_ne_zero 2 (hr i).1 (by rw [(hr i).2, show (a i : ZMod p) = 0 from he, mul_zero])
  apply hsep.boundsBadRoots _ A ha
  · intro i
    have hχ : quadraticChar (ZMod p) (A i) = σ i := by
      simpa only [legendreSym, Int.cast_natCast] using hleg i
    rw [hχ]; exact (hr i).2
  · intro i j he
    apply nat_grid_injective a σ hσ hpriv
    have hlt (l : Fin m) : a l < p := by have := hM l; omega
    simpa only [A, ZMod.val_natCast_of_lt (hlt _)] using congrArg ZMod.val he
  · intro i j he
    have hlt : a i + a j < p := by have := hM i; have := hM j; omega
    have he' : ((a i + a j : ℕ) : ZMod p) = 0 := by rwa [Nat.cast_add]
    have h0 : a i + a j = 0 := by
      simpa only [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] using congrArg ZMod.val he'
    exact ha i (by simp [A, show a i = 0 by omega])
  · exact quadraticChar_neg_one_iff_not_isSquare.mpr (fun hs ↦ ZMod.exists_sq_eq_neg_one_iff.mp hs hp4)

/-- Original palette-exponent normalization: for any positive exponent `e`
the palette satisfies `k^e ≤ C*p`, and the exception bound per endpoint is
`2*⌊√(2e)⌋+1`. Neither the palette nor its constant depends on the chart. -/
theorem exists_prime_branch_separator_exp {m : ℕ} (a : Fin m → ℕ) (σ : Fin m → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hpriv : PrimeRadicals.PrivatePrimes (fun i ↦ σ i * (a i : ℤ))) (e : ℕ) :
    ∃ C : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p % 4 = 3 →
      (∀ i, legendreSym p (a i) = σ i) →
      ∃ (k : ℕ) (col : ZMod p → Fin k), k^e ≤ C*p ∧
        BoundsBadRoots ((2*e).sqrt+1) col (fun i ↦ (a i : ZMod p)) := by
  let b := (2*e).sqrt + 1
  obtain ⟨L, hL⟩ := exists_prime_branch_separator a σ hσ hpriv b (Nat.succ_pos _)
  refine ⟨L+1, ?_⟩
  filter_upwards [hL] with p hp
  intro _ hp4 hleg
  obtain ⟨k, col, _, hsize, _, _, hbad⟩ := hp hp4 hleg
  refine ⟨k, col, ?_, hbad⟩
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  calc
    (k^e)^2 = k^(2*e) := by rw [← pow_mul, Nat.mul_comm e 2]
    _ ≤ k^(b*b) := Nat.pow_le_pow_right (col 0).pos (Nat.lt_succ_sqrt (2*e)).le
    _ ≤ L*p^2 := hsize
    _ ≤ ((L+1)*p)^2 := by rw [mul_pow]; gcongr; nlinarith

end PrimeColor

#print axioms PrimeColor.SeparatesRatios.card_bad_left
#print axioms PrimeColor.SeparatesRatios.card_bad_right
#print axioms PrimeColor.exists_prime_branch_separator
#print axioms PrimeColor.exists_prime_branch_separator_exp
