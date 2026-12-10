import FormalConjecturesUtil

/-!
# Variation of strict ranks along a wire

`variation cyclic F xs` adds the `Nat.dist` of consecutive values of `F` on `xs`.
If `cyclic = true` there is also a last-to-first edge. A tie contributes zero to
the strict rank. No transversality or general-position assumption is used.

`rankVariation_le_of_intersections` bounds this variation by `2 * s * A.card`
for a nondecreasing list on an interval with at most `s` intersections per wire
pair. `rankVariation_le_of_two_intersections` gives `4 * A.card` in particular.
-/

namespace Erdos104.GridVariation

variable {α β ι : Type*}

/-- Sum of consecutive distances, starting at `x` and visiting `xs` in order. -/
def steps (F : α → ℕ) : α → List α → ℕ
  | _, [] => 0
  | x, y :: ys => Nat.dist (F x) (F y) + steps F y ys

/-- Sampled total variation, with an optional last-to-first step. -/
def variation (cyclic : Bool) (F : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => steps F x xs + if cyclic then Nat.dist (F (xs.getLastD x)) (F x) else 0

@[simp] theorem steps_const (c : ℕ) (x : α) (xs : List α) :
    steps (fun _ => c) x xs = 0 := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [steps, ih]

@[simp] theorem variation_const (cyclic : Bool) (c : ℕ) (xs : List α) :
    variation cyclic (fun _ => c) xs = 0 := by
  cases xs <;> simp [variation]

private theorem dist_sum_le (A : Finset ι) (u v : ι → ℕ) :
    Nat.dist (∑ i ∈ A, u i) (∑ i ∈ A, v i) ≤ ∑ i ∈ A, Nat.dist (u i) (v i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    calc
      _ ≤ Nat.dist (u i) (v i) + Nat.dist (∑ j ∈ A, u j) (∑ j ∈ A, v j) := by
        unfold Nat.dist
        omega
      _ ≤ _ := Nat.add_le_add_left ih _

private theorem steps_sum_le (A : Finset ι) (F : ι → α → ℕ) (x : α) (xs : List α) :
    steps (fun t => ∑ i ∈ A, F i t) x xs ≤ ∑ i ∈ A, steps (F i) x xs := by
  induction xs generalizing x with
  | nil => simp [steps]
  | cons y ys ih =>
    simp only [steps, Finset.sum_add_distrib]
    exact Nat.add_le_add (dist_sum_le A _ _) (ih y)

/-- Discrete triangle inequality, also on the closing edge. -/
theorem variation_sum_le (cyclic : Bool) (A : Finset ι) (F : ι → α → ℕ) (xs : List α) :
    variation cyclic (fun t => ∑ i ∈ A, F i t) xs ≤ ∑ i ∈ A, variation cyclic (F i) xs := by
  cases xs with
  | nil => simp [variation]
  | cons x xs =>
    cases cyclic with
    | false => simpa [variation] using steps_sum_le A F x xs
    | true =>
      simp only [variation, if_true, Finset.sum_add_distrib]
      exact Nat.add_le_add (steps_sum_le A F x xs) (dist_sum_le A _ _)

/-- The bit for *strictly* below: equal heights give `0`, not `1`. -/
def below [LinearOrder β] (f g : α → β) (x : α) : ℕ := if f x < g x then 1 else 0

/-- Counts flips of the strict-below bit (including the closing edge if requested). -/
def signChanges [LinearOrder β] (cyclic : Bool) (f g : α → β) (xs : List α) : ℕ :=
  variation cyclic (below f g) xs

/-- Number of graphs from `A` strictly below the given wire at `x`. -/
def rank [LinearOrder β] (A : Finset ι) (y : ι → α → β) (wire : ι) (x : α) : ℕ :=
  (A.filter fun q => y q x < y wire x).card

@[simp] theorem signChanges_self [LinearOrder β] (cyclic : Bool) (f : α → β) (xs : List α) :
    signChanges cyclic f f xs = 0 := by
  have e : below f f = fun _ => 0 := funext fun x => by simp [below]
  rw [signChanges, e, variation_const]

/-- Expressing the cardinal-valued rank as a sum of bits. -/
theorem rank_eq_sum_below [LinearOrder β] (A : Finset ι) (y : ι → α → β) (wire : ι) :
    rank A y wire = fun t => ∑ q ∈ A, below (y q) (y wire) t := by
  funext t
  simp [rank, below]

/-- The rank variation is at most the sum of the individual wires' flip counts.
This is purely discrete: neither continuity nor ordering of `xs` is assumed. -/
theorem rankVariation_le_sum_signChanges [LinearOrder β] (cyclic : Bool) (A : Finset ι)
    (y : ι → α → β) (wire : ι) (xs : List α) :
    variation cyclic (rank A y wire) xs ≤ ∑ q ∈ A, signChanges cyclic (y q) (y wire) xs := by
  rw [rank_eq_sum_below]
  exact variation_sum_le cyclic A (fun q => below (y q) (y wire)) xs

/-- A uniform flip budget gives a rank bound independent of the sample length. -/
theorem rankVariation_le_of_signChanges_le [LinearOrder β] (cyclic : Bool) (A : Finset ι)
    (y : ι → α → β) (wire : ι) (xs : List α) (k : ℕ)
    (h : ∀ q ∈ A, q ≠ wire → signChanges cyclic (y q) (y wire) xs ≤ k) :
    variation cyclic (rank A y wire) xs ≤ k * A.card := by
  apply (rankVariation_le_sum_signChanges cyclic A y wire xs).trans
  calc
    _ ≤ ∑ _q ∈ A, k := Finset.sum_le_sum fun q hq => by
      by_cases hw : q = wire
      · simp [hw]
      · exact h q hq hw
    _ = k * A.card := by simp [Nat.mul_comm]

/- A walk on the integers has length congruent to its displacement modulo two. -/
private theorem steps_parity (F : α → ℕ) (x : α) (xs : List α) :
    (steps F x xs + F x) % 2 = F (xs.getLastD x) % 2 := by
  induction xs generalizing x with
  | nil => simp [steps]
  | cons y ys ih =>
    rw [steps, List.getLastD_cons]
    have h := ih y
    unfold Nat.dist
    omega

/-- An even budget for open bit flips also bounds the closed walk: closing adds
at most one, and the total number of flips on a closed walk is even. -/
theorem signChanges_le_even_of_open [LinearOrder β] (cyclic : Bool) (f g : α → β)
    (xs : List α) (s : ℕ) (h : signChanges false f g xs ≤ 2 * s) :
    signChanges cyclic f g xs ≤ 2 * s := by
  cases cyclic with
  | false => exact h
  | true =>
    cases xs with
    | nil => simp [signChanges, variation]
    | cons x xs =>
      have hb (t : α) : below f g t ≤ 1 := by unfold below; split <;> decide
      have hx := hb x
      have hy := hb (xs.getLastD x)
      have hp := steps_parity (below f g) x xs
      simp only [signChanges, variation, Bool.false_eq_true, if_false, add_zero] at h
      simp only [signChanges, variation, if_true, Nat.dist]
      omega

/-- Given only an *open* flip budget `k`, rounding it up to even also pays for
optional closure. For the open walk itself one can use `k` without rounding. -/
theorem rankVariation_le_of_open_signChanges_le [LinearOrder β] (cyclic : Bool) (A : Finset ι)
    (y : ι → α → β) (wire : ι) (xs : List α) (k : ℕ)
    (h : ∀ q ∈ A, q ≠ wire → signChanges false (y q) (y wire) xs ≤ k) :
    variation cyclic (rank A y wire) xs ≤ (k + k % 2) * A.card := by
  apply rankVariation_le_of_signChanges_le
  intro q hq hne
  rw [show k + k % 2 = 2 * ((k + 1) / 2) by omega]
  apply signChanges_le_even_of_open
  have := h q hq hne
  omega

/- Charging flips to distinct intersections. -/

/-- A root `z` has two units of credit: one when the sweep reaches it, the
other when the sweep leaves it. Its potential is `0, 1, 2` to the left, at,
and to the right of `z`, respectively. -/
private noncomputable def ticks (z x : ℝ) : ℕ :=
  (if z ≤ x then 1 else 0) + (if z < x then 1 else 0)

private theorem ticks_mono (z : ℝ) : Monotone (ticks z) := by
  intro x y hxy
  unfold ticks
  split_ifs <;> grind

private theorem ticks_lt {x y z : ℝ} (hxy : x < y) (hz : z ∈ Set.Icc x y) :
    ticks z x < ticks z y := by
  obtain ⟨hxz, hzy⟩ := hz
  unfold ticks
  split_ifs <;> grind

private theorem ticks_le_two (z x : ℝ) : ticks z x ≤ 2 := by
  unfold ticks
  split_ifs <;> decide

/-- Telescope edge costs against a potential on a nondecreasing sample list. -/
private theorem steps_le_potential [LE α] (I : Set α) (F P : α → ℕ)
    (edge : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → Nat.dist (F x) (F y) + P x ≤ P y)
    (x : α) (xs : List α) (hmem : ∀ t ∈ x :: xs, t ∈ I) (hsort : (x :: xs).Pairwise (· ≤ ·)) :
    steps F x xs + P x ≤ P (xs.getLastD x) := by
  induction xs generalizing x with
  | nil => simp [steps]
  | cons y ys ih =>
    have hm : ∀ t ∈ y :: ys, t ∈ I := fun t ht => hmem t (List.mem_cons_of_mem x ht)
    have hxy := edge x (hmem x List.mem_cons_self) y (hm y List.mem_cons_self)
      (List.rel_of_pairwise_cons hsort List.mem_cons_self)
    have ht := ih y hm hsort.of_cons
    rw [steps, List.getLastD_cons]
    omega

/-- The IVT allows a witness *at* an endpoint; strict sign reversal is not needed. -/
private theorem exists_intersection_of_flip {I : Set ℝ} [hI : I.OrdConnected]
    {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) (hflip : below f g x ≠ below f g y) :
    ∃ z ∈ Set.Icc x y, f z = g z := by
  have hsub := hI.out hx hy
  have hleft : x ∈ Set.Icc x y := ⟨le_rfl, hxy⟩
  have hright : y ∈ Set.Icc x y := ⟨hxy, le_rfl⟩
  by_cases h : f x < g x
  · have h' : g y ≤ f y := le_of_not_gt fun hn => hflip (by simp [below, h, hn])
    exact isPreconnected_Icc.intermediate_value₂ hleft hright (hf.mono hsub) (hg.mono hsub) h.le h'
  · have h' : f y < g y := by
      by_contra hn
      exact hflip (by simp [below, h, hn])
    exact isPreconnected_Icc.intermediate_value₂ hright hleft (hf.mono hsub) (hg.mono hsub)
      h'.le (le_of_not_gt h)

/-- Finite-witness form: it suffices to cover the abscissae of all intersections
on the interval by `Z`. The same bound holds with or without the closing edge. -/
theorem signChanges_le_of_intersection_cover (cyclic : Bool) {I : Set ℝ} [hI : I.OrdConnected]
    {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (xs : List ℝ) (hsort : xs.Pairwise (· ≤ ·)) (hmem : ∀ x ∈ xs, x ∈ I)
    (Z : Finset ℝ) (hZ : ∀ z ∈ I, f z = g z → z ∈ Z) :
    signChanges cyclic f g xs ≤ 2 * Z.card := by
  apply signChanges_le_even_of_open
  let P (x : ℝ) : ℕ := ∑ z ∈ Z, ticks z x
  have hP (x : ℝ) : P x ≤ 2 * Z.card := calc
    _ ≤ ∑ _z ∈ Z, 2 := Finset.sum_le_sum fun z _ => ticks_le_two z x
    _ = _ := by simp [Nat.mul_comm]
  have edge (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) (hxy : x ≤ y) :
      Nat.dist (below f g x) (below f g y) + P x ≤ P y := by
    have hm (z : ℝ) : ticks z x ≤ ticks z y := ticks_mono z hxy
    by_cases hb : below f g x = below f g y
    · rw [hb, Nat.dist_self, zero_add]
      exact Finset.sum_le_sum fun z _ => hm z
    · obtain ⟨z, hz, he⟩ := exists_intersection_of_flip hf hg hx hy hxy hb
      have hzZ : z ∈ Z := hZ z (hI.out hx hy hz) he
      have hlt : x < y := lt_of_le_of_ne hxy (fun e => hb (congrArg _ e))
      have hp : P x < P y := Finset.sum_lt_sum (fun z _ => hm z) ⟨z, hzZ, ticks_lt hlt hz⟩
      have hd : Nat.dist (below f g x) (below f g y) ≤ 1 := by
        unfold below
        split_ifs <;> decide
      omega
  cases xs with
  | nil => simp [signChanges, variation]
  | cons x xs =>
    have ht := steps_le_potential I (below f g) P edge x xs hmem hsort
    have hp := hP (xs.getLastD x)
    simp only [signChanges, variation, Bool.false_eq_true, if_false, add_zero]
    omega

/-- Two continuous graphs with at most `s` distinct intersection abscissae
on `I` have at most `2*s` sampled strict-below flips, even with closure.
`encard` (unlike `ncard` alone) excludes an infinite intersection set. -/
theorem signChanges_le_of_intersections (cyclic : Bool) {I : Set ℝ} [I.OrdConnected]
    {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (xs : List ℝ) (hsort : xs.Pairwise (· ≤ ·)) (hmem : ∀ x ∈ xs, x ∈ I)
    (s : ℕ) (h : {z ∈ I | f z = g z}.encard ≤ s) : signChanges cyclic f g xs ≤ 2 * s := by
  have hfin := Set.finite_of_encard_le_coe h
  have hc : hfin.toFinset.card ≤ s := by
    rwa [hfin.encard_eq_coe_toFinset_card, ENat.natCast_le_natCast] at h
  exact (signChanges_le_of_intersection_cover cyclic hf hg xs hsort hmem hfin.toFinset
    (fun _ hz he => hfin.mem_toFinset.mpr ⟨hz, he⟩)).trans (Nat.mul_le_mul_left 2 hc)

/-- Rank variation along a wire, uniformly in the number of marks. Only
intersections *with the wire* need a bound, and the wire may itself lie in `A`. -/
theorem rankVariation_le_of_intersections (cyclic : Bool) {I : Set ℝ} [I.OrdConnected]
    (A : Finset ι) (y : ι → ℝ → ℝ) (wire : ι) (hw : ContinuousOn (y wire) I)
    (hy : ∀ q ∈ A, ContinuousOn (y q) I)
    (xs : List ℝ) (hsort : xs.Pairwise (· ≤ ·)) (hmem : ∀ x ∈ xs, x ∈ I)
    (s : ℕ) (h : ∀ q ∈ A, q ≠ wire → {x ∈ I | y q x = y wire x}.encard ≤ s) :
    variation cyclic (rank A y wire) xs ≤ (2 * s) * A.card :=
  rankVariation_le_of_signChanges_le cyclic A y wire xs (2 * s) fun q hq hne =>
    signChanges_le_of_intersections cyclic (hy q hq) hw xs hsort hmem s (h q hq hne)

/-- In particular, at most two intersection abscissae per pair cost at most `4*|A|`. -/
theorem rankVariation_le_of_two_intersections (cyclic : Bool) {I : Set ℝ} [I.OrdConnected]
    (A : Finset ι) (y : ι → ℝ → ℝ) (wire : ι) (hw : ContinuousOn (y wire) I)
    (hy : ∀ q ∈ A, ContinuousOn (y q) I)
    (xs : List ℝ) (hsort : xs.Pairwise (· ≤ ·)) (hmem : ∀ x ∈ xs, x ∈ I)
    (h : ∀ q ∈ A, q ≠ wire → {x ∈ I | y q x = y wire x}.encard ≤ 2) :
    variation cyclic (rank A y wire) xs ≤ 4 * A.card :=
  rankVariation_le_of_intersections cyclic A y wire hw hy xs hsort hmem 2 h

section SanityChecks

-- Degenerate walks do not depend on the cyclic flag.
example (cyclic : Bool) (F : α → ℕ) (x : α) :
    variation cyclic F [] = 0 ∧ variation cyclic F [x] = 0 := by
  simp [variation, steps]

-- A family consisting of the wire itself requires no self-intersection hypothesis.
example [LinearOrder β] (cyclic : Bool) (y : ι → α → β) (wire : ι) (xs : List α) :
    variation cyclic (rank {wire} y wire) xs = 0 := by
  simpa using rankVariation_le_of_signChanges_le cyclic {wire} y wire xs 0 (by simp)

-- The crossing is sampled exactly. The closing edge is real work here.
example : signChanges false (fun x : ℝ => x) (fun _ => 0) [-1, 0, 1] = 1 ∧
    signChanges true (fun x : ℝ => x) (fun _ => 0) [-1, 0, 1] = 2 := by
  norm_num [signChanges, below, variation, steps, List.getLastD_cons, Nat.dist]

-- Wire 0 is horizontal. Wires 1 and 2 touch it simultaneously at both 0 and 2.
private noncomputable def testWire (i : ℕ) (x : ℝ) : ℝ := -(i : ℝ) * (x * (x - 2)) ^ 2

-- Apply the interval theorem with an actual intersection-cardinality proof.
example (cyclic : Bool) (a b : ℝ) (xs : List ℝ) (hs : xs.Pairwise (· ≤ ·))
    (hm : ∀ x ∈ xs, x ∈ Set.Icc a b) :
    variation cyclic (rank {1, 2} testWire 0) xs ≤ 8 := by
  have hc (i : ℕ) : ContinuousOn (testWire i) (Set.Icc a b) := by unfold testWire; fun_prop
  have hi (i : ℕ) (hi : i ≠ 0) : {x ∈ Set.Icc a b | testWire i x = testWire 0 x}.encard ≤ 2 := by
    have hsub : {x ∈ Set.Icc a b | testWire i x = testWire 0 x} ⊆ ({0, 2} : Set ℝ) := by
      intro x hx
      have hi' : (i : ℝ) ≠ 0 := by exact_mod_cast hi
      simpa [testWire, hi', sub_eq_zero] using hx.2
    exact (Set.encard_le_encard hsub).trans_eq (Set.encard_pair (by norm_num))
  simpa [Finset.card_pair (by decide : (1 : ℕ) ≠ 2)] using
    rankVariation_le_of_two_intersections cyclic {1, 2} testWire 0 (hc 0) (fun i _ => hc i)
      xs hs hm (fun i _ h => hi i h)

-- The constant is sharp even with ties and repeated marks: ranks are 2,0,0,2,0,2.
example (cyclic : Bool) :
    variation cyclic (rank {1, 2} testWire 0) [-1, 0, 0, 1, 2, 3] = 8 := by
  cases cyclic <;>
    norm_num [variation, steps, rank, testWire, List.getLastD_cons, Finset.filter_insert,
      Finset.filter_singleton, Nat.dist]

end SanityChecks

end Erdos104.GridVariation
