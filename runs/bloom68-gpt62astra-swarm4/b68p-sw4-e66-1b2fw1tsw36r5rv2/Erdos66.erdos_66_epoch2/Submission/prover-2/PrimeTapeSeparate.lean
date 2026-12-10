import Submission.PrimeColorAPI

/-!
# Separating pairs on a digit tape

A bounded digit difference is detected by at least one evaluation. Fix such an
evaluation at a single colliding pair. The sum and cross identities then put
all coarse-colliding pairs on opposite sides of one midpoint, with the evaluated
multipliers as their line parameters.
-/

namespace PrimeColor

variable {O V : Type*} [CommRing O] {d e M T : ℕ} {b : Module.Basis (Fin d) ℤ O}
  {r : V → O}

/-- The digit tuple determines the lift by `recover`, hence the vertex if the
lift is injective. -/
theorem Tape.digit_injective (t : Tape b r e M T) (hr : Function.Injective r) :
    Function.Injective t.digit := by
  intro x y h
  have h' : r x + t.offset = r y + t.offset := by rw [t.recover x, t.recover y, h]
  exact hr (add_right_cancel h')

/-- A distinct pair of bounded digit tuples differs in at least one column of
at least one evaluation: a multiple of `q` of magnitude less than `q` is zero. -/
theorem Tape.exists_eval_digit_ne {F : Type*} [Ring F] (t : Tape b r e M T)
    (E : Fin d → O →+* F) {q : ℕ} (hMq : M < q)
    (hE : ∀ x : O, (∀ k, E k x = 0) → ∀ j, (q : ℤ) ∣ b.repr x j)
    {x y : V} (hxy : t.digit x ≠ t.digit y) :
    ∃ k l, E k (t.digit x l) ≠ E k (t.digit y l) := by
  by_contra! h
  apply hxy
  funext l
  apply b.repr.injective
  ext j
  have hz : ∀ k, E k (t.digit x l - t.digit y l) = 0 := fun k ↦ by
    rw [map_sub, h k l, sub_self]
  have hd : (q : ℤ) ∣ b.repr (t.digit x l) j - b.repr (t.digit y l) j := by
    simpa only [map_sub, Finsupp.sub_apply] using hE _ hz j
  apply sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd ?_)
  have hx := t.bounded x l j
  have hy := t.bounded y l j
  rw [abs_lt]
  omega

variable {F : Type*} [Field F]

/-- Normalize `PairLines` at one multiplier `i₀`. For a single evaluation
which sees a difference at `i₀`, every pair in `U` has the same midpoint and
its displacement from that midpoint is `f i` times a fixed nonzero direction. -/
theorem PairLines.exists_eval_line {U : Finset O} {dig : V → Fin e → O} {v w : O → V}
    (h : PairLines U dig v w) (f : O →+* F) (h₂ : (2 : F) ≠ 0)
    {i₀ : O} (hi₀ : i₀ ∈ U) (hf₀ : f i₀ ≠ 0) {l₀ : Fin e}
    (hl₀ : f (dig (v i₀) l₀) ≠ f (dig (w i₀) l₀)) :
    ∃ c D : Fin e → F, D ≠ 0 ∧ ∀ i ∈ U,
      (fun l ↦ f (dig (v i) l)) = c + f i • D ∧
      (fun l ↦ f (dig (w i) l)) = c - f i • D := by
  let X (i : O) (l : Fin e) := f (dig (v i) l)
  let Y (i : O) (l : Fin e) := f (dig (w i) l)
  let c (l : Fin e) := (X i₀ l + Y i₀ l) / 2
  let D (l : Fin e) := (X i₀ l - Y i₀ l) / (2 * f i₀)
  refine ⟨c, D, ?_, ?_⟩
  · exact fun hD ↦ div_ne_zero (sub_ne_zero.mpr hl₀) (mul_ne_zero h₂ hf₀) (congrFun hD l₀)
  intro i hi
  have endpoints (l : Fin e) : X i l = c l + f i * D l ∧ Y i l = c l - f i * D l := by
    have hs : X i l + Y i l = X i₀ l + Y i₀ l := by
      simpa only [map_add] using congrArg f (h.sums i hi i₀ hi₀ l)
    have hc : f i₀ * (X i l - Y i l) = f i * (X i₀ l - Y i₀ l) := by
      simpa only [map_mul, map_sub] using congrArg f (h.crosses i hi i₀ hi₀ l)
    have hD : f i * D l = (X i l - Y i l) / 2 := by
      dsimp only [D]
      rw [← mul_div_assoc, ← hc, mul_comm (2 : F), mul_div_mul_left _ _ hf₀]
    dsimp only [c]
    rw [← hs, hD, ← add_div, ← sub_div]
    constructor <;> apply (eq_div_iff h₂).mpr <;> ring
  exact ⟨funext fun l ↦ (endpoints l).1, funext fun l ↦ (endpoints l).2⟩

open scoped Classical in
/-- Over an odd-characteristic finite field the refined tape color collides at
most `2 * n - 1` times on `S`. Only coarse-colliding multipliers must satisfy
`PairLines`; injectivity of each evaluation is required only on `S`. -/
theorem sepColor_collision_bound [Finite F] {n q : ℕ} [CharP F q]
    (t : Tape b r (n * n) M T) (E : Fin d → O →+* F) (hodd : Odd q) (hMq : M < q)
    (hE : ∀ x : O, (∀ k, E k x = 0) → ∀ j, (q : ℤ) ∣ b.repr x j)
    (S : Finset O) (hinj : ∀ k, Set.InjOn (E k) S) (hnz : ∀ k, ∀ i ∈ S, E k i ≠ 0)
    (v w : O → V) (hdig : ∀ i ∈ S, t.digit (v i) ≠ t.digit (w i))
    (hlines : PairLines (S.filter (fun i ↦ t.bucket (v i) = t.bucket (w i))) t.digit v w) :
    (S.filter (fun i ↦ sepColor t E (v i) = sepColor t E (w i))).card ≤ 2 * n - 1 := by
  let I := S.filter (fun i ↦ sepColor t E (v i) = sepColor t E (w i))
  let U := S.filter (fun i ↦ t.bucket (v i) = t.bucket (w i))
  change I.card ≤ _
  obtain hI | ⟨i₀, hi₀⟩ := I.eq_empty_or_nonempty
  · simp [hI]
  have hIS : I ⊆ S := Finset.filter_subset _ _
  have hIU : I ⊆ U := by
    intro i hi
    obtain ⟨hiS, heq⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hiS, congrArg Prod.fst heq⟩
  obtain ⟨k, l, hl⟩ := t.exists_eval_digit_ne E hMq hE (hdig i₀ (hIS hi₀))
  have hchar : ringChar F ≠ 2 := by
    rw [ringChar.eq F q]
    obtain ⟨a, ha⟩ := hodd
    omega
  obtain ⟨c, D, hD, endpoints⟩ := hlines.exists_eval_line (E k) (Ring.two_ne_zero hchar)
    (hIU hi₀) (hnz k i₀ (hIS hi₀)) hl
  let roots : Set F := {s | OddSeparator.separator F n (c + s • D) =
    OddSeparator.separator F n (c - s • D)}
  have hmap (i : O) (hi : i ∈ I) : E k i ∈ roots := by
    obtain ⟨hv, hw⟩ := endpoints i (hIU hi)
    change OddSeparator.separator F n (c + E k i • D) = OddSeparator.separator F n (c - E k i • D)
    rw [← hv, ← hw]
    exact congrFun (congrArg Prod.snd (Finset.mem_filter.mp hi).2) k
  calc
    I.card = (I : Set O).ncard := (Set.ncard_coe_finset I).symm
    _ ≤ roots.ncard := Set.ncard_le_ncard_of_injOn (E k) hmap ((hinj k).mono hIS)
    _ ≤ 2 * n - 1 := OddSeparator.separator_collision_bound F hchar c D hD

end PrimeColor
