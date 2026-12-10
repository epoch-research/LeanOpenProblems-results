import Submission.OrderedCertificate
import Submission.FiniteRamsey

/-!
# Unconditional finite Ramsey plus inversion reduction

For every `m` there is a finite `N` such that an integer certificate of size `N`
gives a positive ordered rational certificate of size `m`.  Consequently integer
certificates of all sizes (or unbounded sizes) give positive ordered certificates
of all sizes.

We use a single two-color, four-uniform Ramsey extraction on the finite labels,
followed by inversion at the first selected label.  Not adjoining formal infinity
costs at most one label in the Ramsey threshold relative to the report's sharper
augmented formulation.  It makes no difference to the all-sizes implication.
No U6 or other square obstruction is assumed or proved.
-/

namespace Support.Inversive

/-- An increasing quadruple, packaged as an order embedding. -/
def quadrupleEmbedding {α : Type*} [LinearOrder α] (i j k l : α)
    (hij : i < j) (hjk : j < k) (hkl : k < l) : Fin 4 ↪o α :=
  OrderEmbedding.ofStrictMono ![i, j, k, l] (by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro a
    fin_cases a
    · exact hij
    · exact hjk
    · exact hkl)

theorem hasSign_decide {z : ℚ} (hz : z ≠ 0) : HasSign (decide (0 < z)) z := by
  by_cases hp : 0 < z
  · simp [HasSign, hp]
  · simpa [HasSign, hp] using (lt_of_le_of_ne (le_of_not_gt hp) hz)

/-- The Ramsey extraction is independent of coordinates, distances and weight:
it is applied only to the signs of nonzero circle minors. -/
theorem exists_circle_homogeneous (m : ℕ) :
    ∃ N, ∀ P : RationalModel (Fin N),
      (∀ i j k l, i < j → j < k → k < l →
        weightedCircle (P.D : ℚ) P.x P.y i j k l ≠ 0) →
      ∃ f : Fin m ↪o Fin N, ∃ s : Bool, CircleSign (P.map f.toEmbedding) s := by
  obtain ⟨N, hN⟩ := FiniteRamsey.exists_ordered_homogeneous 4 m
  refine ⟨N, fun P hP => ?_⟩
  let c : (Fin 4 ↪o Fin N) → Bool := fun g =>
    decide (0 < weightedCircle (P.D : ℚ) P.x P.y (g 0) (g 1) (g 2) (g 3))
  obtain ⟨f, s, hf⟩ := hN c
  refine ⟨f, s, ?_⟩
  intro i j k l hij hjk hkl
  change HasSign s (weightedCircle (P.D : ℚ) P.x P.y (f i) (f j) (f k) (f l))
  let g := quadrupleEmbedding i j k l hij hjk hkl
  have hc : decide (0 < weightedCircle (P.D : ℚ) P.x P.y
      (f i) (f j) (f k) (f l)) = s := by
    exact hf g
  rw [← hc]
  exact hasSign_decide (hP (f i) (f j) (f k) (f l)
    (f.strictMono hij) (f.strictMono hjk) (f.strictMono hkl))

set_option linter.style.existsImplication false in
/-- The unconditional finite reduction.  The threshold depends only on `m`, not
on the characteristic, coordinates, lengths, heights or prime supports. -/
theorem finite_ordered_reduction (m : ℕ) :
    ∃ N, IntegerCertificate N → PositiveOrderedCertificate m := by
  obtain ⟨N, hN⟩ := exists_circle_homogeneous (m + 1)
  refine ⟨N, fun h => ?_⟩
  obtain ⟨P, hP⟩ := integerCertificate_rational h
  obtain ⟨f, s, hf⟩ := hN P hP
  exact positive_of_circle_homogeneous (P.map f.toEmbedding) s hf

/-- Arbitrarily large strict integer certificates yield positive ordered
rational-coefficient certificates at every finite size. -/
theorem positiveOrderedCertificates_of_integerCertificates
    (h : ∀ n, IntegerCertificate n) : ∀ m, PositiveOrderedCertificate m := by
  intro m
  obtain ⟨N, hN⟩ := finite_ordered_reduction m
  exact hN (h N)

/-- The same conclusion from the weaker, unbounded-size hypothesis. -/
theorem positiveOrderedCertificates_of_unbounded_integerCertificates
    (h : ∀ N, ∃ n, N ≤ n ∧ IntegerCertificate n) :
    ∀ m, PositiveOrderedCertificate m := by
  apply positiveOrderedCertificates_of_integerCertificates
  intro N
  obtain ⟨n, hNn, hn⟩ := h N
  exact hn.mono hNn

/-- Unpacked interface, using exactly rational coordinates and nonnegative
rational lengths together with the two strictly positive ordered minor families.
Pair injectivity is present even when the triple conditions are vacuous. -/
theorem positiveOrderedCertificate_iff (m : ℕ) :
    PositiveOrderedCertificate m ↔
    ∃ (D : ℕ) (x y : Fin m → ℚ) (r : Fin m → Fin m → ℚ),
      0 < D ∧
      (∀ i j, (x i - x j) ^ 2 + (D : ℚ) * (y i - y j) ^ 2 = r i j ^ 2) ∧
      (∀ i j, 0 ≤ r i j) ∧
      Function.Injective (fun i => (x i, y i)) ∧
      (∀ i j k, i < j → j < k → 0 < orient x y i j k) ∧
      (∀ i j k l, i < j → j < k → k < l → 0 < weightedCircle (D : ℚ) x y i j k l) := by
  constructor
  · rintro ⟨P, hA, hB⟩
    exact ⟨P.D, P.x, P.y, P.r, P.D_pos, P.squares, P.nonneg, P.injective, hA, hB⟩
  · rintro ⟨D, x, y, r, hD, hs, hr, hinj, hA, hB⟩
    exact ⟨⟨D, x, y, r, hD, hs, hr, hinj⟩, hA, hB⟩

/-- A fixed-size positive-chamber obstruction would give a finite bound.  This
is only a logical consequence of the reduction; no such obstruction is supplied. -/
theorem bounded_of_not_positiveOrderedCertificate {m : ℕ}
    (h : ¬ PositiveOrderedCertificate m) :
    ∃ N, ∀ n, IntegerCertificate n → n < N := by
  obtain ⟨N, hN⟩ := finite_ordered_reduction m
  refine ⟨N, fun n hn => ?_⟩
  by_contra hge
  exact h (hN (hn.mono (Nat.le_of_not_gt hge)))

end Support.Inversive
