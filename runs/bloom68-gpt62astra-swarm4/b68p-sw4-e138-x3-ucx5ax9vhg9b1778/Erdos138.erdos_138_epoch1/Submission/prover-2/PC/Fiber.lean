import Submission.PC.Interface

/-!
# Quadratic energy on fibers of a word

Divisibility and the presence of the next possible occurrence force each fiber to
have constant time gap. A common digit increment across this gap then gives the
same quadratic energy coefficient on every fiber.
-/

namespace PC
open Finset

variable {k t K M g : ℕ} {H : Type*} [DecidableEq H]

private theorem fiber_enum_label (w : Fin k → H) (h : H) (r : Fin (idxs w h).card) :
    w ((idxs w h).orderEmbOfFin rfl r) = h :=
  (mem_filter.mp ((idxs w h).orderEmbOfFin_mem rfl r)).2

/-- Consecutive ranks in a fiber occur exactly `g` time steps apart. -/
theorem idxs_adjacent_gap (w : Fin k → H) (hg : 0 < g)
    (hdvd : ∀ x y : Fin k, x < y → w x = w y → g ∣ y.val - x.val)
    (hcont : ∀ x y : Fin k, x < y → w x = w y → ∀ hgap : x.val + g < y.val,
      w ⟨x.val + g, hgap.trans y.isLt⟩ = w x)
    (h : H) (r : ℕ) (hr : r + 1 < (idxs w h).card) :
    ((idxs w h).orderEmbOfFin rfl ⟨r + 1, hr⟩).val =
      ((idxs w h).orderEmbOfFin rfl ⟨r, Nat.lt_of_succ_lt hr⟩).val + g := by
  let e := (idxs w h).orderEmbOfFin rfl
  let r₀ : Fin (idxs w h).card := ⟨r, Nat.lt_of_succ_lt hr⟩
  let r₁ : Fin (idxs w h).card := ⟨r + 1, hr⟩
  let x := e r₀
  let y := e r₁
  change y.val = x.val + g
  have hxy : x < y := e.strictMono (show r₀ < r₁ from Nat.lt_succ_self r)
  have hx : w x = h := fiber_enum_label w h r₀
  have hw : w x = w y := hx.trans (fiber_enum_label w h r₁).symm
  have hdiv := Nat.le_of_dvd (Nat.sub_pos_of_lt (show x.val < y.val from hxy))
    (hdvd x y hxy hw)
  refine Nat.le_antisymm ?_ (by omega)
  by_contra! hgap
  -- An occurrence strictly between `x` and `y` would need a rank strictly
  -- between `r` and `r + 1`, since `e` enumerates the entire fiber in order.
  let m : Fin k := ⟨x.val + g, hgap.trans y.isLt⟩
  have hm : m ∈ idxs w h := mem_filter.mpr ⟨mem_univ _, (hcont x y hxy hw hgap).trans hx⟩
  obtain ⟨s, hs⟩ : m ∈ Set.range e := by
    change m ∈ Set.range ((idxs w h).orderEmbOfFin rfl)
    rw [range_orderEmbOfFin]
    exact hm
  have hleft : r₀ < s := e.lt_iff_lt.mp (by
    change x < e s
    rw [hs]
    exact Nat.lt_add_of_pos_right hg)
  have hright : s < r₁ := e.lt_iff_lt.mp (by
    change e s < y
    rw [hs]
    exact hgap)
  exact Nat.not_lt_of_ge (show r + 1 ≤ s.val from hleft) hright

/-- If all equal-label chords have the given common digit velocity and fibers
contain their intermediate stride points, their energies form `IsRow w v M`. -/
theorem isRow_of_fibers (w : Fin k → H) (v : Fin k → Fin (K + 1))
    (z : Fin k → Fin t → ℤ) (u : Fin t → ℤ) (hg : 0 < g)
    (hM : (M : ℤ) = ∑ i, u i ^ 2)
    (hval : ∀ j, ((v j).val : ℤ) = ∑ i, (z j i) ^ 2)
    (hdvd : ∀ x y : Fin k, x < y → w x = w y → g ∣ y.val - x.val)
    (hvel : ∀ x y : Fin k, x < y → w x = w y → ∀ i,
      (g : ℤ) * (z y i - z x i) = ((y.val : ℤ) - x.val) * u i)
    (hcont : ∀ x y : Fin k, x < y → w x = w y → ∀ hgap : x.val + g < y.val,
      w ⟨x.val + g, hgap.trans y.isLt⟩ = w x) : IsRow w v M := by
  intro h
  by_cases hn : 0 < (idxs w h).card
  · let e := (idxs w h).orderEmbOfFin rfl
    let a := z (e ⟨0, hn⟩)
    have step (r : ℕ) (hr : r + 1 < (idxs w h).card) (i : Fin t) :
        z (e ⟨r + 1, hr⟩) i = z (e ⟨r, Nat.lt_of_succ_lt hr⟩) i + u i := by
      let x := e ⟨r, Nat.lt_of_succ_lt hr⟩
      let y := e ⟨r + 1, hr⟩
      have hxy : x < y := e.strictMono (show (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin _) <
          ⟨r + 1, hr⟩ from Nat.lt_succ_self r)
      have hw : w x = w y := (fiber_enum_label w h _).trans (fiber_enum_label w h _).symm
      have hgap : y.val = x.val + g := idxs_adjacent_gap w hg hdvd hcont h r hr
      have hdist : (y.val : ℤ) - x.val = g := by rw [hgap, Nat.cast_add, add_sub_cancel_left]
      have hv := hvel x y hxy hw i
      rw [hdist] at hv
      exact sub_eq_iff_eq_add'.mp (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg.ne') hv)
    have affine (n : ℕ) : ∀ hn' : n < (idxs w h).card, ∀ i : Fin t,
        z (e ⟨n, hn'⟩) i = a i + (n : ℤ) * u i := by
      induction n with
      | zero => intro _ i; simp [a]
      | succ n ih =>
        intro hr i
        rw [step n hr i, ih (Nat.lt_of_succ_lt hr) i, Nat.cast_succ]
        ring
    refine ⟨∑ i, 2 * a i * u i, ∑ i, (a i) ^ 2, ?_⟩
    intro r
    change ((v (e r)).val : ℤ) = _
    rw [hval, hM]
    simp only [sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [affine r.val r.isLt i]
    ring
  · exact ⟨0, 0, fun r => (hn (Nat.zero_lt_of_lt r.isLt)).elim⟩

/-- If the labels never repeat, every fiber has at most one rank, so the
leading coefficient can be prescribed arbitrarily. -/
theorem isRow_of_injective (w : Fin k → H) (v : Fin k → Fin (K + 1)) (M : ℕ)
    (hw : Function.Injective w) : IsRow w v M := by
  intro h
  by_cases hn : 0 < (idxs w h).card
  · let e := (idxs w h).orderEmbOfFin rfl
    let r₀ : Fin (idxs w h).card := ⟨0, hn⟩
    refine ⟨0, ((v (e r₀)).val : ℤ), ?_⟩
    intro r
    have heq : e r = e r₀ := hw ((fiber_enum_label w h r).trans (fiber_enum_label w h r₀).symm)
    have hr : r = r₀ := e.injective heq
    subst r
    simp [e, r₀]
  · exact ⟨0, 0, fun r => (hn (Nat.zero_lt_of_lt r.isLt)).elim⟩

end PC
