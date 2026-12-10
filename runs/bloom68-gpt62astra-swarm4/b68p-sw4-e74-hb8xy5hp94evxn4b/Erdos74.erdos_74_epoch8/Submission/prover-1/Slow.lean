import FormalConjecturesUtil

/-! # A slow function adapted to a sequence of thresholds -/

open Filter

namespace E74

/-- For an arbitrary sequence of finite witness bounds, choose one unbounded
function that is small on every corresponding interval. -/
theorem exists_slow (b : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ t n, n ≤ b t → f n ≤ t := by
  have h (n : ℕ) : ∃ t, n ≤ max (b t) t := ⟨n, le_max_right _ _⟩
  let f : ℕ → ℕ := fun n => Nat.find (h n)
  refine ⟨f, tendsto_atTop.2 ?_, fun t n hn => Nat.find_min' (h n) (hn.trans (le_max_left _ _))⟩
  intro k
  let M := (Finset.range k).sup fun t => max (b t) t
  filter_upwards [eventually_ge_atTop (M+1)] with n hn
  by_contra! hlt
  have hm : max (b (f n)) (f n) ≤ M :=
    Finset.le_sup (f := fun t => max (b t) t) (Finset.mem_range.mpr hlt)
  have hh : n ≤ max (b (f n)) (f n) := Nat.find_spec (h n)
  omega

end E74
