import Submission.R970.DirtyCount6
import Submission.R970.Dirty14

/-! # The canonical physical source on the denominator-clean prefixes

`DirtyDictionary6Client.mass_client` can pay for throwing away all prefixes
with two *cheap* dictionary members. `MesoGeom14.Off.small_off` and
`GraphSupply.Dyad.cert` need the opposite implications for a *single* option
chosen using the stronger, location-weighted economy. Use the already defined
`Dirty14.source?`, not a newly chosen rational per tag or per test.
-/
namespace Erdos970.CleanSource15
open DirtyCount6 Dirty14

/-- The economical discard is contained in, not in general equal to, the
paid denominator-only discard, on every ambient prefix set. -/
theorem dirty_imp_bad {H : ℝ} (hH : 0 ≤ H) {D : Finset ℚ} {r : ℕ → ℤ} {m : ℕ} :
    Dirty H D r m → Bad D r (H^(1/1000 : ℝ)) m := by
  rintro ⟨x,hx,y,hy,hne,ex,ey⟩
  exact ⟨x,hx,y,hy,hne,cheap_of_economy hH ex,cheap_of_economy hH ey⟩

/-- No ambient-set or positivity/nonempty-tag proof is needed at the call.
This even works if a zero prefix is present on an empty tag. -/
theorem source_iff {H : ℝ} (hH : 0 ≤ H) {D : Finset ℚ} {r : ℕ → ℤ} {m : ℕ}
    (clean : Clean D r (H^(1/1000 : ℝ)) m) (x : ℚ) :
    source? H D r m = some x ↔ x ∈ D ∧ Economical H m (r m) x := by
  apply source?_eq_some_iff (M := {m}) (Finset.mem_singleton_self m)
  exact fun hf => (clean_iff_not_bad.mp clean) (dirty_imp_bad hH (mem_dirtyPrefixes.mp hf).2)

/-- Use `.1` as the *economy of any selected source* (p10, on the original
prefix) and `.2` as the *selection of every economical explanation* (p14).
The `none` case has neither an assumed witness nor a dummy graph. -/
theorem columns {H : ℕ} {D : Finset ℚ} {r : ℕ → ℤ} {m : ℕ}
    (clean : Clean D r ((H : ℝ)^(1/1000 : ℝ)) m) :
    (∀ x ∈ source? H D r m, Economical H m (r m) x) ∧
    (∀ x ∈ D, Economical H m (r m) x → source? H D r m = some x) :=
  ⟨fun x hx => ((source_iff (Nat.cast_nonneg H) clean x).mp hx).2,
   fun x hx he => (source_iff (Nat.cast_nonneg H) clean x).mpr ⟨hx,he⟩⟩

end Erdos970.CleanSource15
