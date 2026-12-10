import Submission.PathCapMain
import Submission.PathCapDescent
import Submission.PathCapTwo

/-! # Longer paths, §5 of `Erdos571SatelliteInduction.md`

* `dense_heavy_cap` and `cap_constants`: the fixed-orientation result, on
  ordered injective `pathGraph` copies. `Port.ample` gives a new simple path
  at each request and allows even the endpoints in the avoidance set.
* `prune_dense`, `Rich.clean`, `Clean.corrected_route`, `select_suffix`:
  independent core, extension and selection statements.
* `dense_obstruction`, `dense_obstruction_exact`: recursive admissibility,
  one-pin estimates and orientation-free descent on actual windows.
* `unoriented_cap_of_raw`: the induction interface when shorter obstructions
  are negligible. No density or orientation hypothesis on the admissible
  subfamily is required. A descent that stops at length two can instead be
  handed to `TwoPath.Abundant` using `some_abundant_of_heavy_two`.
-/
namespace E571.PathCap
open Finset
variable {n j k ℓ B d K L m : ℕ} {H : Host n}

/-- Name the observed side only *after* the orientation-free reduction. In
the even/even case choose the aligned candidate; otherwise either core side
works. `T j` can be chosen last since `pinBudget T j` uses only `T i`, `i<j`.
The same density scale works for every fixed threshold schedule. -/
theorem unoriented_cap_of_raw (hn : 0 < n) (hd : 0 < d) (reg : H.Regular d K) (hj : 3 ≤ j) (hjk : j ≤ k)
    (len : ℓ = k ∨ ℓ = k+1) (T : ℕ → ℕ) (O : Finset (Path H j)) (dense : n*d^j ≤ L*#O) (hm : 2*T j ≤ m)
    (raw : ∀ p ∈ O, Ample H j m (p.pt 0) (p.pt j))
    (short : ∀ i, 2 ≤ i → i < j → descentScale K L j * #(obstructions H T i) < n*d^i)
    (large : threshold K (2*descentScale K L j) j ℓ B (pinBudget T j) ≤ T j) :
    let C := scale K (2*descentScale K L j) j
    ∃ obs : Bool, ∀ core : Bool, (k%2=0 → j%2=0 → core=obs) → ∀ E : Finset (Fin n),
      C*#E ≤ n → Nonempty (Port H ℓ B d C core E) :=
  unoriented_cap hn hd reg hj hjk len (obstructions H T j)
    (dense_obstruction_at_length hd reg (by omega) T O dense hm raw short)
    (obstructions_onePin _ _ _) (obstructions_heavy _ _ _) large

end E571.PathCap
