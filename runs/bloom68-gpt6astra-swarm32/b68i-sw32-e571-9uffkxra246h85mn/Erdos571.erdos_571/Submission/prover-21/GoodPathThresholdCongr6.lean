import Submission.GoodPaths24

/-!
# Finite-threshold dependence of admissible and good paths

For the canonical `GoodPaths24` definitions, admissibility at length `n`
depends only on thresholds at indices strictly below `n`, and goodness at
length `n` depends only on thresholds at indices at most `n`. In particular,
changing the current threshold preserves current admissibility and all
shorter good/admissible families. No positivity hypothesis is needed.
-/

namespace Erdos571.GoodPaths24

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Good paths of length `n` depend only on thresholds through index `n`. -/
theorem goodSequences_eq_of_threshold_eq_le (G : SimpleGraph V)
    {f g : ℕ → ℕ} (n : ℕ) (hfg : ∀ i ≤ n, f i = g i) :
    goodSequences G f n = goodSequences G g n := by
  classical
  revert hfg
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hfg
      have hshort : ∀ k : Fin n, goodSequences G f k.val = goodSequences G g k.val := by
        intro k
        exact ih k.val k.isLt (fun i hi => hfg i (hi.trans k.isLt.le))
      have hA : admissibleSequences G f n = admissibleSequences G g n := by
        ext p
        simp only [mem_admissibleSequences, hshort]
      rw [goodSequences_eq, goodSequences_eq, hA, hfg n le_rfl]

/-- Admissibility at length `n` does not depend on the current threshold. -/
theorem admissibleSequences_eq_of_threshold_eq_lt (G : SimpleGraph V)
    {f g : ℕ → ℕ} (n : ℕ) (hfg : ∀ i < n, f i = g i) :
    admissibleSequences G f n = admissibleSequences G g n := by
  classical
  have hshort : ∀ k : Fin n, goodSequences G f k.val = goodSequences G g k.val := by
    intro k
    exact goodSequences_eq_of_threshold_eq_le G k.val
      (fun i hi => hfg i (hi.trans_lt k.isLt))
  ext p
  simp only [mem_admissibleSequences, hshort]

/-- Membership form of threshold-prefix invariance for admissibility. -/
theorem mem_admissibleSequences_iff_of_threshold_eq_lt (G : SimpleGraph V)
    {f g : ℕ → ℕ} {n : ℕ} (hfg : ∀ i < n, f i = g i)
    (p : Fin (n + 1) → V) :
    p ∈ admissibleSequences G f n ↔ p ∈ admissibleSequences G g n := by
  rw [admissibleSequences_eq_of_threshold_eq_lt G n hfg]

/-- Membership form of threshold-prefix invariance for goodness. -/
theorem mem_goodSequences_iff_of_threshold_eq_le (G : SimpleGraph V)
    {f g : ℕ → ℕ} {n : ℕ} (hfg : ∀ i ≤ n, f i = g i)
    (p : Fin (n + 1) → V) :
    p ∈ goodSequences G f n ↔ p ∈ goodSequences G g n := by
  rw [goodSequences_eq_of_threshold_eq_le G n hfg]

theorem card_admissibleSequences_eq_of_threshold_eq_lt (G : SimpleGraph V)
    {f g : ℕ → ℕ} (n : ℕ) (hfg : ∀ i < n, f i = g i) :
    (admissibleSequences G f n).card = (admissibleSequences G g n).card := by
  rw [admissibleSequences_eq_of_threshold_eq_lt G n hfg]

theorem card_goodSequences_eq_of_threshold_eq_le (G : SimpleGraph V)
    {f g : ℕ → ℕ} (n : ℕ) (hfg : ∀ i ≤ n, f i = g i) :
    (goodSequences G f n).card = (goodSequences G g n).card := by
  rw [goodSequences_eq_of_threshold_eq_le G n hfg]

/-- Updating index `n` preserves admissibility at every length `k ≤ n`. -/
theorem admissibleSequences_update_of_le (G : SimpleGraph V) (f : ℕ → ℕ)
    {k n : ℕ} (hkn : k ≤ n) (M : ℕ) :
    admissibleSequences G (Function.update f n M) k = admissibleSequences G f k := by
  apply admissibleSequences_eq_of_threshold_eq_lt
  intro i hi
  exact Function.update_of_ne (Nat.ne_of_lt (hi.trans_le hkn)) M f

/-- Updating the current threshold preserves the current admissible family. -/
@[simp] theorem admissibleSequences_update (G : SimpleGraph V) (f : ℕ → ℕ) (n M : ℕ) :
    admissibleSequences G (Function.update f n M) n = admissibleSequences G f n :=
  admissibleSequences_update_of_le G f le_rfl M

/-- Updating index `n` preserves goodness at every strictly smaller length. -/
theorem goodSequences_update_of_lt (G : SimpleGraph V) (f : ℕ → ℕ)
    {k n : ℕ} (hkn : k < n) (M : ℕ) :
    goodSequences G (Function.update f n M) k = goodSequences G f k := by
  apply goodSequences_eq_of_threshold_eq_le
  intro i hi
  exact Function.update_of_ne (Nat.ne_of_lt (hi.trans_lt hkn)) M f

theorem card_admissibleSequences_update_of_le (G : SimpleGraph V) (f : ℕ → ℕ)
    {k n : ℕ} (hkn : k ≤ n) (M : ℕ) :
    (admissibleSequences G (Function.update f n M) k).card =
      (admissibleSequences G f k).card := by
  rw [admissibleSequences_update_of_le G f hkn M]

theorem card_goodSequences_update_of_lt (G : SimpleGraph V) (f : ℕ → ℕ)
    {k n : ℕ} (hkn : k < n) (M : ℕ) :
    (goodSequences G (Function.update f n M) k).card = (goodSequences G f k).card := by
  rw [goodSequences_update_of_lt G f hkn M]

section EndpointFibers

theorem between_admissibleSequences_eq_of_threshold_eq_lt (G : SimpleGraph V)
    {f g : ℕ → ℕ} (n : ℕ) (hfg : ∀ i < n, f i = g i) (u v : V) :
    between (admissibleSequences G f n) u v = between (admissibleSequences G g n) u v := by
  rw [admissibleSequences_eq_of_threshold_eq_lt G n hfg]

theorem between_goodSequences_eq_of_threshold_eq_le (G : SimpleGraph V)
    {f g : ℕ → ℕ} (n : ℕ) (hfg : ∀ i ≤ n, f i = g i) (u v : V) :
    between (goodSequences G f n) u v = between (goodSequences G g n) u v := by
  rw [goodSequences_eq_of_threshold_eq_le G n hfg]

theorem card_between_admissibleSequences_eq_of_threshold_eq_lt (G : SimpleGraph V)
    {f g : ℕ → ℕ} (n : ℕ) (hfg : ∀ i < n, f i = g i) (u v : V) :
    (between (admissibleSequences G f n) u v).card =
      (between (admissibleSequences G g n) u v).card := by
  rw [admissibleSequences_eq_of_threshold_eq_lt G n hfg]

theorem card_between_goodSequences_eq_of_threshold_eq_le (G : SimpleGraph V)
    {f g : ℕ → ℕ} (n : ℕ) (hfg : ∀ i ≤ n, f i = g i) (u v : V) :
    (between (goodSequences G f n) u v).card =
      (between (goodSequences G g n) u v).card := by
  rw [goodSequences_eq_of_threshold_eq_le G n hfg]

theorem between_admissibleSequences_update_of_le (G : SimpleGraph V) (f : ℕ → ℕ)
    {k n : ℕ} (hkn : k ≤ n) (M : ℕ) (u v : V) :
    between (admissibleSequences G (Function.update f n M) k) u v =
      between (admissibleSequences G f k) u v := by
  rw [admissibleSequences_update_of_le G f hkn M]

theorem between_goodSequences_update_of_lt (G : SimpleGraph V) (f : ℕ → ℕ)
    {k n : ℕ} (hkn : k < n) (M : ℕ) (u v : V) :
    between (goodSequences G (Function.update f n M) k) u v =
      between (goodSequences G f k) u v := by
  rw [goodSequences_update_of_lt G f hkn M]

theorem card_between_admissibleSequences_update_of_le (G : SimpleGraph V) (f : ℕ → ℕ)
    {k n : ℕ} (hkn : k ≤ n) (M : ℕ) (u v : V) :
    (between (admissibleSequences G (Function.update f n M) k) u v).card =
      (between (admissibleSequences G f k) u v).card := by
  rw [admissibleSequences_update_of_le G f hkn M]

theorem card_between_goodSequences_update_of_lt (G : SimpleGraph V) (f : ℕ → ℕ)
    {k n : ℕ} (hkn : k < n) (M : ℕ) (u v : V) :
    (between (goodSequences G (Function.update f n M) k) u v).card =
      (between (goodSequences G f k) u v).card := by
  rw [goodSequences_update_of_lt G f hkn M]

/-- With the earlier thresholds fixed, choosing the current threshold `M`
only changes the cutoff on the unchanged current admissible endpoint fiber. -/
theorem goodSequences_update_eq_filter (G : SimpleGraph V) (f : ℕ → ℕ) (n M : ℕ) :
    goodSequences G (Function.update f n M) n =
      (admissibleSequences G f n).filter (fun p =>
        (between (admissibleSequences G f n) (p 0) (p (Fin.last n))).card ≤ M) := by
  classical
  rw [goodSequences_eq, admissibleSequences_update, Function.update_self]

end EndpointFibers

end Erdos571.GoodPaths24
