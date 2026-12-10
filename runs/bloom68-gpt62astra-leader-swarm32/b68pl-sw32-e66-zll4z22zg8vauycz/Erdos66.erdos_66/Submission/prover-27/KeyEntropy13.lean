import Submission.RollKeys13

/-! # Endpoint-table entropy in a balanced rolling epoch

Promotes the bound on the cardinality of the literal keys to an exponential in the log of
the prefix modulus. The micro-label colors and one-step epoch growth are paid for only once;
in particular the bound uses `log L` at this stage, not the largest permitted `log L / log N`
from any other stage.
-/

namespace Erdos66.Roll
open Finset Filter
open scoped Topology
variable (M : Model)

/-- Counting the actual key image over an interval of one epoch costs at most four prefix
words in its logarithm. The hypotheses split a *single* spare `log L` between the epoch mesh
and the table of tag words. -/
lemma Model.card_epochKeys_exp {r : ℕ} (hU : 0 < M.U r) (hL : 1 < M.L r)
    (hr : M.U r ≤ M.N (r+1))
    (hg : Real.log (M.N (r+1)) - Real.log (M.N r) + Real.log (M.tagCap r) ≤ Real.log (M.L r))
    (keys : Finset Key) (hs : ∀ i ∈ keys, ∃ x < M.N (r+1), M.key r x = i) :
    (keys.card : ℝ) ≤ Real.exp (4 * Real.log (M.L r)) := by
  classical
  have h1 := M.card_keys_le fun i hi ↦ by obtain ⟨x,hx,h⟩ := hs i hi; exact ⟨x,hx.le,h⟩
  have hU' : M.U r ≠ 0 := hU.ne'
  have hL' : (M.L r) ≠ 0 := by omega
  have hN : M.N r ≠ 0 := Nat.mul_ne_zero hU' hL'
  have hN' : M.N (r+1) ≠ 0 := by omega
  have hc : M.tagCap r ≠ 0 := by
    have he := Finset.card_pos.mpr ⟨_, M.keyTag_mem r 0⟩
    have := M.card_tagMenu r
    omega
  have h2 : M.N (r+1) * M.tagCap r ≤ M.N r * M.L r := by
    have h : Real.log ((M.N (r+1) : ℝ) * M.tagCap r) ≤ Real.log ((M.N r : ℝ) * M.L r) := by
      rw [Real.log_mul (by exact_mod_cast hN') (by exact_mod_cast hc),
        Real.log_mul (by exact_mod_cast hN) (by exact_mod_cast hL')]
      linarith
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp h
  have h3 : (M.N (r+1)/M.U r) * M.tagCap r ≤ M.L r ^ 2 := by
    refine Nat.le_of_mul_le_mul_left ?_ hU
    calc M.U r * (M.N (r+1)/M.U r * M.tagCap r) = (M.N (r+1)/M.U r*M.U r)*M.tagCap r := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self (M.N (r+1)) (M.U r))
         _ ≤ _ := by simpa [Model.N,sq,mul_assoc] using h2
  have h4 : 1 ≤ M.N (r+1)/M.U r := by exact Nat.div_pos hr hU
  have h5 : keys.card ≤ M.L r ^ 4 := calc
    _ ≤ _ := h1
    _ ≤ M.L r * (2*(M.N (r+1)/M.U r)) * M.tagCap r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = (2*M.L r) * ((M.N (r+1)/M.U r) * M.tagCap r) := by ring
    _ ≤ (M.L r * M.L r) * M.L r ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) h3
    _ = _ := by ring
  rw [show 4 * Real.log (M.L r) = (4 : ℕ) * Real.log (M.L r) by norm_num,
    Real.exp_nat_mul, Real.exp_log (by positivity)]
  exact_mod_cast h5

/-- Unconditional coarse raw-target bound: a key supported on `[0,n]` can always be charged
to its (unique) key image index. No restriction on the size of the finite horizon table. -/
lemma Model.card_keys_le_raw {r n : ℕ} (keys : Finset Key)
    (hs : ∀ i ∈ keys, ∃ x ≤ n, M.key r x = i) : keys.card ≤ n + 1 := by
  classical
  let all := (range (n+1)).image (M.key r)
  have h : keys ⊆ all := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := hs i hi
    exact mem_image.mpr ⟨x, by simpa using hx, rfl⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp))

/-- Lift the pointwise estimate to either neighbor of the target stage. Only the actual
endpoint image, not the whole finite-horizon key universe, contributes to the entropy. -/
lemma Model.eventually_near_card {M : Model} (hU : ∀ r, 0 < M.U r) (hlMono : Monotone M.L)
    (hL : ∀ᶠ r : ℕ in atTop, 1 < M.L r) (hNun : ∀ r, M.U r ≤ M.N (r+1))
    (hg : ∀ᶠ r : ℕ in atTop, Real.log (M.N (r+1)) - Real.log (M.N r) ≤ Real.log (M.L r) / 2)
    (ht : ∀ᶠ r : ℕ in atTop, Real.log (M.tagCap r) ≤ Real.log (M.L r) / 2) :
    ∀ᶠ v : ℕ in atTop, ∀ r ≤ v, v ≤ r + 1 → ∀ keys : Finset Key,
      (∀ i ∈ keys, ∃ x < M.N (r+1), M.key r x = i) →
      (keys.card : ℝ) ≤ Real.exp (4 * Real.log (M.L v)) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((hL.and hg).and ht)
  filter_upwards [eventually_ge_atTop (a+1)] with v hv
  intro r hrv hvr keys hkeys
  obtain ⟨⟨hLr,hgr⟩,htr⟩ := ha r (by omega)
  apply (M.card_epochKeys_exp (hU r) hLr (hNun r) (by linarith) keys hkeys).trans
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast (Nat.zero_lt_of_lt hLr)) (by exact_mod_cast hlMono hrv)) (by norm_num))

end Erdos66.Roll

#print axioms Erdos66.Roll.Model.eventually_near_card
