import Submission.ProxyScale

/-! # Light proxy scale and finite cardinality losses

The word family is first localized at a pair of anchors and a role palette,
then thinned to pairwise disjoint interiors. After dividing the resulting
edge count by the quadratic anchor cost, its remaining linear power of the
host size is absorbed by the anchored-subdivision threshold.
-/
open Filter Finset SimpleGraph Asymptotics
namespace Erdos571.CK

/-- Combine the clean-family, anchor-localization, and thinning estimates. -/
lemma light_loss {n d t E B A S P Q : ℕ} (hn : 0 < n)
    (hs : n * d^t ≤ E * S) (hp : S ≤ n^2 * B * P) (hq : P ≤ A * Q) :
    d^t ≤ (E*B*A) * n * Q := by
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n * d^t ≤ E * S := hs
    _ ≤ E * (n^2 * B * P) := Nat.mul_le_mul_left _ hp
    _ ≤ E * (n^2 * B * (A * Q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq)
    _ = n * ((E*B*A)*n*Q) := by ring

open scoped Classical in
/-- Arbitrary finite proxy graphs of the prescribed size/edge bounds contain `H`.
All path losses `E` (discarding non-light paths), `B` (partition by roles), and
`A` (conflict thinning) are fixed before choosing `C`. The proxy universe is
unconstrained. `l+1` is the edge path length in the matrix of terminal pairs. -/
theorem proxy_of_counts {W : Type*} (H : SimpleGraph W) (l K E B A : ℕ) {u : ℝ}
    (hr : 0 ≤ 1+u) (hden : 0 < (l:ℝ)+2-u)
    (hO : (fun m : ℕ => (extremalNumber m H : ℝ)) =O[atTop] (fun m => (m:ℝ)^(1+u)))
    (hK : 0<K) (hE : 0<E) (hB : 0<B) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∀ (n d S P Q : ℕ), 0<n →
      C * (n:ℝ)^(1 / ((l:ℝ)+2-u)) < d →
      n * d^(l+3) ≤ E*S → S ≤ n^2*B*P → P ≤ A*Q →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 2*K*d →
        G.edgeFinset.card = Q → H ⊑ G := by
  classical
  obtain ⟨M,hM,hbd⟩ := ProxyScale.global_upper H hr hO
  have hden' : 0 < ((l+1:ℕ):ℝ)+1-u := by push_cast; linarith
  obtain ⟨C,hC,-,hC'⟩ := ProxyScale.proxy_threshold (l+1) hden' (A := ((E*B*A : ℕ):ℝ))
    (B := M) (D := ((2*K : ℕ):ℝ)) (by positivity) hM (by positivity) 0
  refine ⟨C,hC,?_⟩
  intro n d S P Q hn hd hs hp hq V hV G hv he
  have hx : (((l+1:ℕ):ℝ)+1-u)⁻¹ = 1/((l:ℝ)+2-u) := by rw [one_div]; congr 1; push_cast; ring
  have hlt := hC' n (d:ℝ) hn (by simpa only [hx] using hd.le)
  have hLoss := light_loss hn hs hp hq
  have hLoss' : (d:ℝ)^((l+1)+2) ≤ (↑(E*B*A:ℕ) * (n:ℝ)) * (Q:ℝ) := by exact_mod_cast hLoss
  have h0 : 0 < (↑(E*B*A:ℕ) * (n:ℝ)) := by positivity
  have heL := (mul_lt_mul_iff_right₀ h0).mp (hlt.trans_le hLoss')
  have hv' : ((Fintype.card V:ℕ):ℝ) ≤ ↑(2*K:ℕ) * (d:ℝ) := by exact_mod_cast hv
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg (Fintype.card V)) hv' hr
  have hfinal := (hbd (Fintype.card V)).trans_lt ((mul_le_mul_of_nonneg_left hpow hM.le).trans_lt heL)
  apply IsContained.of_extremalNumber_lt_card_edgeFinset
  rw [he]
  exact_mod_cast hfinal
end Erdos571.CK
