import Submission.EG184.Defs
import Submission.EG184.RegionCore
import Submission.EG184.RegionGrowth
import Submission.EG184.RegionScales

/-!
# Core and layer selection for a dense graph

`exists_region` selects `S` and its one-layer enlargement `P` in the original
graph. The upper degree bound is only asserted *outside* `P`; vertices added
in `P \ S` satisfy the lower degree bound instead.
-/

universe u

namespace EG184

open Region

open Classical in
/-- Absolute constants, uniform over all sufficiently large finite dense graphs.
The witnesses use `B = 100^200`, `R = ⌈(log n)^(10*100^i)⌉₊` at the first slow
growth step, and `k = ⌈n^(1/100)⌉₊`. -/
theorem exists_region : ∃ B N0 : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    N0 ≤ n → (n:ℝ)^2 ≤ G.edgeFinset.card * (Real.log n)^8 →
    ∃ (S P : Finset V) (R k : ℕ),
      (100 ≤ R ∧ n ≤ R*S.card ∧ R^200 ≤ n ∧ 10000 ≤ k ∧ n ≤ k^100 ∧ 1000*k^99*R^122 ≤ n) ∧
      S ⊆ P ∧ P.card ≤ B*S.card ∧ ExpOn G S ((n:ℝ)/(R:ℝ)^2) ∧
      (∀ x ∈ P \ S, (n:ℝ)/(R:ℝ)^120 ≤ (nb G x S).card) ∧
      (∀ y ∉ P, ((nb G y S).card:ℝ) ≤ (n:ℝ)/(R:ℝ)^80) := by
  classical
  obtain ⟨N0,hN0⟩ := Filter.eventually_atTop.mp eventually_log_slack
  refine ⟨growthFactor, N0, ?_⟩
  intro V _ G
  let n := Fintype.card V
  let L := Real.log n
  dsimp only
  intro hlarge hd
  obtain ⟨hL,hlog⟩ := hN0 n hlarge
  change 1000000 ≤ L at hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hn : 0 < n := by
    by_contra! hz
    norm_num [L, Nat.le_zero.mp hz] at hL
  obtain ⟨K,hK2,hKsize,hcore⟩ := exists_dense_core G (n := n) rfl
    (show 4 < L by linarith) hd
  have hQ100 (j : ℕ) : 100 ≤ scale L j := by
    calc (100:ℝ) ≤ L := by linarith
         _ ≤ L^10 := le_self_pow₀ hL1 (by decide)
         _ ≤ scale L j := first_scale_le hL1 j
  obtain ⟨i,S,P,hg,hKS,hSP,hstop,he,hin,hout⟩ := select_layers G K (n := n) rfl hn
    (B := growthFactor) (Nat.one_le_pow 200 100 (by decide)) (scale L)
    (fun j ↦ (by norm_num : (2:ℝ) ≤ 100).trans (hQ100 j)) (scale_succ L)
    (by simpa only [scale_zero] using hcore)
  let Q := scale L i
  let R := ⌈Q⌉₊
  have hQ : 100 ≤ Q := hQ100 i
  have hQ0 : 0 < Q := by linarith
  have hQR : Q ≤ (R:ℝ) := Nat.le_ceil Q
  have hR : 100 ≤ R := by exact_mod_cast hQ.trans hQR
  have hnK : (n:ℝ) ≤ L^10 * K.card := by
    change (n:ℝ)/L^10 + 1 ≤ K.card at hKsize
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (by linarith only [hKsize])
  have hg' : (growthFactor:ℝ)^i * K.card ≤ n := by exact_mod_cast hg
  have hK0 : (0:ℝ) < K.card := by exact_mod_cast (show 0 < K.card by omega)
  have hbudget := (mul_le_mul_iff_left₀ hK0).mp (hg'.trans hnK)
  have hpow {j : ℕ} (hj : j ≤ 80000) : R^j ≤ n := ceil_scale_pow hn hL hlog hbudget hj
  obtain ⟨k,hk,hroot,hpay⟩ := exists_k hR (hpow (by decide))
  have hnS : (n:ℝ) ≤ (R:ℝ)*S.card := hnK.trans <| mul_le_mul
    ((first_scale_le hL1 i).trans hQR) (by exact_mod_cast Finset.card_le_card hKS)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨h80,h120⟩ := ceil_thresholds hQ
  refine ⟨S,P,R,k,⟨hR,by exact_mod_cast hnS,hpow (by decide),hk,hroot,hpay⟩,hSP,hstop,?_,?_,?_⟩
  · exact he.mono_rate (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (pow_pos hQ0 2)
      (pow_le_pow_left₀ hQ0.le hQR 2))
  · intro x hx
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (pow_pos hQ0 100) h120).trans (hin x hx)
  · intro y hy
    exact (hout y hy).le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n)
      (pow_pos (hQ0.trans_le hQR) 80) h80)

end EG184
