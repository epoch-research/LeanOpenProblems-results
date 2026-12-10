import Submission.StabDefs713
import Submission.OffOrder713
import Submission.FanBinary713

/-! # Lower bounds for all orders under conjectured pure power laws -/
open Filter Finset SimpleGraph
open scoped Classical Topology
namespace Erdos713.FanPure
open Erdos713.FanGuest

abbrev PureLaw {V : Type*} (F : SimpleGraph V) := ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n F : ℝ)) (fun n : ℕ => c*(n:ℝ)^α)
abbrev Conj := ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card → PureLaw G

private theorem guest_law (h : Conj) (k : ℕ) : PureLaw (guest k) := by
  let F := guest k
  let q := Fintype.card (WV k (extra k) (pages k))
  let G : SimpleGraph (Fin q) := F.overFin rfl
  let e : F ≃g G := F.overFinIso rfl
  have hb : G.IsBipartite := (colorable_congr e).mp (w_isBipartite k _ _)
  have he : 2 ≤ G.edgeFinset.card := e.card_edgeFinset_eq ▸ w_two_edges k
  simpa only [PureLaw, ← extremalNumber_congr_right e] using h q G hb he

lemma threehalves {n : ℝ} (hn : 0 < n) : n^(3/2:ℝ) = n * Real.sqrt n := by
  rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add hn,Real.rpow_one,Real.sqrt_eq_rpow]

theorem binaryRatio {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    (k:ℝ) - k/(2:ℝ)^j ≤ (extremalNumber (fiberSize k*(2^j)^2) (guest k) : ℝ)/((fiberSize k*(2^j)^2 : ℕ):ℝ)^(3/2:ℝ) := by
  have hq : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
  have hbb := (Nat.cast_le (α:=ℝ)).mpr (binary_bound k j hk hj)
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hq,Nat.cast_one,fiberSize] at hbb ⊢
  have hx : 0 < (k:ℝ) := by exact_mod_cast hk
  have hy : 0 < (2:ℝ)^j := by positivity
  rw [threehalves (by positivity)]
  have heq : (4:ℝ)*k^2*((2:ℝ)^j)^2 = (2*(k:ℝ)*(2:ℝ)^j)^2 := by ring
  rw [heq,Real.sqrt_sq (by positivity),le_div_iff₀ (by positivity)]
  have htarget : ((k:ℝ)-k/(2:ℝ)^j) * ((2*k*(2:ℝ)^j)^2*(2*k*(2:ℝ)^j)) = (4*(k:ℝ)^2)^2*((2:ℝ)^j)^2*((2:ℝ)^j-1)/2 := by field_simp; ring
  rw [htarget]; linarith only [hbb]

lemma order_tendsto {r : ℕ} (hr : 0 < r) : Tendsto (fun j : ℕ => r*(2^j)^2) atTop atTop := by
  apply tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards with j
  have h : j ≤ 2^j := Nat.le_of_lt (Nat.lt_two_pow_self)
  exact h.trans <| by nlinarith only [hr, Nat.one_le_pow j (2:ℕ) (by decide),
    Nat.mul_le_mul_right ((2^j)^2) hr, Nat.le_mul_self (2^j)]

theorem eventually_lower (h : Conj) {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : t < (k:ℝ)) :
    ∀ᶠ n : ℕ in atTop, t*(n:ℝ)*Real.sqrt n ≤ (extremalNumber n (guest k):ℝ) := by
  obtain ⟨α,c,-,hc,hlaw⟩ := guest_law h k
  have hr : 0 < fiberSize k := by unfold fiberSize; positivity
  apply (OffOrder.power_lower_transfer_subseq (β:=3/2) hc hlaw (order_tendsto hr) ?_ t ht).mono
    <| fun n hn => ?_
  · intro u hu
    have hlim : Tendsto (fun j : ℕ => (k:ℝ) - k/(2:ℝ)^j) atTop (𝓝 (k:ℝ)) := by
      simpa using (tendsto_const_nhds (x:=(k:ℝ))).sub ((tendsto_const_nhds (x:=(k:ℝ))).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)))
    filter_upwards [eventually_gt_atTop 0,hlim.eventually_const_lt hu] with j hj hh
    exact hh.le.trans (binaryRatio hk hj)
  · by_cases hn0 : n = 0
    · subst n; simp
    · simpa only [threehalves (show 0 < (n:ℝ) by exact_mod_cast (Nat.pos_of_ne_zero hn0)), ←mul_assoc] using hn


open Erdos713.Stab in
private theorem attainable {W : Type} (F : SimpleGraph W) (h : F ≠ ⊥) (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), F.Free G ∧ flags G = 2*(extremalNumber n F:ℝ) := by
  classical
  obtain ⟨G, I, hg⟩ := exists_isExtremal_free (V:=Fin n) h
  have hh := hg.1
  have hed := card_edgeFinset_of_isExtremal_free hg
  rw [Fintype.card_fin] at hed
  refine ⟨G,hh,?_⟩
  replace hed : G.edgeFinset.card = extremalNumber n F := by convert! hed
  have hdeg := G.sum_degrees_eq_twice_card_edges
  calc
    flags G = ((∑ v, G.degree v : ℕ):ℝ) := by
      rw [Nat.cast_sum]; apply sum_congr rfl; intro v _
      apply congrArg Nat.cast; rw [← G.card_neighborFinset_eq_degree v]; apply congrArg Finset.card
      ext w; simp only [N, mem_neighborFinset]
    _ = _ := by rw [hdeg, hed]; norm_cast

open Erdos713.Stab in
theorem extremizers (h : Conj) {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), (guest k).Free G ∧ (1-η)*(2*k)*(n:ℝ)*Real.sqrt n ≤ flags G := by
  classical
  have hx : 0 < (k:ℝ) := by exact_mod_cast hk
  have hne : guest k ≠ ⊥ := by
    exact edgeFinset_nonempty.mp (card_pos.mp ((by decide : 0 < 2).trans_le (w_two_edges k)))
  filter_upwards [eventually_lower h hk (show (1-η)*(k:ℝ) < k by nlinarith only [mul_pos hη hx])] with n hn
  obtain ⟨G,hG,he⟩ := attainable _ hne n
  refine ⟨G,hG,?_⟩
  rw [he]
  linarith only [hn]

abbrev offOrder (k j : ℕ) := 2*fiberSize k*(2^j)^2

open Erdos713.Stab in
theorem offorder_extremizers (h : Conj) {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j : ℕ in atTop, ∃ G : SimpleGraph (Fin (offOrder k j)), (guest k).Free G ∧
      (1-η)*(2*k)*(offOrder k j:ℝ)*Real.sqrt (offOrder k j) ≤ flags G :=
  (order_tendsto (r:=2*fiberSize k) (by unfold fiberSize; positivity)).eventually (extremizers h hk hη)

end Erdos713.FanPure
