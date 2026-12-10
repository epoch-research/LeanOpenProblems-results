import Submission.Trident.TrimSample
import Submission.Trident.TrimSequence

/-!
# A trimming bridge using only the hereditary rough edge bound

For general forbidden `H` we do **not** need a second-moment hypothesis. If every
`H`-free graph on `s` vertices has at most `C s^{3/2}` edges, sampling gives
`∑_{v∈A} d(v) ≤ 8 C n √|A|`. This bounds the cost of isolating high-degree vertices
uniformly. The separate, stronger bound `degreeMoment_le` is available for actual fans.
-/

namespace Trident.Trim
open SimpleGraph Finset Filter
open scoped Topology

variable {W V : Type*} [Fintype V] {H : SimpleGraph W}

/-- An ordinary all-orders rough bound, sufficient on its own for degree tail control. -/
def RoughBound (H : SimpleGraph W) (C : ℝ) : Prop :=
  ∀ n, (extremalNumber n H : ℝ) ≤ C * edgeScale n

open Classical in
private theorem edges_of_rough {C : ℝ} (hr : RoughBound H C) (G : SimpleGraph V) (hg : H.Free G) :
    (G.edgeFinset.card : ℝ) ≤ C * edgeScale (Fintype.card V) :=
  (Nat.cast_le.mpr (card_edgeFinset_le_extremalNumber hg)).trans (hr _)

open Classical in
/-- Every set of `u` vertices touches at most `8 C n √u` edges, counted here with incidences. -/
theorem incident_bound_of_rough {C : ℝ} (hC : 0 ≤ C) (hr : RoughBound H C)
    (G : SimpleGraph V) (hg : H.Free G) (A : Finset V) :
    (∑ x ∈ A, (G.degree x:ℝ)) ≤ 8*C*Fintype.card V*Real.sqrt A.card := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  let n := Fintype.card V
  let u := A.card
  have hu : 0 < (u:ℝ) := Nat.cast_pos.mpr hA.card_pos
  obtain ⟨S,hS,h⟩ := exists_incident_sample G A
  let G' := G.induce (S : Set V)
  have hf : H.Free G' := fun h => hg (h.trans ⟨Copy.induce G _⟩)
  have he := edges_of_rough hr G' hf
  have hcard : Fintype.card (S : Set V) = S.card := by convert! Fintype.card_coe S
  rw [edgeScale_eq,hcard] at he
  have hS' : (S.card:ℝ) ≤ 2*u := by exact_mod_cast hS
  have hsqrt : Real.sqrt S.card ≤ 2*Real.sqrt u := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith
  have hbound : (G'.edgeFinset.card:ℝ) ≤ C * ((2*u)*(2*Real.sqrt u)) :=
    he.trans (by gcongr)
  have hr' : (u:ℝ)*(∑ x ∈ A, (G.degree x:ℝ)) ≤ n * (2*(G'.edgeFinset.card:ℝ)) := by
    exact_mod_cast h
  apply (mul_le_mul_iff_right₀ hu).mp
  apply hr'.trans
  calc
    _ ≤ (n:ℝ)*(2*(C*((2*u)*(2*Real.sqrt u)))) := by gcongr
    _ = _ := by change _ = (u:ℝ)*(8*C*n*Real.sqrt u); ring

open Classical in
/-- Finite tail bound from hereditary edge control. Use any positive integer `L` and
any degree multiplier `K ≥ 2 C L²`; the normalized loss is at most `8 C/L`. -/
theorem lossRatio_le_of_rough {C : ℝ} (hC : 0 < C) (hr : RoughBound H C)
    (G : SimpleGraph V) (hg : H.Free G) (L K : ℕ) (hL : 0 < L) (hK : 2*C*(L:ℝ)^2 ≤ K) :
    lossRatio G (degreeTrim G K) ≤ 8*C/L := by
  classical
  let n := Fintype.card V
  let A := high G K
  let u := A.card
  let e := G.edgeFinset.card - (degreeTrim G K).edgeFinset.card
  have hL' : (0:ℝ) < L := Nat.cast_pos.mpr hL
  rw [lossRatio,edgeScale_eq]
  change (e:ℝ)/((n:ℝ)*Real.sqrt n) ≤ 8*C/L
  rcases Nat.eq_zero_or_pos n with hn|hn
  · rw [hn]; simp; positivity
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs := Real.sqrt_pos.mpr hn'
  have hm : (u:ℝ)*((K:ℝ)*Real.sqrt n) ≤ 2*C*((n:ℝ)*Real.sqrt n) := calc
    _ = ∑ _ ∈ A, (K:ℝ)*Real.sqrt n := by simp [u]
    _ ≤ ∑ v ∈ A, (G.degree v:ℝ) := by
      apply sum_le_sum; intro v hv
      exact (show (K:ℝ)*Real.sqrt n < G.degree v from (mem_filter.mp hv).2).le
    _ ≤ ∑ v, (G.degree v:ℝ) := sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    _ = 2*(G.edgeFinset.card:ℝ) := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
    _ ≤ _ := by
      have h := edges_of_rough hr G hg
      rw [edgeScale_eq] at h
      change _ ≤ C*((n:ℝ)*Real.sqrt n) at h
      linarith
  have hm' : (u:ℝ)*K ≤ 2*C*n := (mul_le_mul_iff_left₀ hs).mp (by simpa only [mul_assoc] using hm)
  have huv : (u:ℝ)*(L:ℝ)^2 ≤ n := by
    apply (mul_le_mul_iff_right₀ (mul_pos (by norm_num : (0:ℝ)<2) hC)).mp
    have ht := (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg u)).trans hm'
    nlinarith only [ht]
  have hsu : Real.sqrt u * L ≤ Real.sqrt n := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] using huv
  have he : (e:ℝ) ≤ 8*C*n*Real.sqrt u := by
    apply le_trans _ (incident_bound_of_rough hC.le hr G hg A)
    exact_mod_cast lost_le_degree_sum G A
  apply (div_le_div_iff₀ (mul_pos hn' hs) hL').mpr
  calc
    _ ≤ (8*C*n*Real.sqrt u)*L := mul_le_mul_of_nonneg_right he hL'.le
    _ = (8*C*n)*(Real.sqrt u*L) := by ring
    _ ≤ (8*C*n)*Real.sqrt n := mul_le_mul_of_nonneg_left hsu (by positivity)
    _ = _ := by ring

/-- No fan or moment assumption: the hereditary rough bound implies uniform tail control. -/
theorem tailControl_of_rough {C : ℝ} (hC : 0 < C) (hr : RoughBound H C) : TailControl H := by
  intro j
  obtain ⟨L,hL⟩ := exists_nat_gt (8*C*((j:ℝ)+1))
  obtain ⟨K,hK⟩ := exists_nat_gt (2*C*(L:ℝ)^2)
  have hl : 0 < L := by exact_mod_cast (show (0:ℝ) < 8*C*((j:ℝ)+1) by positivity).trans hL
  refine ⟨max (j+1) K,le_max_left ..,fun n G hg => (lossRatio_le_of_rough hC hr G hg L _ hl
    (hK.le.trans (Nat.cast_le.mpr (le_max_right ..)))).trans ?_⟩
  rw [← one_div,div_le_div_iff₀ (Nat.cast_pos.mpr hl) (by positivity),one_mul]
  exact hL.le

/-- General hereditary tail-trim bridge, with just the rough extremal estimate and the
fixed-`K` bounded-degree excess property as inputs. -/
theorem trim_sequence_of_rough {k : ℕ} {C : ℝ} (hC : 0 < C) (hr : RoughBound H C)
    (hb : BoundedExcess H k) (N : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (N i)))
    (hN : Tendsto N atTop atTop) (hg : ∀ i, H.Free (G i)) :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧
      Tendsto (fun i => lossRatio (G i) (degreeTrim (G i) (K i))) atTop (𝓝 0) ∧
      Tendsto (fun i => excessRatio k (degreeTrim (G i) (K i))) atTop (𝓝 0) :=
  trim_sequence (tailControl_of_rough hC hr) hb N G hN hg

end Trident.Trim
