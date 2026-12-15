import Submission.Cells

/-! Apply the independent-cell estimate in the common residual of two sets,
  both when using the sets together and when separating them. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos128
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w x y z : V → ℝ}
variable {p K q a : ℝ}

lemma Save.flip (s : Save G z p K) : Save G z (1-p) K := by
  intro b a
  obtain ⟨u, hu, huz, hum, he⟩ := s b (-a)
  refine ⟨z-u, sub_nonneg.mpr huz, sub_le_self _ hu, by rw [mass_sub, hum]; ring, ?_⟩
  have h : a • (z-u - (1-p) • z) = -a • (u - p • z) := by
    funext i; simp; ring
  dsimp only at he ⊢
  rw [h]; linarith only [he]

lemma Bad.qdense (b : Bad G w) (hx : 0 ≤ x) (hz : 0 ≤ z) (hw : x + z ≤ w)
    (hm : mass x + q * mass z = 5) (s : Save G z p K) (ha : 0 ≤ a)
    (hl : a*p ≤ q) (hu : a*(1-p) ≤ 1-q) :
    4 + a^2 * p * (1-p) * K < E G x x + 2*q*E G z x + q^2*E G z z := by
  obtain ⟨u, hu₀, hu₁, hum, he⟩ := s (x + q • z) a
  let f := x + q • z + a • (u - p • z)
  have hf : mass f = 5 := by simp only [f, mass_add, mass_sub, mass_smul, hum]; linarith
  have hf₀ : 0 ≤ f := by
    intro i; simp only [f, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [show 0 ≤ x i from hx i, mul_nonneg ha (show 0 ≤ u i from hu₀ i),
      mul_le_mul_of_nonneg_right hl (show 0 ≤ z i from hz i)]
  have hf₁ : f ≤ w := by
    refine le_trans ?_ hw; intro i
    simp only [f, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (hu₁ i) ha,
      mul_le_mul_of_nonneg_right hu (show 0 ≤ z i from hz i)]
  change E G f f + _ ≤ _ at he
  conv_rhs at he => rw [E_sum, E_smul_left, E_smul_left, E_smul_right]
  linarith only [b.dense f hf₀ hf₁ hf.ge, he]

lemma Bad.better_profile (b : Bad G w) (hx : 0 ≤ x) (hxw : x ≤ w) (hz : z = w - x)
    (hs : 32/5 ≤ mass z) (hs' : mass z ≤ 13/2) :
    813/5000 * mass z ^ 2 ≤ E G z z ∧
    (16 + 13/50) * mass z ^ 2 <
      100 * E G x x + 10 * (2*mass z - 10) * E G w w := by
  have hz₀ : 0 ≤ z := hz.symm ▸ sub_nonneg.mpr hxw
  have hw : x+z = w := by rw [hz, add_sub_cancel]
  have hm : mass x + mass z = 10 := by rw [← mass_add, hw, b.total]
  have hp : 0 < mass z := by linarith
  let t := 5 / mass z
  have ht : t * mass z = 5 := div_mul_cancel₀ _ hp.ne'
  have ht₀ : 10/13 ≤ t := (le_div_iff₀ hp).mpr (by linarith)
  have ht₁ : t ≤ 25/32 := (div_le_iff₀ hp).mpr (by linarith)
  have h₀ : 0 ≤ t := by linarith
  have h₁ : 0 ≤ 1-t := by linarith
  have hzz : 4 < t^2 * E G z z := by
    have h := b.dense (t • z) (scale_pos h₀ hz₀)
      ((scale_le hz₀ (by linarith : t ≤ 1)).trans ((le_add_of_nonneg_left hx).trans_eq hw))
      (by rw [mass_smul, ht])
    rw [E_smul_left, E_smul_right] at h; linarith
  have hzz' : 4/25 * mass z ^ 2 < E G z z := by
    have h := mul_lt_mul_of_pos_right hzz (sq_pos_of_pos hp)
    rw [show t^2 * E G z z * mass z ^ 2 = (t*mass z)^2 * E G z z by ring, ht] at h
    linarith
  let K := (E G z z - 9*(377/500*(mass z/9)^2))/8
  have cs : Save G z (2/9) K := by
    have c := cells b.cf 9 2 (mass z/9) (by decide) (by decide) (by positivity) hz₀
      (by push_cast; ring)
    norm_num at c; exact c
  have hK : 13/200 ≤ (63/64:ℝ)^2 * (2/9) * (1-2/9) * K := by
    unfold K; nlinarith only [hzz', mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 32/5) hs]
  have h₃ : 4+13/200 < t^2 * E G z z := by
    have h := b.qdense (x := 0) le_rfl hz₀ (by rw [zero_add]; exact (le_add_of_nonneg_left hx).trans_eq hw)
      (q := t) (by rw [ht]; simp [mass]) cs.flip (a := 63/64) (by norm_num) (by linarith) (by linarith)
    have e : E G z 0 = 0 := by simp [E, nb]
    have e' : E G (0 : V → ℝ) 0 = 0 := by simp [E]
    rw [e, e'] at h; linarith only [h, hK]
  have h₄ : 4+13/200 < E G x x + 2*(1-t)*E G z x + (1-t)^2*E G z z := by
    have h := b.qdense hx hz₀ hw.le (q := 1-t) (by linarith) cs (a := 63/64)
      (by norm_num) (by linarith) (by linarith)
    linarith only [h, hK]
  constructor
  · have h := mul_lt_mul_of_pos_right h₃ (sq_pos_of_pos hp)
    rw [show t^2 * E G z z * mass z ^ 2 = (t*mass z)^2 * E G z z by ring, ht] at h
    linarith
  have he : E G w w = E G x x + 2 * E G z x + E G z z := by
    exact hw ▸ E_sum G x z
  have ha : 4+13/200 < t*(1-t)*E G w w + t^2*E G x x := by
    rw [he]
    linarith only [mul_lt_mul_of_pos_left h₄ (by linarith : 0 < t),
      mul_le_mul_of_nonneg_left h₃.le h₁]
  have h := mul_lt_mul_of_pos_right ha (sq_pos_of_pos hp)
  rw [show (t*(1-t)*E G w w + t^2*E G x x) * mass z^2 =
    t*mass z*(mass z-t*mass z)*E G w w + (t*mass z)^2 * E G x x by ring, ht] at h
  linarith only [h]

private lemma opp_arith {a P : ℝ} (h : 16 + a^2 * (399/1000) < (2*a-a^2)*P)
    (ha : 0 ≤ a) (ha' : a ≤ 1) : 16389/1000 < P := by
  by_contra! hp
  have h₁ : 0 ≤ 2*a-a^2 := by nlinarith
  linarith only [h, mul_le_mul_of_nonneg_left hp h₁,
    sq_nonneg (a - 16389/16788)]

lemma Bad.better_opposite (b : Bad G w)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : x+y+z = w)
    (ex : E G x x = 0) (ey : E G y y = 0)
    (mx : mass x < 5) (my : mass y < 5) (hs : 32/5 ≤ mass z)
    (hc : 813/5000 * mass z ^ 2 ≤ E G z z) :
    16389/1000 + 2 * E G x y < E G w w := by
  have ht : 0 < mass z := by linarith
  have hm : mass x + mass y + mass z = 10 := by rw [← mass_add, ← mass_add, hw, b.total]
  let q := (5 - mass x)/mass z
  have hq : 0 < q := div_pos (sub_pos.mpr mx) ht
  have hq' : 0 < 1-q := sub_pos.mpr ((div_lt_one ht).mpr (by linarith))
  have hqz : q*mass z = 5-mass x := div_mul_cancel₀ _ ht.ne'
  let a := 2 * min q (1-q)
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (le_min hq.le hq'.le)
  have hu : a*(1/2) ≤ q := by unfold a; linarith only [min_le_left q (1-q)]
  have hv : a*(1/2) ≤ 1-q := by unfold a; linarith only [min_le_right q (1-q)]
  have ha' : a ≤ 1 := by linarith
  have ha'' : 2*a - a^2 = 4*q*(1-q) := by
    unfold a; rcases le_total q (1-q) with h|h
    · rw [min_eq_left h]; ring
    · rw [min_eq_right h]; ring
  have cs : Save G z (1/2) (399/1000) := by
    have c := cells b.cf 8 4 (mass z/8) (by decide) (by decide) (by positivity) hz
      (by push_cast; ring)
    rw [show (↑(4:ℕ):ℝ)/↑(8:ℕ) = 1/2 by norm_num] at c
    apply c.weaken (by norm_num) (by norm_num)
    push_cast
    nlinarith only [hc, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 32/5) hs]
  have hwx : x + z ≤ w := by rw [← hw]; exact add_le_add (le_add_of_nonneg_right hy) le_rfl
  have hwy : y + z ≤ w := by rw [← hw]; exact add_le_add (le_add_of_nonneg_left hx) le_rfl
  have dx := b.qdense hx hz hwx (q := q) (by linarith) cs ha hu (by linarith)
  have dy := b.qdense hy hz hwy (q := 1-q) (by linarith) cs ha hv (by linarith)
  rw [ex] at dx; rw [ey] at dy
  have he : E G w w = 2 * E G x y + 2 * E G z x + 2 * E G z y + E G z z := by
    calc
      E G w w = E G (x+y+z) (x+y+z) := by rw [hw]
      _ = _ := by rw [E_sum, E_sum, E_add_right, E_comm G y x, ex, ey]; ring
  apply lt_sub_iff_add_lt.mp
  refine opp_arith ?_ ha ha'
  rw [ha'', he]
  linarith only [mul_lt_mul_of_pos_left dx hq', mul_lt_mul_of_pos_left dy hq]

lemma Bad.combine (b : Bad G w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ w)
    (ex : E G x x = 0) (ey : E G y y = 0)
    (h : mass x + mass y = E G w w / 5) :
    18 < E G w w := by
  by_contra! hr
  let z := w - (x+y)
  have hm : mass z = 10 - E G w w / 5 := by simp [z, b.total, h]
  have hs : 32/5 ≤ mass z := by linarith
  have hs' : mass z ≤ 13/2 := by linarith [b.lower]
  obtain ⟨hc, hu⟩ := b.better_profile (add_nonneg hx hy) hxy rfl hs hs'
  change _ * mass z ^ 2 < _ + 10 * (2 * mass z - 10) * _ at hu
  have hv := b.better_opposite hx hy (z := z) (sub_nonneg.mpr hxy)
    (by unfold z; rw [add_sub_cancel]) ex ey (by linarith [mass_nonneg hy])
    (by linarith [mass_nonneg hx]) hs hc
  rw [E_sum, ex, ey, E_comm G y x, hm] at hu
  linarith only [hu, hv, hr, sq_nonneg (E G w w - 18)]

/-- In a counterexample more than 18% of the ordered pairs must be edges. -/
theorem Bad.lower18 (b : Bad G w) : 18 < E G w w := by
  obtain ⟨i, j, hij, h⟩ := b.large_edge
  have hw : near G w i + near G w j ≤ w := by
    intro k; simp only [Pi.add_apply, near]
    by_cases hi : G.Adj i k
    · simp [hi, not_triangle b.cf hij hi]
    · by_cases hj : G.Adj j k
      · simp [hi, hj]
      · simpa [hi, hj] using (show 0 ≤ w k from b.pos k)
  let t := min (E G w w / 5) (nb G w i)
  have ht : 0 ≤ t := le_min (div_nonneg (E_pos G b.pos b.pos) (by norm_num)) (nb_pos G b.pos i)
  obtain ⟨x, hx, hx', hm⟩ := trim (near_pos G b.pos i) ht (min_le_right _ _)
  have h₁ : 0 ≤ E G w w / 5 - t := sub_nonneg.mpr (min_le_left _ _)
  have h₂ : E G w w / 5 - t ≤ mass (near G w j) := by
    rw [mass_near, sub_le_comm]
    exact le_min (sub_le_self _ (nb_pos G b.pos j)) (by linarith)
  obtain ⟨y, hy, hy', hm'⟩ := trim (near_pos G b.pos j) h₁ h₂
  exact b.combine hx hy ((add_le_add hx' hy').trans hw)
    (E_zero_of_le hx hx' (E_near b.cf _ _)) (E_zero_of_le hy hy' (E_near b.cf _ _))
    (by rw [hm, hm']; ring)

end Erdos128
