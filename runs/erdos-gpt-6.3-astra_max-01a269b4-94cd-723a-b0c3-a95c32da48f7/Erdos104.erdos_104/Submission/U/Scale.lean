import Submission.U.Base

noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology

-- Separation bounds the squared cosine uniformly away from one.
private lemma cosine (a : Frame) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    ∀ m n : ℝ, |m| ≤ a.K → |n| ≤ a.K → 1 ≤ a.K * |m-n| →
      (1+m*n)^2 < q^2*(1+m^2)*(1+n^2) := by
  have hk : 0 < a.K := zero_lt_one.trans_le a.hk
  have ht : Tendsto (fun q : ℝ => (1-q^2)*(1+a.K^2)^2) (𝓝[<] 1) (𝓝 0) := by
    simpa using (show Continuous (fun q : ℝ => (1-q^2)*(1+a.K^2)^2) by fun_prop).continuousWithinAt
      (s := Set.Iio 1) (x := 1) |>.tendsto
  have hu : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q ∧ q < 1 :=
    (eventually_gt_nhds zero_lt_one |>.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨q,⟨hq,hq1⟩,h⟩ := (hu.and (ht.eventually_lt tendsto_const_nhds
    (by positivity : (0:ℝ) < (1/a.K)^2))).exists
  refine ⟨q,hq,hq1,?_⟩
  intro m n hm hn hs
  have bound (x : ℝ) (hx : |x| ≤ a.K) : x^2 ≤ a.K^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hmn : (1-q^2)*((1+m^2)*(1+n^2)) ≤ (1-q^2)*(1+a.K^2)^2 := by
    have : 0 ≤ 1-q^2 := by nlinarith
    rw [pow_two (1+a.K^2)]
    gcongr _ * ((1+?_) * (1+?_)) <;> apply bound <;> assumption
  have hd := pow_le_pow_left₀ (by positivity) ((div_le_iff₀' hk).mpr hs) 2
  rw [sq_abs] at hd
  linarith only [hmn,h,hd]

private lemma shrink {b m n x r q d : ℝ} (hr : 0 < r) (hb : b^2 ≤ r^2*(1+m^2))
    (hq : 0 < q) (hd : q < d) (hc : (1+m*n)^2 < q^2*(1+m^2)*(1+n^2))
    (hx : |m-n| * |x-footX b m| ≤ (d-q)*r) :
    (b + (m-n)*x)^2 < (d*r)^2*(1+n^2) := by
  let s := Real.sqrt (1+n^2)
  have hs : s^2 = 1+n^2 := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hs0 := zero_lt_one.trans_le hs1
  let p := b + (m-n)*footX b m
  have he : p * (1+m^2) = b * (1+m*n) := by
    unfold p footX
    field_simp
    ring
  have hp : |p| < q*r*s := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, hs]
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 < (1+m^2)^2).le
    rw [← mul_pow, he, mul_pow]
    exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hc (by positivity : 0 < r^2*(1+m^2))).trans_eq (by ring))
  have hd0 := hq.trans hd
  rw [← hs, ← mul_pow, sq_lt_sq, abs_of_pos (by positivity : 0 < d*r*s)]
  calc
    _ = |p + (m-n)*(x-footX b m)| := by unfold p; congr 1; ring
    _ ≤ |p| + |(m-n)*(x-footX b m)| := abs_add_le _ _
    _ < q*r*s + (d-q)*r := add_lt_add_of_lt_of_le hp (by rwa [abs_mul])
    _ ≤ d*r*s := by linarith only [mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ (d-q)*r)]

theorem inward (a : Frame) : ∃ d e : ℝ, 0 < d ∧ d < 1 ∧ 0 < e ∧ e ≤ 1 ∧
    ∀ {τ : ℝ} {Y : Pulse a τ} {C F} {z : Lens Y C F} {l : Line z} {t : Trio z} {r : ℝ},
      0 < r → l.b^2 ≤ r^2*(1+l.m^2) → Along t l → |t.pt.1 - footX l.b l.m| ≤ e*r →
      ∀ j, j ≠ l.role → (t.lines j).b^2 < (d*r)^2*(1+(t.lines j).m^2) := by
  obtain ⟨q,hq,hq1,hc⟩ := cosine a
  obtain ⟨d,hd,hd1⟩ := exists_between hq1
  have hk : 0 < a.K := zero_lt_one.trans_le a.hk
  let e := min 1 ((d-q)/(2*a.K))
  have he : 0 < e := by unfold e; positivity
  refine ⟨d,e,hq.trans hd,hd1,he,min_le_left _ _,?_⟩
  intro τ Y C F z l t r hr hb ha hx j hj
  have hi := t.inc l.role
  rw [ha.data.1, ha.data.2.1] at hi
  have hrole : l.role ≠ (t.lines j).role := by rw [t.role]; exact hj.symm
  have heq : (t.lines j).b = l.b + (l.m - (t.lines j).m) * t.pt.1 := by
    linarith only [hi, t.inc j]
  rw [heq]
  apply shrink hr hb hq hd (hc _ _ l.mag (t.lines j).mag (Line.sep hrole))
  have hmn : |l.m - (t.lines j).m| ≤ 2*a.K := by
    rw [two_mul]; exact (abs_sub _ _).trans (add_le_add l.mag (t.lines j).mag)
  refine (mul_le_mul hmn hx (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀' (by positivity : 0 < 2*a.K)).mp
    (show e ≤ (d-q)/(2*a.K) from min_le_right _ _)) hr.le

end Erdos104.U
