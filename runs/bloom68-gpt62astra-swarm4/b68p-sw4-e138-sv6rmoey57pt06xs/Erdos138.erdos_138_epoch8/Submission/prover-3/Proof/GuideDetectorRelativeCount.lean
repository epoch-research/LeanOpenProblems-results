import Submission.Proof.GuideDetectorCount

/-! # Variable-size subsets: one table balances every sufficiently large member -/

namespace Erdos138.GuideDetector

open Finset Filter
open scoped Topology

/-- Size may vary across the family. A member of size at least `4*t` receives
at least one quarter of each bit. Small members impose no requirement. -/
theorem relative_family {X : Type*} [Fintype X] [DecidableEq X] {t : ℕ}
    (S : Finset (Finset X)) (room : (S.card:ℝ)*2*(81/128:ℝ)^t < 1) :
    ∃ h : X → Fin 2, ∀ s∈S, 4*t ≤ s.card → ∀ c : Fin 2, s.card ≤ 4*(s.filter (h · = c)).card := by
  classical
  by_contra! bad
  let mass := (1/2:ℝ)^(Fintype.card X)
  let G := S.filter (fun s ↦ 4*t ≤ s.card)
  let I := G ×ˢ (univ : Finset (Fin 2))
  let W (h : X → Fin 2) (i : Finset X × Fin 2) :=
    (2:ℝ)^(i.1.card/4) * (mass * (1/2:ℝ)^(i.1.filter (h · = i.2)).card)
  have he (h : X → Fin 2) : mass ≤ ∑ i ∈ I, W h i := by
    obtain ⟨s,hs,hd,c,hc⟩ := bad h
    have hb : (1/2:ℝ)^(s.card/4) ≤ (1/2:ℝ)^(s.filter (h · = c)).card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc mass = (2:ℝ)^(s.card/4) * (mass * (1/2:ℝ)^(s.card/4)) := by
           rw [mul_left_comm, ←mul_pow]; norm_num
         _ ≤ W h (s,c) := by dsimp only [W]; gcongr
         _ ≤ _ := single_le_sum (fun i _ ↦ by dsimp only [W, mass]; positivity)
           (mem_product.mpr ⟨mem_filter.mpr ⟨hs,hd⟩,mem_univ c⟩ : (s,c) ∈ I)
  have hw (i : Finset X × Fin 2) (hi : i∈I) : (∑ h : X → Fin 2, W h i) ≤ (81/128:ℝ)^t := by
    have hd : 4*t ≤ i.1.card := (mem_filter.mp (mem_product.mp hi).1).2
    change (∑ h : X → Fin 2, (2:ℝ)^(i.1.card/4) * ((1/2:ℝ)^_ * (1/2:ℝ)^(i.1.filter (h · = i.2)).card)) ≤ _
    rw [←mul_sum, cube_moment]
    calc _ ≤ (2:ℝ)^(i.1.card/4) * (3/4:ℝ)^(4*(i.1.card/4)) := by
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
         _ = (81/128:ℝ)^(i.1.card/4) := by rw [pow_mul, ←mul_pow]; norm_num
         _ ≤ (81/128:ℝ)^t := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  apply room.not_ge
  calc 1 = ∑ _h : X → Fin 2, mass := by simp [mass]
       _ ≤ ∑ h : X → Fin 2, ∑ i ∈ I, W h i := sum_le_sum fun h _ ↦ he h
       _ ≤ ∑ i ∈ I, (81/128:ℝ)^t := by rw [sum_comm]; exact sum_le_sum hw
       _ = (G.card:ℝ)*2*(81/128:ℝ)^t := by simp [I]
       _ ≤ _ := by have hsize : G.card≤S.card := card_filter_le ..; gcongr

/-- A single exponential term dominates both the guide-cell and the external
mask trace counts. `a*t` slots, `b*t` equal-grid cuts, `C` mask cuts. -/
theorem relative_scale (a b C n r t₀ : ℕ) : ∃ t : ℕ, t₀ ≤ t ∧ 0<t ∧
    ((((2*(a*t)*(a*t+1)*(b*t+1)+1)^(2*n))*((2*(a*t)*(a*t+1)*(C+1)+1)^(2*r)):ℕ):ℝ)
      *2*(81/128:ℝ)^t < 1 := by
  let K := 2*a*(a+1)*(b+C+1)+1
  let P : ℝ := 2*(K:ℝ)^(2*(n+r))
  have hP : 0<P := by dsimp [P,K]; positivity
  have h := (tendsto_pow_const_div_const_pow_of_one_lt (6*(n+r))
    (by norm_num : (1:ℝ)<128/81)).eventually (gt_mem_nhds (inv_pos.mpr hP))
  obtain ⟨t,ht,ht₀,ht'⟩ := (h.and ((eventually_ge_atTop t₀).and (eventually_ge_atTop (1:ℕ)))).exists
  have ha : a*t+1 ≤ (a+1)*t := by nlinarith only [ht']
  have hb : b*t+1 ≤ (b+C+1)*t := by nlinarith only [ht', Nat.zero_le (C*t)]
  have hc : C+1 ≤ (b+C+1)*t := by nlinarith only [ht',Nat.mul_le_mul_left C ht',Nat.zero_le (b*t)]
  have hp : 1≤t^3 := one_le_pow₀ ht'
  have hbnd {u : ℕ} (hu : u≤(b+C+1)*t) : 2*(a*t)*(a*t+1)*u+1 ≤ K*t^3 := calc
    _ ≤ 2*(a*t)*((a+1)*t)*((b+C+1)*t)+t^3 := by gcongr
    _ = _ := by dsimp [K]; ring
  have hprod : (2*(a*t)*(a*t+1)*(b*t+1)+1)^(2*n)*(2*(a*t)*(a*t+1)*(C+1)+1)^(2*r) ≤
      K^(2*(n+r))*t^(6*(n+r)) := calc
    _ ≤ (K*t^3)^(2*n)*(K*t^3)^(2*r) := by
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (hbnd hb) _) (Nat.pow_le_pow_left (hbnd hc) _)
    _ = _ := by rw [←pow_add, ←Nat.mul_add, mul_pow, ←pow_mul, show 3*(2*(n+r))=6*(n+r) by omega]
  have ht'' : (t:ℝ)^(6*(n+r))*(81/128:ℝ)^t < P⁻¹ := by
    rw [show (81/128:ℝ) = (128/81:ℝ)⁻¹ by norm_num, inv_pow, ←div_eq_mul_inv]; exact ht
  refine ⟨t,ht₀,ht',?_⟩
  calc _ ≤ ((K^(2*(n+r))*t^(6*(n+r)):ℕ):ℝ)*2*(81/128:ℝ)^t := by gcongr
       _ = P*((t:ℝ)^(6*(n+r))*(81/128:ℝ)^t) := by dsimp only [P]; push_cast; ring
       _ < P*P⁻¹ := mul_lt_mul_of_pos_left ht'' hP
       _ = 1 := mul_inv_cancel₀ hP.ne'

end Erdos138.GuideDetector
