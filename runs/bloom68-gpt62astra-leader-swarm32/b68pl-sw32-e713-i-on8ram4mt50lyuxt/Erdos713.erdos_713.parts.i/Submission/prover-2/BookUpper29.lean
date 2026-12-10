import FormalConjecturesUtil

/-!
# Absolute edge bound from book slots and reciprocals

`B` is the **ordered** edge count (twice the number of edges of an ordinary
graph).  A book with at most `r` disjoint pages contributes mean slot weight
at most `a = 1+r/2+r²/(2T)`, after allowing the fat-triangle overlap at
codegree threshold `T`. `K` bounds the discarded wedges per ordered edge.
-/

open Finset Filter

namespace Erdos713.BookUpper

section Finite
variable {V : Type*} [Fintype V]

/-- Hölder with exponents `(3, 3, 3)`, in a useful square-root-free form. -/
theorem cube_sum_le (d A C : V → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hA : ∀ i, 0 ≤ A i) (hC : ∀ i, 0 ≤ C i)
    (h : ∀ i, d i ^ 3 ≤ A i * C i) :
    (∑ i, d i)^3 ≤ (Fintype.card V : ℝ) * (∑ i, A i) * (∑ i, C i) := by
  classical
  have h₁ : (∑ i, d i)^2 ≤ (∑ i, √(d i)) * (∑ i, d i * √(d i)) :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun i _ => Real.sqrt_nonneg _) (fun i _ => mul_nonneg (hd _) (Real.sqrt_nonneg _))
      (fun i _ => by nlinarith [Real.sq_sqrt (hd i)])
  have h₂ : (∑ i, √(d i))^2 ≤ (Fintype.card V : ℝ) * ∑ i, d i := by
    simpa [Real.sq_sqrt (hd _)] using
      (sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun x => √(d x)))
  have h₃ : (∑ i, d i * √(d i))^2 ≤ (∑ i, A i) * ∑ i, C i :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => hA i) (fun i _ => hC i) (fun i _ => by
      rw [mul_pow, Real.sq_sqrt (hd _), ← pow_succ]
      exact h i)
  have h₄ := calc
    ((∑ i, d i) ^ 2)^2 ≤ ((∑ i, √(d i)) * ∑ i, d i * √(d i))^2 := by
      gcongr
    _ = (∑ i, √(d i))^2 * (∑ i, d i * √(d i))^2 := mul_pow ..
    _ ≤ ((Fintype.card V : ℝ) * ∑ i, d i) * ((∑ i, A i) * ∑ i, C i) := by
      exact mul_le_mul h₂ h₃ (sq_nonneg _) (mul_nonneg (by positivity) (sum_nonneg fun i _ => hd i))
  have h₀ : 0 ≤ ∑ i, d i := sum_nonneg fun i _ => hd i
  rcases h₀.eq_or_lt with hzero|hpos
  · rw [← hzero, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (mul_nonneg (by positivity) (sum_nonneg fun i _ => hA i)) (sum_nonneg fun i _ => hC i)
  · apply le_of_mul_le_mul_right (a := ∑ i, d i) _ hpos
    convert h₄ using 1 <;> ring

/-- Main deterministic weighted inequality.  The neighbor families need not
even be symmetric, and `w` is only required to be positive on listed arcs. -/
theorem cubic_bound (S : V → Finset V) (w : V → V → ℝ)
    (hw : ∀ i j, j ∈ S i → 0 < w i j) :
    (∑ i, ((S i).card : ℝ))^3 ≤ (Fintype.card V : ℝ) *
      (∑ i, ∑ j ∈ S i, w i j) * (∑ i, ∑ j ∈ S i, ((S i).card : ℝ) / w i j) := by
  classical
  apply cube_sum_le (fun i => ((S i).card : ℝ))
  · intro i; positivity
  · exact fun i => sum_nonneg (fun j hj => (hw i j hj).le)
  · exact fun i => sum_nonneg (fun j hj => div_nonneg (by positivity) (hw i j hj).le)
  · intro i
    have hrow : ((S i).card : ℝ)^2 ≤ (∑ j ∈ S i, w i j) * ∑ j ∈ S i, (1:ℝ)/w i j := by
      simpa using (sum_sq_le_sum_mul_sum_of_sq_le_mul (S i) (fun j hj => (hw i j hj).le)
        (fun j hj => show 0 ≤ (1:ℝ) / w i j by exact one_div_nonneg.mpr (hw i j hj).le)
        (r := fun _ => (1:ℝ)) (fun j hj => by simp [(hw i j hj).ne']))
    calc
      ((S i).card : ℝ)^3 = ((S i).card : ℝ)^2 * ((S i).card : ℝ) := by ring
      _ ≤ ((∑ j ∈ S i, w i j) * ∑ j ∈ S i, (1:ℝ)/w i j) * ((S i).card : ℝ) := by gcongr
      _ = (∑ j ∈ S i, w i j) * ∑ j ∈ S i, ((S i).card : ℝ) / w i j := by
        rw [mul_assoc]
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _; ring

/-- A polynomial bound and its explicit square-root consequence, specialized
to an upper bound on the two measured arc sums, without any regularity. -/
theorem finite_upper (S : V → Finset V) (w : V → V → ℝ)
    (hw : ∀ i j, j ∈ S i → 0 < w i j) (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hslots : (∑ i, ∑ j ∈ S i, w i j) ≤ a * ∑ i, ((S i).card : ℝ))
    (hwedges : (∑ i, ∑ j ∈ S i, ((S i).card : ℝ) / w i j) ≤
       (Fintype.card V : ℝ)^2 + K * ∑ i, ((S i).card : ℝ)) :
    let n : ℝ := Fintype.card V
    let B := ∑ i, ((S i).card : ℝ)
    B^2 ≤ n*a*(n^2+K*B) ∧ B ≤ √a * n * √n + a*K*n := by
  classical
  intro n B
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : B^3 ≤ n * (a*B) * (n^2+K*B) := (cubic_bound S w hw).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hslots hn) hwedges
      (sum_nonneg fun i _ => sum_nonneg fun j hj => div_nonneg (by positivity) (hw i j hj).le)
      (by positivity))
  have hq : B^2 ≤ n*a*(n^2+K*B) := by
    rcases hB.eq_or_lt with h|h
    · rw [← h, zero_pow (by decide : 2 ≠ 0)]; positivity
    · apply le_of_mul_le_mul_right (a := B) _ h
      calc
        _ = B^3 := by ring
        _ ≤ _ := hC
        _ = _ := by ring
  refine ⟨hq, ?_⟩
  by_contra! hlarge
  let m := √a*n*√n
  have hm : 0 ≤ m := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hn) (Real.sqrt_nonneg _)
  have hm2 : m^2 = n*a*n^2 := by simp only [m, mul_pow, Real.sq_sqrt hn, Real.sq_sqrt ha]; ring
  have hl : m < B - a*K*n := by dsimp [m]; linarith
  have hl' : m < B := lt_of_lt_of_le hl (sub_le_self _ (by positivity))
  have hh : m*m < (B-a*K*n)*B := by
    calc m*m ≤ m*B := mul_le_mul_of_nonneg_left hl'.le hm
         _ < _ := mul_lt_mul_of_pos_right hl (hm.trans_lt hl')
  nlinarith [hm2]

/-- Effective envelope coefficient from the maximum page count `r` and a
fat-pair cutoff `T` (compare `BookCount.total_wing_le`). -/
noncomputable def coeff (r T : ℕ) : ℝ := 1 + (r:ℝ)/2 + (r:ℝ)^2/(2*(T:ℝ))

/-- The absolute estimate directly from the natural-valued `total_wing_le`
count and the wedge bridge.  The constants have no dependence on `n`. -/
theorem upper_of_counts (S : V → Finset V) (W : V → V → ℕ) (r T : ℕ) (hT : 0 < T)
    (hslots : 2*T*(∑ i, ∑ j ∈ S i, W i j) ≤ (T*r+r^2)*(∑ i, (S i).card))
    (hwedges : (∑ i, ∑ j ∈ S i, ((S i).card : ℝ)/(1+(W i j:ℝ))) ≤
      (Fintype.card V:ℝ)^2 + (1+r+4*(r:ℝ)*T)*(∑ i, ((S i).card : ℝ))) :
    let n : ℝ := Fintype.card V
    let B := ∑ i, ((S i).card : ℝ)
    B^2 ≤ n*coeff r T*(n^2+(1+r+4*(r:ℝ)*T)*B) ∧
    B ≤ √(coeff r T)*n*√n + coeff r T*(1+r+4*(r:ℝ)*T)*n := by
  classical
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  apply finite_upper S (fun i j => 1 + (W i j:ℝ)) (fun _ _ _ => by positivity)
  · unfold coeff; positivity
  · positivity
  · have hwing : 2*(T:ℝ)*(∑ i, ∑ j ∈ S i, (W i j:ℝ)) ≤
                   (T*(r:ℝ)+(r:ℝ)^2)*(∑ i, ((S i).card:ℝ)) := by exact_mod_cast hslots
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, coeff]
    field_simp
    nlinarith only [hwing]
  · exact hwedges

end Finite
namespace Params

/-- Any threshold at least the square of the maximum book size (a cubic
threshold is equally permissible) keeps the overlap term below one. -/
theorem coeff_upper (r T : ℕ) (hT : (r+8)^2 ≤ T) : coeff r T ≤ (r:ℝ)/2+2 := by
  have h : ((r:ℝ)+8)^2 ≤ (T:ℝ) := by exact_mod_cast hT
  have hr : 0 ≤ (r:ℝ) := by positivity
  have hT' : 0 < (T:ℝ) := by nlinarith [sq_nonneg (r:ℝ)]
  unfold coeff
  have : (r:ℝ)^2 / (2*(T:ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (r:ℝ)])
  linarith

set_option maxHeartbeats 1000000 in
/-- Quantitative control needed by the uniform-in-`b` stability pipeline.
The three conclusions are exactly the unweighted arc count, slot-weighted arc
count, and reciprocal slot-weighted degree energy. -/
theorem inputs_of_counts {n b r T : ℕ} (S : Fin n → Finset (Fin n)) (W : Fin n → Fin n → ℕ)
    (hT : 0 < T) (hb : 0 < b) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hcoef : coeff r T ≤ (1+e)*(b:ℝ))
    (hscale₁ : coeff r T * (1+r+4*(r:ℝ)*T) ≤ e*√(b:ℝ)*√(n:ℝ))
    (hscale₂ : (1+r+4*(r:ℝ)*T)*3*√(b:ℝ) ≤ e*√(n:ℝ))
    (hslots : 2*T*(∑ i, ∑ j ∈ S i, W i j) ≤ (T*r+r^2)*(∑ i, (S i).card))
    (hwedges : (∑ i, ∑ j ∈ S i, ((S i).card : ℝ)/(1+(W i j:ℝ))) ≤
      (n:ℝ)^2 + (1+r+4*(r:ℝ)*T)*(∑ i, ((S i).card : ℝ))) :
    let D := √((b:ℝ)*n)
    let B := ∑ i, ((S i).card : ℝ)
    let w i j := (1+(W i j:ℝ))/(b:ℝ)
    B ≤ (1+2*e)*(n:ℝ)*D ∧
    (∑ i, ∑ j ∈ S i, w i j) ≤ (1+5*e)*(n:ℝ)*D ∧
    (∑ i, ∑ j ∈ S i, ((S i).card : ℝ)/(w i j)) ≤ (1+e)*(n:ℝ)*D^2 ∧
    (1+r+4*(r:ℝ)*T)*B ≤ e*(n:ℝ)^2 := by
  classical
  intro D B w
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hn : 0 ≤ (n:ℝ) := by positivity
  have ha : 0 ≤ coeff r T := by unfold coeff; positivity
  have hK : 0 ≤ (1+r+4*(r:ℝ)*T : ℝ) := by positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : D = √(b:ℝ)*√(n:ℝ) := Real.sqrt_mul hb'.le _
  obtain ⟨_,hupper⟩ := upper_of_counts S W r T hT hslots (by simpa using hwedges)
  simp only [Fintype.card_fin] at hupper
  have hroot : √(coeff r T) ≤ (1+e)*√(b:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb'.le]
    nlinarith [mul_nonneg (sq_nonneg e) hb'.le, mul_nonneg he.le hb'.le]
  have hu : B ≤ (1+2*e)*(n:ℝ)*D := by
    rw [hD]
    calc
      B ≤ √(coeff r T)*(n:ℝ)*√(n:ℝ)+(coeff r T*(1+r+4*(r:ℝ)*T))*(n:ℝ) := hupper
      _ ≤ ((1+e)*√(b:ℝ))*(n:ℝ)*√(n:ℝ)+(e*√(b:ℝ)*√(n:ℝ))*(n:ℝ) := by gcongr
      _ = _ := by ring
  have hw : (∑ i, ∑ j ∈ S i, (1+(W i j:ℝ))) ≤ coeff r T * B := by
    have hs : 2*(T:ℝ)*(∑ i, ∑ j ∈ S i, (W i j:ℝ)) ≤ (T*(r:ℝ)+(r:ℝ)^2)*B := by
      dsimp [B]; exact_mod_cast hslots
    have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, coeff]
    change B+_ ≤ _
    field_simp
    nlinarith only [hs]
  refine ⟨hu, ?_, ?_⟩
  · calc
      (∑ i, ∑ j ∈ S i, w i j) = (∑ i, ∑ j ∈ S i, (1+(W i j:ℝ)))/b := by
        simp_rw [w, Finset.sum_div]
      _ ≤ coeff r T * B / b := div_le_div_of_nonneg_right hw hb'.le
      _ ≤ ((1+e)*(b:ℝ))*B/b := by gcongr
      _ = (1+e)*B := by field_simp
      _ ≤ (1+e)*((1+2*e)*(n:ℝ)*D) := by gcongr
      _ = ((1+e)*(1+2*e))*(n:ℝ)*D := by ring
      _ ≤ (1+5*e)*(n:ℝ)*D := by
        have hcoeff : (1+e)*(1+2*e) ≤ 1+5*e := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he1)]
        gcongr
  · have hu' : B ≤ 3*(n:ℝ)*√(b:ℝ)*√(n:ℝ) := by
      rw [hD] at hu
      calc B ≤ (1+2*e)*(n:ℝ)*(√(b:ℝ)*√(n:ℝ)) := hu
           _ ≤ 3*(n:ℝ)*(√(b:ℝ)*√(n:ℝ)) := by gcongr; linarith
           _ = _ := by ring
    have herr : (1+r+4*(r:ℝ)*T)*B ≤ e*(n:ℝ)^2 := by
      calc
        _ ≤ (1+r+4*(r:ℝ)*T)*(3*(n:ℝ)*√(b:ℝ)*√(n:ℝ)) := mul_le_mul_of_nonneg_left hu' hK
        _ = ((1+r+4*(r:ℝ)*T)*3*√(b:ℝ)) * √(n:ℝ) * (n:ℝ) := by ring
        _ ≤ (e*√(n:ℝ))*√(n:ℝ)*(n:ℝ) := by gcongr
        _ = e*(n:ℝ)^2 := by rw [mul_assoc e, ← sq, Real.sq_sqrt hn]; ring
    refine ⟨?_, herr⟩
    calc
      (∑ i, ∑ j ∈ S i, ((S i).card : ℝ)/w i j) = (b:ℝ)*(∑ i, ∑ j ∈ S i, ((S i).card:ℝ)/(1+(W i j:ℝ))) := by
        simp only [w, Finset.mul_sum, div_div_eq_mul_div];
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j hj; ring
      _ ≤ b*((n:ℝ)^2+(1+r+4*(r:ℝ)*T)*B) := by gcongr
      _ ≤ b*((n:ℝ)^2+e*(n:ℝ)^2) := by gcongr
      _ = (1+e)*(n:ℝ)*D^2 := by dsimp [D]; rw [Real.sq_sqrt (by positivity)]; ring

/-- A fixed cutoff on the `n`-scale that also makes fat-triangle intersections
negligible when `b` goes to infinity. -/
def cutoff (r : ℕ) : ℕ := (r+8)^3

theorem cutoff_ge (r : ℕ) : 3*r+5 ≤ cutoff r := by unfold cutoff; nlinarith [Nat.zero_le (r^2),Nat.zero_le (r^3)]

theorem eventually_coef (C : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ b : ℕ in atTop, 0 < b ∧ C+1 ≤ b ∧
      coeff (2*b+C) (cutoff (2*b+C)) ≤ (1+e)*(b:ℝ) := by
  have hlim : ∀ᶠ b : ℕ in atTop, ((C:ℝ)/2+2)/e ≤ (b:ℝ) :=
    tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) _
  filter_upwards [hlim, eventually_ge_atTop (C+1)] with b hbc hb
  refine ⟨by omega,hb,?_⟩
  have hsq : ((2*b+C)+8)^2 ≤ cutoff (2*b+C) := by unfold cutoff; nlinarith
  have hh := coeff_upper (2*b+C) (cutoff (2*b+C)) hsq
  push_cast at hh
  have := (div_le_iff₀ he).mp hbc
  linarith

/-- Scale conditions for the fixed-`b`, large-`n` limit. -/
theorem eventually_scales (b r T : ℕ) (hb : 0 < b) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      coeff r T * (1+r+4*(r:ℝ)*T) ≤ e*√(b:ℝ)*√(n:ℝ) ∧
      (1+r+4*(r:ℝ)*T)*3*√(b:ℝ) ≤ e*√(n:ℝ) ∧ (T:ℝ) ≤ e*√((b:ℝ)*n) := by
  have hb' : 0 < √(b:ℝ) := by positivity
  have hlim : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tendsto_atTop.mp hlim ((coeff r T*(1+r+4*(r:ℝ)*T))/(e*√(b:ℝ))),
    tendsto_atTop.mp hlim (((1+r+4*(r:ℝ)*T)*3*√(b:ℝ))/e),
    tendsto_atTop.mp hlim ((T:ℝ)/(e*√(b:ℝ)))] with n h1 h2 h3
  rw [Real.sqrt_mul (by positivity : 0 ≤ (b:ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa [mul_comm, mul_left_comm, mul_assoc] using (div_le_iff₀ (mul_pos he hb')).mp h1
  · simpa [mul_comm] using (div_le_iff₀ he).mp h2
  · simpa [mul_comm, mul_left_comm, mul_assoc] using (div_le_iff₀ (mul_pos he hb')).mp h3

/-- Ready-to-use scalar inputs for near-sharp book stability. No power law,
regularity, or lower bound on the number of edges is needed for these upper
bounds. The application may choose `η=a²` for its stability parameter `a`.
`B` is the arc count; the right reciprocal wedge estimate uses the per-arc
bound `K = 1+r+4rT` on discarded wedges. -/
theorem eventual_inputs (C : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ b : ℕ in atTop, let r := 2*b+C; let T := cutoff r
      ∀ᶠ n : ℕ in atTop, let D := √((b:ℝ)*n)
        ∀ (S : Fin n → Finset (Fin n)) (W : Fin n → Fin n → ℕ),
        (∀ i j, j ∈ S i → W i j ≤ r) →
        2*T*(∑ i, ∑ j ∈ S i, W i j) ≤ (T*r+r^2)*(∑ i, (S i).card) →
        (∑ i, ∑ j ∈ S i, ((S i).card : ℝ)/(1+(W i j:ℝ))) ≤
          (n:ℝ)^2 + (1+r+4*(r:ℝ)*T)*(∑ i, ((S i).card : ℝ)) →
        let B := ∑ i, ((S i).card : ℝ)
        let w i j := (1+(W i j:ℝ))/(b:ℝ)
        0 < b ∧ 3*r+5 ≤ T ∧ (T:ℝ) ≤ η*D ∧ (∀ i j, j ∈ S i → 0 < w i j ∧ w i j ≤ 4) ∧
        B ≤ (1+η)*(n:ℝ)*D ∧
        (∑ i, ∑ j ∈ S i, w i j) ≤ (1+η)*(n:ℝ)*D ∧
        (∑ i, ∑ j ∈ S i, ((S i).card : ℝ)/w i j) ≤ (1+η)*(n:ℝ)*D^2 ∧
        (1+r+4*(r:ℝ)*T)*B ≤ η*(n:ℝ)^2 := by
  classical
  let e : ℝ := min (η/5) 1
  have he : 0 < e := lt_min (by positivity) one_pos
  have heη : 5*e ≤ η := by have := min_le_left (η/5) (1:ℝ); dsimp [e]; linarith
  have he₁ : e ≤ 1 := min_le_right _ _
  filter_upwards [eventually_coef C he] with b h
  obtain ⟨hb, hbC, hcoeff⟩ := h
  let r := 2*b+C
  let T := cutoff r
  change ∀ᶠ n:ℕ in atTop, _
  filter_upwards [eventually_scales b r T hb he] with n hn
  intro D S W hloc hslots hwedges B w
  have hrT := cutoff_ge r
  have hT : 0 < T := by dsimp [T]; omega
  obtain ⟨hB,hw,hrec,hbad⟩ := inputs_of_counts S W (r:=r) (T:=T) hT hb he he₁ hcoeff hn.1 hn.2.1 hslots hwedges
  refine ⟨hb,hrT,?_,?_,?_,?_,?_,?_⟩
  · exact hn.2.2.trans (by dsimp [D]; gcongr; linarith)
  · intro i j hj
    have hg : W i j ≤ 2*b+C := hloc i j hj
    have hp : 0 < (b:ℝ) := by exact_mod_cast hb
    have hc : 1 + W i j ≤ 4*b := by omega
    exact ⟨by dsimp [w]; positivity, (div_le_iff₀ hp).mpr (by exact_mod_cast hc)⟩
  · exact hB.trans (by dsimp [D]; gcongr; linarith)
  · exact hw.trans (by dsimp [D]; gcongr)
  · exact hrec.trans (by dsimp [D]; gcongr; linarith)
  · exact hbad.trans (by gcongr; linarith)

end Params

end Erdos713.BookUpper
