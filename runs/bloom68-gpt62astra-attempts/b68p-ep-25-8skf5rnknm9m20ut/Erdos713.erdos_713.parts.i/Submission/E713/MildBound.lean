import Submission.E713.MildScalar
import Submission.E713.MildTurns

/-! # Edge bound on the regularized bipartite cut

The only forbidden-graph estimate here is `MixedLink.link_one`. The other
inputs are upper degree bounds and the ordered two-sided incidence identities. -/
namespace E713.MildProof
open Finset SimpleGraph MixedLink
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The side-preserving exclusion, independent of all subsequent layer choices. -/
abbrev freeRel (R : X → Y → Prop) := (⟨R,∅,∅,⊥⟩ : Data X Y).Free

/-- On a regularized cut the square-root term is linear in `k sqrt(n) e`. -/
lemma link_cap {d : Data X Y} (hf : d.Free) {K k b n D e : ℕ} (hb : Bounds d K (2*k) b)
    (hy : Fintype.card Y ≤ n) (hk : k ≤ n) (hslots : K*d.W.card ≤ n*D^2)
    (hreg : n*D ≤ 4096*e) :
    (d.S : ℝ) ≤ k * (4*(n : ℝ)^2 + 1048576 * Real.sqrt n * e) := by
  have hY : (Fintype.card Y : ℝ) ≤ n := by exact_mod_cast hy
  have hH : (d.H.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ d.H).trans hy
  have hKM : (K : ℝ)*d.W.card ≤ n*(D : ℝ)^2 := by exact_mod_cast hslots
  have hnD : (n : ℝ)*D ≤ 4096*e := by exact_mod_cast hreg
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hsqrt : Real.sqrt ((K : ℝ)*d.W.card*d.H.card*Fintype.card Y) ≤ Real.sqrt n * (n*D) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    calc
      _ ≤ (n*(D : ℝ)^2)*(n : ℝ)*n := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have h := link_one hf hb
  push_cast at h
  calc
    (d.S : ℝ) ≤ _ := h
    _ ≤ (2*(k : ℝ))^2*n + 128*(2*k)*(Real.sqrt n*(4096*e)) := by
      gcongr; exact hsqrt.trans (mul_le_mul_of_nonneg_left hnD (Real.sqrt_nonneg _))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hkn (show 0 ≤ (k : ℝ)*n by positivity)]

/-- Uniform bound on raw rectangle count for a specified pair of layers. This
includes the case of a witness layer too small for private terminals. -/
theorem rectangles_bound (R : X → Y → Prop) (hf : freeRel R) {n D k : ℕ} (hn : 0 < n)
    (hx : Fintype.card X ≤ n) (hy : Fintype.card Y ≤ n) (hk : k ≤ n)
    (dx : ∀ x, deg R x ≤ D) (dy : ∀ y, deg (tr R) y ≤ D) (hreg : n*D ≤ 4096*edges R) (K : ℕ) :
    ((∑ A ∈ pool R K, rectangles R (pool (tr R) k) A : ℕ) : ℝ) ≤
      3600*(n : ℝ)^2 + 1000*mass (tr R) k + 100*D*edges R +
        levels (n^2)*k*(4*(n : ℝ)^2 + 1048576*Real.sqrt n*edges R) := by
  by_cases hK : K < 29
  · have h : ∑ A ∈ pool R K, rectangles R (pool (tr R) k) A ≤ 3600*n^2 :=
      (small_layer R _ hK).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _))
    apply (show ((∑ A ∈ pool R K, rectangles R (pool (tr R) k) A : ℕ) : ℝ) ≤ 3600*(n : ℝ)^2 by exact_mod_cast h).trans
    linarith only [show 0 ≤ (1000:ℝ)*mass (tr R) k by positivity,
      show 0 ≤ (100:ℝ)*D*edges R by positivity, show 0 ≤ (levels (n^2):ℝ)*k*(4*(n:ℝ)^2 + 1048576*Real.sqrt n*edges R) by positivity]
  let d := mixedData R k K
  have cap (A) (_ : A ∈ d.W) : (d.N A).card ≤ D := (code_le_deg R A).trans (dx _)
  have hN (h : Y) : (d.F h).card ≤ n^2 := by
    apply (card_le_univ _).trans; simpa [sq] using Nat.mul_le_mul hx hx
  obtain ⟨b,hb,_,hret⟩ := retained_turns d (by positivity : 0 < n^2) cap hN
  have hrow : ∑ h, (d.row h).card = edges R := edges_tr R
  rw [hrow,show (∑ h, rawRow d h) = _ from raw_rectangles R k K,
      show (∑ h, pointMass d h) = _ from layer_point_mass R k K] at hret
  have hs := link_cap (d := hubLayer d b) hf (layer_bounds R (by omega : 29 ≤ K) hb) hy hk
    ((slots_cap R dy K).trans (Nat.mul_le_mul_right _ hy)) hreg
  calc
    _ ≤ 1000*(mass (tr R) k : ℝ) + 100*D*edges R + levels (n^2)*( (hubLayer d b).S : ℝ) := by exact_mod_cast hret
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (levels (n^2))), sq_nonneg (n : ℝ)]

/-- Bound for every disjoint free cut regular at its own edge scale (the ambient
order `n` only bounds side sizes). -/
theorem regular_bound (R : X → Y → Prop) (hf : freeRel R) {n D : ℕ} (hn : 0 < n)
    (hx : Fintype.card X ≤ n) (hy : Fintype.card Y ≤ n)
    (dx : ∀ x, deg R x ≤ D) (dy : ∀ y, deg (tr R) y ≤ D) (hreg : n*D ≤ 4096*edges R) :
    (edges R : ℝ) ≤ 8000000*(levels (n^2) : ℝ)^3*((n : ℝ)*Real.sqrt n) := by
  obtain ⟨k,hk,hkn,hcs⟩ := first_layer (tr R) hn hx
  rw [edges_tr] at hcs
  obtain ⟨K,_,_,hopp⟩ := opposite_layer R hn hy k
  let B := levels (n^2)
  let T := mass (tr R) k
  let Q := ∑ A ∈ pool R K, rectangles R (pool (tr R) k) A
  have hB : levels n ≤ B := Nat.succ_le_succ (Nat.log_mono_right (by nlinarith only [Nat.succ_le_of_lt hn] : n ≤ n^2))
  apply layer_algebra (r := Real.sqrt n) (T := T) (k := k) (D := D)
  · simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  · exact Real.sq_sqrt (Nat.cast_nonneg _)
  · exact_mod_cast Nat.le_add_left 1 (Nat.log 2 (n^2))
  · exact_mod_cast hk
  · positivity
  · exact_mod_cast hreg
  · have h : edges R ^ 2 ≤ n*(edges R + B*T) := hcs.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hB) _))
    exact_mod_cast h
  · have h : T ≤ 2*k*n^2 := (mass_cap (tr R) k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 2))
    exact_mod_cast h
  · have h : k*T ≤ T + B*Q := hopp.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hB) _)
    have h' : (k : ℝ)*T ≤ T + (B : ℝ)*Q := by exact_mod_cast h
    apply h'.trans; gcongr
    exact rectangles_bound R hf hn hx hy hkn dx dy hreg K

end
end E713.MildProof
