import Submission.CleanCloud
import Submission.CloudEmbed
import Submission.LightBound
import Submission.HeavyRoutes
import Submission.Regular

namespace Erdos571.Lift
open SimpleGraph Fintype Finset Asymptotics Filter

/-- Extend an eventual extremal estimate to a uniform estimate for all host sizes
up to any positive `N`.  The enlarged constant handles the finite initial interval. -/
private theorem upper_all {W : Type} (H : SimpleGraph W) {z : ℝ} (hz : 0 ≤ z)
    (h : (fun m : ℕ => (extremalNumber m H:ℝ)) =O[atTop] (fun m : ℕ => (m:ℝ)^z)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m N : ℕ, m ≤ N → 0 < N → (extremalNumber m H:ℝ) ≤ A*(N:ℝ)^z := by
  obtain ⟨B,hB,hbound⟩ := h.exists_nonneg
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hbound.bound
  let B' := ∑ i ∈ range n₀, (extremalNumber i H:ℝ)
  let A := max B B'
  have hA : 0 ≤ A := hB.trans (le_max_left ..)
  refine ⟨A,hA,?_⟩
  intro m N hm hN
  by_cases he : n₀ ≤ m
  · have hb : (extremalNumber m H:ℝ) ≤ B*(m:ℝ)^z := by simpa [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) z)] using hn₀ m he
    exact hb.trans (mul_le_mul (le_max_left ..) (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) hz)
      (Real.rpow_nonneg (by positivity) _) hA)
  · have hb : (extremalNumber m H:ℝ) ≤ B' := single_le_sum (f := fun i => (extremalNumber i H:ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_range.mpr (by omega))
    have h1 : 1 ≤ (N:ℝ)^z := Real.one_le_rpow (by exact_mod_cast hN) hz
    exact (hb.trans (le_max_right ..)).trans (le_mul_of_one_le_right hA h1)

/-- The two-apex `k`-path lift transforms the extra average-degree exponent `y`
into `1/(k+1-y)`. The heavy-block obstruction provides light paths; their
cloud has too many edges for the base graph unless the degree is small. -/
theorem apexLift_upper {W E : Type} [Fintype W] [Fintype E]
    (l r : E → W) (side : W → Bool) (hl : ∀ e, side (l e) = false)
    (hr : ∀ e, side (r e) = true) (hinj : Function.Injective (fun e => s(l e,r e)))
    (hconn : (base l r).Connected) (k : ℕ) (hk : 0 < k) (y : ℝ) (hy₀ : 0 ≤ y) (hy₁ : y < 1)
    (hbase : (fun n : ℕ => (extremalNumber n (base l r):ℝ)) =O[atTop] fun n : ℕ => (n:ℝ)^(1+y)) :
    (fun n : ℕ => (extremalNumber n (apexLift l r side k):ℝ)) =O[atTop]
      fun n : ℕ => (n:ℝ)^(1+1/((k:ℝ)+1-y)) := by
  let z := (k:ℝ)+1-y
  let x := 1/z
  have hz : 0 < z := by dsimp [z]; linarith [show 0 ≤ (k:ℝ) by positivity]
  have hx : 0 < x := one_div_pos.mpr hz
  obtain ⟨B,hB,hbound⟩ := upper_all _ (by linarith : 0 ≤ 1+y) hbase
  apply Erdos571.Regular.bigO_of_regular _ hx
  intro K hK
  let P (V : Type) [Fintype V] (G : SimpleGraph V) := ¬ Nonempty (Routes G l r side k)
  obtain ⟨S,hS⟩ := clean_cloud k K hk hK
  obtain ⟨M,dM,hM⟩ := light_bound P K k hK hk (heavy_routes l r side hl hr k) S
  obtain ⟨C,dC,hC⟩ := hS M
  let F : ℝ := (C:ℝ) * B * ((2*K:ℕ):ℝ) ^ (1+y)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let d := max dC dM
  refine ⟨max (d:ℝ) (F^x),?_⟩
  intro V _ _ G _ D hD hmin hmax hfree
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  have hnx : 1 ≤ (n:ℝ)^x := Real.one_le_rpow (by exact_mod_cast hn) hx.le
  by_cases hd : d ≤ D
  · have hp : P V G := fun ⟨t⟩ => hfree (t.contained hk)
    have hlight := hM V G D ((le_max_right ..).trans hd) hmax hp
    obtain ⟨Z,hZ⟩ := hC V G D ((le_max_left ..).trans hd) hmin hmax hlight
    have hs : Z.X.card + Z.Y.card ≤ (2*K)*D := by
      classical
      have heX : Z.X ⊆ G.neighborFinset (Z.a false) := fun w h => (G.mem_neighborFinset ..).mpr (Z.sx w h)
      have heY : Z.Y ⊆ G.neighborFinset (Z.a true) := fun w h => (G.mem_neighborFinset ..).mpr (Z.sy w h)
      have hX := (card_le_card heX).trans (hmax (Z.a false))
      have hY := (card_le_card heY).trans (hmax (Z.a true))
      nlinarith
    have he₁ := Z.bound l r side hl hr hinj hconn hp
    have he₂ := hbound _ _ hs (by positivity)
    have he₃ : (Z.edges.card:ℝ) ≤ B*(((2*K:ℕ):ℝ)*(D:ℝ))^(1+y) := by
      simpa only [Nat.cast_mul] using (le_trans (Nat.cast_le.mpr he₁ : (Z.edges.card:ℝ) ≤ _) he₂)
    have hg : (D:ℝ)^((k:ℝ)+2) ≤ (F*(n:ℝ)) * (D:ℝ)^(1+y) := by
      have h₁ : (D:ℝ)^(k+2) ≤ (C:ℝ) * n * Z.edges.card := by exact_mod_cast hZ
      have he := mul_le_mul_of_nonneg_left he₃ (show (0:ℝ) ≤ (C:ℝ)*n by positivity)
      rw [Real.mul_rpow (by positivity) (by positivity)] at he
      calc
        _ = (D:ℝ)^(k+2) := by norm_cast
        _ ≤ _ := h₁
        _ ≤ _ := he
        _ = _ := by dsimp [F]; ring
    have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
    have hdz : (D:ℝ)^z ≤ F*n := by
      apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hD' (1+y))).mp
      rw [← Real.rpow_add hD',show z+(1+y) = (k:ℝ)+2 by dsimp [z]; ring]
      exact hg
    have hh : (D:ℝ) ≤ (F*n)^x := by
      change (D:ℝ) ≤ _^(1/z)
      rw [one_div]
      exact (Real.le_rpow_inv_iff_of_pos hD'.le (mul_nonneg hF (Nat.cast_nonneg _)) hz).mpr hdz
    rw [Real.mul_rpow hF (Nat.cast_nonneg n)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hnx))
  · have hh : (D:ℝ) ≤ d := by exact_mod_cast (show D ≤ d by omega)
    have hd₀ : 0 ≤ max (d:ℝ) (F^x) := (Nat.cast_nonneg d).trans (le_max_left ..)
    exact (hh.trans (le_max_left ..)).trans (le_mul_of_one_le_right hd₀ hnx)

end Erdos571.Lift
