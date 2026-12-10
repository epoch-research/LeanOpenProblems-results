import Submission.RouteBase
import Submission.LinkLift

/-! The paired-anchor upper-bound transfer from a large list of paths. -/
namespace T571
open Finset PairedLink

/-- Cancel the link's degree factor before taking the reciprocal power. -/
private theorem degree_from_link_bound (m : ℕ) {δ B n x : ℝ} (h1 : δ < 1)
    (hB : 0 ≤ B) (hn : 0 ≤ n) (hx : 0 < x)
    (h : x^(m+3) ≤ B*n*x^(1+δ)) :
    x ≤ (⌈B ^ (1 / ((m : ℝ)+2-δ))⌉₊ : ℕ) * n ^ (1 / ((m : ℝ)+2-δ)) := by
  let t := (m : ℝ)+2-δ
  have ht : 0 < t := by dsimp [t]; linarith [show (0 : ℝ) ≤ m by positivity]
  have he : t+(1+δ) = ((m+3 : ℕ) : ℝ) := by dsimp [t]; push_cast; ring
  have hpow : x^t ≤ B*n := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx (1+δ))
    rwa [← Real.rpow_add hx,he,Real.rpow_natCast]
  calc
    x = (x^t)^(1/t) := by rw [one_div,Real.rpow_rpow_inv hx.le ht.ne']
    _ ≤ (B*n)^(1/t) := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hpow (by positivity)
    _ = B^(1/t) * n^(1/t) := Real.mul_rpow hB hn
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.rpow_nonneg hn _)

/-- A `Lists` packet in a stretch-free almost-regular host gives a small
`D`-free role-colored link. Comparing its edge bounds gives the claimed
regular exponent. `D.Simple` ensures that no two edges request the same path. -/
theorem stretch_regularUpper_of_lists (D : Diagram) (m : ℕ) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) (hu : Upper D δ) (hl : Lists D m) (hsimp : D.Simple) :
    RegularUpper (stretch D m) (1 / ((m : ℝ)+2-δ)) := by
  classical
  obtain ⟨A,hA,upper⟩ := hu
  intro K
  obtain ⟨C,d₀,_,lists⟩ := hl K
  let F := C*((m+1)*C)
  let B := (F : ℝ) * A * ((2*K : ℕ) : ℝ)^(1+δ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨⌈B^(1/((m : ℝ)+2-δ))⌉₊, max d₀ 1, ?_⟩
  intro X _ _ G c d hc ha hd avoid
  have hdpos : 0 < d := by omega
  obtain ⟨u,v,P,huv,hpath,large,sep,cap,hit⟩ := lists X G c d hc ha ((le_max_left ..).trans hd) avoid
  obtain ⟨Q,sub,clean,kept⟩ := thin P C cap hit
  have h : Rooted Q G u v := fun p hp ↦ hpath p (sub hp)
  have hs : ByPosition Q := fun p hp q hq ↦ sep p (sub hp) q (sub hq)
  have cnt : d^(m+3) ≤ F * Fintype.card X * Q.card := calc
    _ ≤ C * Fintype.card X * P.card := large
    _ ≤ C * Fintype.card X * (((m+1)*C) * Q.card) := Nat.mul_le_mul_left _ kept
    _ = _ := by dsimp only [F]; ring
  have hne : Q.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty,card_empty,mul_zero] at cnt
    exact (pow_pos hdpos _).not_ge cnt
  have free : ¬ D.Fits (graph Q) Sigma.fst := fun fit ↦
    avoid (lift_fit D hsimp hc huv hne h hs clean fit)
  have hq : (Q.card : ℝ) ≤ A * (((2*K : ℕ) : ℝ) * d)^(1+δ) := calc
    _ ≤ (ec (graph Q) : ℝ) := by exact_mod_cast paths_le_edges clean
    _ ≤ A * (Fintype.card (Vertex Q) : ℝ)^(1+δ) := upper _ _ _ (graph_proper Q) free
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast size_le h ha) (by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hq
  apply degree_from_link_bound m h1 hB (by positivity) (by exact_mod_cast hdpos)
  calc
    (d : ℝ)^(m+3) ≤ (F : ℝ) * Fintype.card X * Q.card := by exact_mod_cast cnt
    _ ≤ (F : ℝ) * Fintype.card X * _ := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = B * Fintype.card X * (d : ℝ)^(1+δ) := by dsimp only [B]; ring

end T571
