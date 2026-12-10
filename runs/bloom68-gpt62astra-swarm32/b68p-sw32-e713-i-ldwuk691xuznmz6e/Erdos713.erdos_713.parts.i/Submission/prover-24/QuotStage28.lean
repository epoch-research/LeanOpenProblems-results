import Submission.PackQuotTail
import Submission.CapBallsFE
import Submission.WFree29

/-!# From cap-to-balls data to a near-Moore two-swap-free quotient

The threshold on the original host order may depend on the already fixed pattern
and on the required minimum quotient order. The accuracies are uniform in them.
-/

namespace Erdos713.QuotStage28
open Finset Fintype Filter
open scoped Classical symmDiff

/-- All quantitative graph-sided outputs needed by the order argument. -/
theorem eventual_quotient {ξ η : ℝ} (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1/1000) (hη : 4000*ξ ≤ η)
    (m : ℕ) (hm : 25 ≤ m) {hm3 : 3 ≤ m} (h N₀ : ℕ) (hh : h ≤ 4*m+5) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)), (WPeak.F m hm3).Free G →
      let D := Real.sqrt (((4*m:ℕ):ℝ)*n)
      (1 - CapBallsFE.densityTol ξ)*n*D ≤ 2*G.edgeFinset.card →
      CapBallsFE.BallData G D ξ (4*m) →
      (QuotTail.tailMass G.Adj h : ℝ) ≤ η*n^2 →
      ∃ (C : Finset (Fin n)) (Q : C → C → Prop), N₀ ≤ C.card ∧ 0 < C.card ∧
        (9/10:ℝ)*n ≤ (4*m:ℕ)* (C.card:ℝ) ∧
        ((4*m:ℕ):ℝ)*C.card ≤ (11/10:ℝ)*n ∧
        (1-η)*C.card*Real.sqrt C.card ≤ QuotTail.edgeMass Q univ univ ∧
        (QuotTail.tailMass Q 1 : ℝ) ≤ η*C.card^2 ∧
        (QuotTail.tailMass (Function.swap Q) 1 : ℝ) ≤ η*C.card^2 ∧ ¬ClanLift.Hosted (@WPattern.Inc m) Q := by
  classical
  filter_upwards [WPeak.eventually_quotient_noHosted.{0} m m (hm := hm3) (by omega),
    eventually_ge_atTop (8*m*(N₀+1))] with n hNo hn
  intro G hFree D hed hB hTail
  let t := 4*m
  have ht : 100 ≤ t := by dsimp [t]; omega
  have hs : 0 ≤ ξ := hξ.le
  have hnR : ((8*m*(N₀+1):ℕ):ℝ) ≤ n := by exact_mod_cast hn
  have htR : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have hnPos : (0 : ℝ)<n := by exact_mod_cast (show 0<n by nlinarith only [hm,hn,Nat.zero_le (m*N₀)])
  have hd : 0 < D := Real.sqrt_pos.mpr (mul_pos htR hnPos)
  have hsquare : D^2 = (t:ℝ)*n := Real.sq_sqrt (mul_nonneg htR.le hnPos.le)
  let e := 20*ξ
  let r := 5*ξ*D
  have he₀ : 0 ≤ e := by positivity
  have he₁ : e ≤ 1/10 := by dsimp [e]; linarith
  have her : r ≤ e*D := by exact mul_le_mul_of_nonneg_right (show 5*ξ≤20*ξ by linarith) hd.le
  have htol : CapBallsFE.densityTol ξ ≤ e := (CapBallsFE.tol_le hs (by linarith)).trans (by dsimp [e]; linarith)
  have hexi : ξ^4 ≤ e := by
    have hp : ξ^4 ≤ ξ := by simpa only [pow_one] using pow_le_pow_of_le_one hs (show ξ≤1 by linarith) (show 1≤4 by decide)
    exact hp.trans (by dsimp [e]; linarith)
  obtain ⟨A,hA,hgood⟩ := hB.centers
  have hA' : (1-e)*(Fintype.card (Fin n))≤A.card := by
    rw [Fintype.card_fin]; apply le_trans _ hA; apply mul_le_mul_of_nonneg_right _ hnPos.le
    dsimp [e]; nlinarith [mul_nonneg hs (show 0≤1-ξ by linarith)]
  have hlamp (a) (ha:a∈A) : (1-e)*t ≤ (Clan.ball G r a).card := by
    convert! (le_trans (mul_le_mul_of_nonneg_right (show 1-e ≤ 1-18*ξ by dsimp [e];linarith) htR.le) (hgood a ha).2.1)
  have hlamp' (a) (ha:a∈A) : ((Clan.ball G (2*r) a).card : ℝ) ≤ (1+e)*t := by
    apply le_trans _ (hgood a ha).2.2
    exact_mod_cast (Finset.card_le_card <| Clan.ball_mono G (r := 2*r) (t := 15*ξ*D)
      (by dsimp [r]; nlinarith [mul_nonneg hs hd.le]) a)
  obtain ⟨C,hCA,hdis,hsize,hc₁,hc₂,hedge⟩ := Clan.quotient_of_balls G A he₀ he₁ htR hd.le (show 0≤r by positivity) her
    (by simpa only [Fintype.card_fin] using hsquare) (by
      rw [Fintype.card_fin]; exact hB.l1.trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexi hnPos.le) hd.le)
    (by rw [Fintype.card_fin]; exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_left htol _) hnPos.le) hd.le) hed)
    hA' hlamp hlamp'
  simp only [Fintype.card_fin] at hc₁ hc₂
  let B (i : C) := Clan.ball G r i.val
  let Q := Clan.Quot G B Subtype.val
  have hdis' : Pairwise fun i j => Disjoint (B i) (B j) := fun a b hh =>
    hdis a.property b.property (fun ee => hh (Subtype.ext ee))
  have hC0 : ∀i:C, i.val ∈ B i := by intro i; simp [B,r]; positivity
  have hNo' : ¬ ClanLift.Hosted (@WPattern.Inc m) Q := by
    refine hNo G hFree Q B Subtype.val Subtype.val ξ D hξ₁ hd ?_ (fun _ _ hh => hdis' hh) hC0 hC0 ?_ ?_ ?_ (fun _ _ hh => hh.2)
    · simpa [t] using hsquare
    · intro i; simpa [e,t,B] using hsize i.val i.property
    · intro i; exact (hgood i (hCA i.property)).1
    · intro i x hx
      have hhx := Clan.mem_ball.mp hx
      unfold Clan.rowDiff at hhx
      convert! hhx using 3; ext v; simp only [Finset.mem_symmDiff,SimpleGraph.mem_neighborFinset]
  have hTs := Clan.quotient_stats G B Subtype.val ht hh he₁ (show 0≤η by linarith) hdis'
    (fun i => (hsize i i.property).1) (by simpa only [Fintype.card_fin,Fintype.card_coe] using hc₁) (by simpa only [Fintype.card_fin] using hTail)
  have hlofinal : (9/10:ℝ)*n ≤ (t:ℝ)*C.card := by
    apply le_trans _ hc₁; apply mul_le_mul_of_nonneg_right _ hnPos.le; dsimp [e];linarith
  have hscale : (N₀:ℝ)+1 ≤ C.card := by
    apply (mul_le_mul_iff_right₀ htR).mp
    apply le_trans _ hlofinal
    dsimp only [t]; push_cast at hnR ⊢
    linarith
  have hnat : N₀+1 ≤ C.card := by exact_mod_cast hscale
  refine ⟨C,Q,by omega,by omega,hlofinal,?_,?_,?_,?_,hNo'⟩
  · apply le_trans hc₂; apply mul_le_mul_of_nonneg_right _ hnPos.le; dsimp [e];linarith
  · rw [Clan.mass_quotArcs]; apply le_trans _ hedge
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _); dsimp [e];linarith
  · simpa only [Fintype.card_coe] using hTs.1
  · simpa only [Fintype.card_coe] using hTs.2

end Erdos713.QuotStage28
