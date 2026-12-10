import Submission.TrimSmall
import Submission.TrimSaturated
import Submission.Wedge

/-! The fixed-gate upper order. The wedge estimate gives a coefficient for capped
graphs independent of the height of the cap (only the starting order depends on it).
At a record, first isolate large degrees, then cap a maximal spanning subgraph. -/
namespace E713.Trim
open Finset SimpleGraph E713.Frame Gate Filter
noncomputable section

private theorem squares_at_cap {X : Type*} [Fintype X] (G : SimpleGraph X) (t : ℕ) :
    ∑ x, deg G x ^ 2 ≤ t*(Fintype.card X)^2 + tail G t + arcs G := by
  classical
  rw [sum_deg_sq]; unfold tail arcs
  have h (x y : X) : co G x y ≤ t + (if x ≠ y ∧ t ≤ co G x y then co G x y else 0) +
      (if y = x then deg G x else 0) := by
    by_cases e : y = x
    · subst y; simp [co]
    · by_cases ht : t ≤ co G x y <;> simp [e,Ne.symm e,ht]; omega
  simpa [sum_add_distrib, sq, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
    sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => h x y

/-- Jensen and the high-wedge estimate: the eventual arc coefficient below a
fixed degree cap is bounded independently of that cap. -/
theorem capped_arcs (k : ℕ) (hk : 1 ≤ k) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (graph k).Free G →
      (∀ x, (deg G x:ℝ) ≤ K * Real.sqrt n) →
      (arcs G:ℝ) ≤ Real.sqrt ((cap k:ℝ)+2) * scale n := by
  filter_upwards [Wedge.tail_estimate k hk hK (by norm_num : (0:ℝ) < 1)] with n h G hf hd
  have ht : tail G (cap k) ≤ n^2 := by exact_mod_cast (by simpa only [one_mul] using h G hf hd :
    (tail G (cap k):ℝ) ≤ (n:ℝ)^2)
  have hsq : ∑ x, deg G x^2 ≤ (cap k + 2)*n^2 := by
    have hs := squares_at_cap G (cap k)
    rw [Fintype.card_fin] at hs
    nlinarith only [hs,ht,arcs_le_sq G]
  have cs : (arcs G)^2 ≤ n * ∑ x, deg G x^2 := by
    simpa only [arcs,deg,card_univ,Fintype.card_fin,Nat.cast_id] using sq_sum_le_card_mul_sum_sq (s := univ) (f := deg G)
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (by unfold scale; positivity)).mp
  calc (arcs G:ℝ)^2 ≤ n * (((cap k:ℝ)+2)*n^2) := by exact_mod_cast cs.trans (Nat.mul_le_mul_left n hsq)
       _ = (Real.sqrt ((cap k:ℝ)+2)*scale n)^2 := by
         unfold scale; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring

/-- Finite version of the record contradiction; no limiting record sequence is needed. -/
private theorem record_bound {k n : ℕ} (hn : 0 < n) {Q : ℝ} (hQ : 0 < Q)
    (capped : ∀ H : SimpleGraph (Fin n), (graph k).Free H →
      (∀ x, (deg H x:ℝ) ≤ (8192*Q+1)*Real.sqrt n) → (arcs H:ℝ) ≤ Q*scale n)
    {G : SimpleGraph (Fin n)} (hf : (graph k).Free G) {c : ℝ} (hc : 0 < c)
    (total : c*scale n = arcs G) (record : ∀ m < n, (2:ℝ)*extremalNumber m (graph k) ≤ c*scale m) :
    c ≤ 4*Q := by
  have nn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hm := Real.sqrt_pos.mpr nn
  have sp : 0 < scale n := mul_pos nn hm
  let B := 8192*Q
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨G',sub,hd,hl⟩ := isolate_record hn hf hc (by norm_num : (2:ℝ) ≤ 32) total.ge record
  have large : (c/2)*scale n ≤ arcs G' := by linarith only [hl,total]
  have md (x) : (deg G' x:ℝ) ≤ 1024*c*Real.sqrt n := by convert hd x using 1; norm_num
  let D := ⌈B*Real.sqrt n⌉₊
  obtain ⟨H,hsub,hcap,hcharge⟩ := saturated_cap G' D (by positivity) md
  have dc : (D:ℝ) ≤ (8192*Q+1)*Real.sqrt n := by
    have hs := Real.one_le_sqrt.mpr (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    have dh := Nat.ceil_lt_add_one (show 0 ≤ B*Real.sqrt n by positivity)
    change (D:ℝ) < _ at dh
    dsimp only [B] at dh; linarith
  have free : (graph k).Free H := fun copy => hf (copy.trans (.of_le (hsub.trans sub)))
  have up := capped H free fun x => (show (deg H x:ℝ) ≤ D by exact_mod_cast hcap x).trans dc
  have mono : (arcs H:ℝ) ≤ arcs G' := by exact_mod_cast arcs_mono G' hsub
  have charge : B*((arcs G':ℝ) - arcs H) ≤ 2048*c*arcs H := by
    apply le_of_mul_le_mul_right (a := Real.sqrt n) _ hm
    calc _ = (B*Real.sqrt n)*((arcs G':ℝ) - arcs H) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sub_nonneg.mpr mono)
         _ ≤ _ := hcharge
         _ = _ := by ring
  have squeeze : B*(c/2)*scale n ≤ (B*Q+2048*c*Q)*scale n := by
    nlinarith only [mul_le_mul_of_nonneg_left large hB.le,charge,
      mul_le_mul_of_nonneg_left up hB.le, mul_le_mul_of_nonneg_left up (show 0 ≤ 2048*c by positivity)]
  have hcq := le_of_mul_le_mul_right squeeze sp
  dsimp only [B] at hcq
  apply le_of_mul_le_mul_left (a := (2048*Q)) _ (by positivity)
  nlinarith only [hcq]

/-- Unconditional all-orders bound for each fixed capacity gate. -/
theorem upper_order (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ n : ℕ, (extremalNumber n (graph k):ℝ) ≤ C*scale n := by
  let Q := Real.sqrt ((cap k:ℝ)+2)
  have hQ : 0 < Q := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (capped_arcs k hk (K := 8192*Q+1) (by positivity))
  let C : ℝ := N + 4*Q + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hq : 4*Q ≤ C := by dsimp only [C]; linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hnC : (N:ℝ) ≤ C := by dsimp only [C]; linarith
  refine ⟨C,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have sn : 0 ≤ scale n := by unfold scale; positivity
    suffices step : ∀ ⦃G : SimpleGraph (Fin n)⦄ [DecidableRel G.Adj], (graph k).Free G →
        (G.edgeFinset.card:ℝ) ≤ C*scale n by
      simpa only [Fintype.card_fin] using (extremalNumber_le_iff_of_nonneg (V := Fin n) (graph k) (mul_nonneg hC.le sn)).mpr step
    intro G _ hf
    have he : (arcs G:ℝ) = 2*(G.edgeFinset.card:ℝ) := by exact_mod_cast arcs_twice_edges G
    have triv : (arcs G:ℝ) ≤ n^2 := by exact_mod_cast arcs_le_sq G
    by_cases hz : n = 0
    · have hn : (n:ℝ) = 0 := by exact_mod_cast hz
      have sn0 : scale n = 0 := by simp [hz,scale]
      rw [sn0,mul_zero]; rw [hn,zero_pow (by decide : 2 ≠ 0)] at triv
      linarith only [he,triv]
    have hn : 0 < n := Nat.pos_of_ne_zero hz
    have nn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have sp : 0 < scale n := mul_pos nn (Real.sqrt_pos.mpr nn)
    by_cases hs : n < N
    · have hs' : (n:ℝ) ≤ C := (show (n:ℝ) ≤ N by exact_mod_cast hs.le).trans hnC
      have ns : (n:ℝ) ≤ scale n := by
        have hr := Real.one_le_sqrt.mpr (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
        simpa only [scale,mul_one] using mul_le_mul_of_nonneg_left hr nn.le
      calc (G.edgeFinset.card:ℝ) ≤ arcs G := by linarith only [he, Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]
           _ ≤ n^2 := triv
           _ ≤ _ := by simpa only [sq] using mul_le_mul hs' ns nn.le hC.le
    -- At a first violation the host's own coefficient bounds all smaller orders.
    by_contra! bad
    let c := (arcs G:ℝ) / scale n
    have total : c*scale n = arcs G := div_mul_cancel₀ _ sp.ne'
    have big : 2*C < c := (lt_div_iff₀ sp).mpr (by linarith only [bad,he])
    have hc : 0 < c := by linarith
    have rec' (m) (hm : m < n) : (2:ℝ)*extremalNumber m (graph k) ≤ c*scale m := by
      have sm : 0 ≤ scale m := by unfold scale; positivity
      nlinarith only [ih m hm, mul_le_mul_of_nonneg_right big.le sm]
    have := record_bound hn hQ (hN n (le_of_not_gt hs)) hf hc total rec'
    linarith only [this,big,hC,hq]

end
end E713.Trim
