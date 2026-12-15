import Submission.BasicRare
import Submission.Resample
import Submission.Scatter
import Submission.Trim
import Submission.Tree
import Submission.Cell
import Submission.Chart
import Submission.Sound
import Submission.Realize
import Submission.Comm

/-!
# Stability at orders between successive powers of two

If the total contribution of repeated joins is small, the charts give a
system of approximately pair-mixing projections. All unintended collisions
are rare. Unless the pattern occurs, the two word evaluations must therefore
usually agree. Rounding the resulting permutation system forces the order
to be close to a power of two.
-/

namespace EP713
open Filter SimpleGraph Finset
open scoped Classical BigOperators

private theorem rare_of_scatter {X I : Type} [Fintype X] [Nonempty X] [Fintype I] [Nonempty I]
    {n : ℕ} {δ θ : ℝ} {P : ℕ → I → Equiv.Perm X} (hs : Scatter P n δ)
    (hθ : 0 < θ) (h1 : (Fintype.card X : ℝ)⁻¹ + δ ≤ θ)
    (h2 : (Fintype.card X : ℝ)⁻¹ + 2*δ ≤ θ^2) : Rare P n θ := by
  intro z w hne ht
  by_cases he : OppEnd z w
  · obtain ⟨b,i,j,rfl,rfl⟩ := he
    have h : i.val+1 < n ∨ j.val+1 < n := by
      by_contra! h
      exact ht ⟨⟨_, i, by omega, rfl⟩, ⟨_, j, by omega, rfl⟩⟩
    cases b
    · exact le_of_sq_le_sq (le_trans (suffix_rare hs i j h) h2) hθ.le
    · simp_rw [Bool.not_true, ne_comm (a := visit P _ (some (true, 4, i)) _)]
      exact le_of_sq_le_sq (le_trans (suffix_rare hs j i h.symm) h2) hθ.le
  · exact (basic_rare hs z w hne he).trans h1

private noncomputable def liability (k : ℕ) : ℝ :=
  (100*((Fintype.card (Key k):ℝ) + Fintype.card (Pos (6*k)) + 1))^2

private theorem chart_round {X V : Type} [Fintype X] [Nonempty X] [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} [NeZero k] (he : k%2 = 0) (p : Chart G X)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1/10^40) (hc : liability k * θ ≤ 1/10^40)
    (hn : ¬ Contains G k) (hsize : Fintype.card V = Fintype.card X ^ 2)
    (hq : 1 ≤ (θ^2/10) * (Fintype.card X:ℝ))
    (hp : p.Good (θ^2/10)) :
    ∃ r : ℕ, 10 * 2^r ≥ 9 * Fintype.card X ∧ 10 * 2^r ≤ 11 * Fintype.card X := by
  have hs := run_scatter hp.2 (by positivity) he
  have hle : θ^2 ≤ θ := pow_le_of_le_one hθ.le (by linarith) (by decide)
  have hq' : (Fintype.card X:ℝ)⁻¹ ≤ θ^2/10 := (inv_le_iff_one_le_mul₀ (by positivity)).mpr hq
  have hq'' : 1 ≤ θ * (Fintype.card X:ℝ) :=
    (inv_le_iff_one_le_mul₀ (by positivity)).mp (by linarith)
  have rare := rare_of_scatter hs hθ (by linarith) (by linarith [sq_nonneg θ])
  have hd := likely_sound p θ hθ.le hsize hq'' (hp.1.trans (by linarith)) rare
  apply comm_round (run (k:=k) p.F (6*k)) (hs.full.mono (by linarith)) (run_symmetry p.F he)
  refine le_trans ?_ (hd.trans hc)
  unfold diff EP713.hd
  apply expect_le_expect
  intro s _
  apply expect_le_expect
  intro x _
  exact Round.err_mono (fun h => not_not.mp (fun e => hn (sound_realizes p he s x h e)))

private theorem chart_of_wedges {V : Type} [Fintype V] {q : ℕ} (G : SimpleGraph V)
    (hc : Fintype.card V = q^2) (d : ℝ) (hd : 0 < d) (hle : d ≤ 1/10^10)
    (hq : 1 ≤ d^2 * (q:ℝ))
    (he : (1-d^2) * (q:ℝ)^3 ≤ 2 * G.edgeFinset.card)
    (hw : ((crowd G).card : ℝ) ≤ d^2 * (q:ℝ)^4) :
    ∃ p : Chart G (Fin q), p.Good (10^8*d) := by
  have hd' : d^2 ≤ d := pow_le_of_le_one hd.le (by linarith) (by decide)
  obtain ⟨R,hR,hr,he',hw'⟩ := trim_host G hc d hd (by linarith) hq he hw
  have qge (x : ℝ) (h : d ≤ x) : 1 ≤ x * (q:ℝ) :=
    hq.trans (mul_le_mul_of_nonneg_right (hd'.trans h) (by positivity))
  have cle (x : ℝ) (h : d ≤ x) : ((crowd R).card:ℝ) ≤ x * (q:ℝ)^4 :=
    hw'.trans (mul_le_mul_of_nonneg_right (hd'.trans h) (by positivity))
  have ht := good_tree R hc (100*d) (by positivity) (by linarith) (qge _ (by linarith)) hr
    he' (cle _ (by linarith))
  obtain ⟨L,M,hne,hna,hcell⟩ := good_cell R hc (100*(100*d)) (by positivity) (by linarith)
    (qge _ (by linarith)) hr (cle _ (by linarith)) ht
  rw [show (10:ℝ)^8*d = 100*(100*(100*(100*d))) by ring]
  exact good_chart G R hc hR _ (by positivity) (by linarith) (qge _ (by linarith))
    hr L M hne hna hcell

theorem plane_barrier (k : ℕ) (hk : 0 < k) (hev : k%2 = 0) : PlaneBarrier k := by
  let : NeZero k := ⟨hk.ne'⟩
  have hc : 0 < liability k := by unfold liability; positivity
  let θ := min (1/10^40) ((1/10^40) / liability k)
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : θ ≤ 1/10^40 := min_le_left _ _
  have hc' : liability k * θ ≤ 1/10^40 := (le_div_iff₀' hc).mp (min_le_right _ _)
  let d := θ^2 / 10^9
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/10^10 := by
    have hle : θ^2 ≤ θ := pow_le_of_le_one hθ.le (by linarith) (by decide)
    unfold d
    linarith
  refine ⟨d^2, sq_pos_of_pos hd, ?_⟩
  have ht : Tendsto (fun r : ℕ => d^2 * (((3*2^r : ℕ) : ℝ))) atTop atTop := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    exact Tendsto.const_mul_atTop (by positivity) (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with r hr
  let q := 3 * 2^r
  let : NeZero q := ⟨by unfold q; positivity⟩
  dsimp only
  intro G hedge hw
  by_contra hn
  obtain ⟨p,hp⟩ := chart_of_wedges G (Fintype.card_fin _) d hd hd' hr hedge hw
  have eq : (10:ℝ)^8*d = θ^2 / 10 := by unfold d; ring
  rw [eq] at hp
  have hq : 1 ≤ θ^2 / 10 * (Fintype.card (Fin q):ℝ) := by
    rw [Fintype.card_fin, ← eq]
    exact le_trans hr (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  obtain ⟨s, hl, hu⟩ := chart_round hev p hθ hθ' hc' hn
    (by rw [Fintype.card_fin, Fintype.card_fin]) hq hp
  rw [Fintype.card_fin] at hl hu
  rcases le_or_gt s (r+1) with hs | hs
  · have ha := Nat.pow_le_pow_right (show 0 < 2 by decide) hs
    rw [pow_succ] at ha
    have : 0 < 2^r := by positivity
    omega
  · have ha := Nat.pow_le_pow_right (show 0 < 2 by decide) (show r+2 ≤ s by omega)
    rw [pow_succ, pow_succ] at ha
    have : 0 < 2^r := by positivity
    omega

end EP713
