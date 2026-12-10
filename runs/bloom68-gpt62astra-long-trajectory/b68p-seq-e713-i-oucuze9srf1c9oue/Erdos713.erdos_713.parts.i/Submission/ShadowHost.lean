import Submission.ShadowHostBlue

/-!
# From a prepared near-Moore host to a finite trace

`Shadow713.host_to_trace` has a real scale `k`, so the order need not be an
integer cube. `host_to_trace_inc` also specifies the incidence relation.
The seven-entry tests sample points, not their radial labels; all `V` are
retained as block labels, including those with empty or repeated blocks.
-/
namespace Shadow713.Host
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {V : Type} [Fintype V] {G : SimpleGraph V} {k e t δ : ℝ} {d : ℕ}

/-- Quantitative pole extraction. The `t³` budget pays for the global
regularity test, its transfer, and the local pool-deficit cutoff. -/
theorem at_scale (sqf : SquareFree G) (free : J.Free G) (B : Budget G k e d)
    (ht : 0 < t) (ht' : t ≤ 1/8) (he : 4000000*e ≤ t^3) (hk : 270 ≤ k)
    (hsbig : 1 ≤ t^2*k) (htbig : 197 ≤ t*k) (hδ : 5000000*t ≤ δ) :
    ∃ p, (selected G p k t).AtScale k δ := by
  have kp : 0 < k := by linarith
  have ep := B.small
  have ht₁ : t ≤ 1 := by linarith
  have hst : t^2 ≤ t := by nlinarith only [mul_le_mul_of_nonneg_right ht₁ ht.le]
  have h₃ : t^3 ≤ t^2 := by nlinarith only [mul_le_mul_of_nonneg_right ht₁ (sq_nonneg t)]
  have hes : 4*e ≤ t^2 := by linarith
  let R := irregular G k t
  have hR : (R.card:ℝ) ≤ (t^2/4)*k^6 := by
    apply le_of_mul_le_mul_right (a := t*k) _ (mul_pos ht kp)
    have hh := regular_budget sqf B hk ht₁
    change ((irregular G k t).card:ℝ)*(t*k) ≤ _
    linarith only [hh,mul_le_mul_of_nonneg_right he (pow_nonneg kp.le 7),mul_nonneg ep.le (pow_nonneg kp.le 7)]
  obtain ⟨p,hm,hRlocal⟩ := choose_pole sqf B R hes hR
  let T := selected G p k t; let N : ℝ := Fintype.card (Point G p)
  have hN : N ≤ 4*k^2 := (B.size p).trans (mul_le_mul_of_nonneg_right (by linarith only [B.small_le]) (sq_nonneg _))
  have hlo : ((low G p k t).card:ℝ) ≤ 35*t*k^4 := by
    apply le_of_mul_le_mul_right (a := t*k) _ (mul_pos ht kp)
    have hh := low_cost (t := t) sqf B hm
    linarith only [hh,mul_le_mul_of_nonneg_right (show e ≤ t^2 by linarith only [ep,hes]) (pow_nonneg kp.le 5),
      mul_le_mul_of_nonneg_right hsbig (pow_nonneg kp.le 4)]
  have hsame : N*d ≤ 8*k^3 := (mul_le_mul hN B.two (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hbad : (T.badPairs.card:ℝ) ≤ 44*t*k^4 := by
    have hh := (Nat.cast_le (α := ℝ)).mpr (bad_count (p := p) R k t B.cap); push_cast at hh
    change (T.badPairs.card:ℝ) ≤ N*d + _ + _ at hh
    linarith only [hh,hsame,hRlocal,hlo,mul_le_mul_of_nonneg_right (show 1 ≤ t*k by linarith only [htbig]) (pow_nonneg kp.le 3),mul_le_mul_of_nonneg_right hst (pow_nonneg kp.le 4)]
  have hclose : k/2 ≤ (1-2*t)*k-197 := by linarith only [htbig,mul_le_mul_of_nonneg_right ht' kp.le]
  have blue := blue_bound (p := p) sqf free B hclose
  have hcap : (d:ℝ) ≤ (1+δ)*k := B.sharp.trans (mul_le_mul_of_nonneg_right (by linarith only [hδ,hes,hst,ht]) kp.le)
  refine ⟨p,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith only [hes,hst,hδ,ht] : 1-δ ≤ 1-t^2-12*e) (sq_nonneg k)).trans (point_lower B hm)
  · exact (B.size p).trans (mul_le_mul_of_nonneg_right (by linarith only [hes,hst,hδ,ht]) (sq_nonneg k))
  · rw [B.order]; linarith only [mul_nonneg (show 0 ≤ δ by linarith only [ht,hδ]) (pow_nonneg kp.le 3)]
  · intro b; exact (Nat.cast_le.mpr ((block_cap sqf b).trans (B.cap p))).trans hcap
  · intro x y hxy
    have pc := (Nat.cast_le (α := ℝ)).mpr ((pair_cap (bad := T.bad) (x := x) (y := y) sqf hxy).trans (B.cap _))
    convert pc.trans hcap using 2 <;> congr!
  · rw [← block_univ_sum p T.bad] at hm; exact (mul_le_mul_of_nonneg_right (by linarith only [hst,hδ,ht]) (pow_nonneg kp.le 4)).trans hm
  · exact hbad.trans (mul_le_mul_of_nonneg_right (by linarith only [hδ,ht]) (pow_nonneg kp.le 4))
  · intro x hx red
    obtain ⟨F⟩ := thick_place (p := p) (x := x) sqf hx.1 (good_rad (k := k) (t := t) hx) red
    have rule := force_mult (x := x) (k := k) (t := t) sqf free hx F
    have lo : (1-δ)*k ≤ (1-2*t)*k-197 := by
      linarith only [htbig,mul_le_mul_of_nonneg_right (show 3*t ≤ δ by linarith only [ht,hδ]) kp.le]
    convert lo.trans rule using 2 <;> congr!
  · change ((LinearRemoval.blueCopies LinearRemoval.sideRows T.blue).card : ℝ) ≤ _
    change ((LinearRemoval.blueCopies LinearRemoval.sideRows T.blue).card : ℝ) ≤ 50176*T.badPairs.card*k^10+1800000*k^13 at blue
    linarith only [blue,mul_le_mul_of_nonneg_right hbad (pow_nonneg kp.le 10),
      mul_le_mul_of_nonneg_right (show 1 ≤ t*k by linarith only [htbig]) (pow_nonneg kp.le 13),mul_le_mul_of_nonneg_right hδ (pow_nonneg kp.le 14),mul_nonneg ht.le (pow_nonneg kp.le 14)]

end
end Shadow713.Host

namespace Shadow713
open Host SimpleGraph
open scoped Classical
noncomputable section

/-- The labels are the original vertices and the blocks are precisely the
safe common perps at far ends. No quotient by equal blocks is taken. -/
theorem host_to_trace_inc (δ : ℝ) (hδ : 0 < δ) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℕ,
    ∀ (V : Type) [Fintype V] (k : ℝ), (K:ℝ) ≤ k → k^3 = Fintype.card V →
      ∀ G : SimpleGraph V, Prepared G k ρ → ∃ p : V, ∃ T : Trace (Point G p) V,
        (∀ x b, T.inc x b ↔ Far G p b ∧ Safe G b x.val) ∧ T.AtScale k δ := by
  let t := min (1/8 : ℝ) (δ/5000000)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have hs : t ≤ 1/8 := min_le_left ..
  have hδ' : 5000000*t ≤ δ := by linarith only [show t ≤ δ/5000000 from min_le_right ..]
  let ρ := t^3 / 200000000
  have hr : 0 < ρ := by dsimp [ρ]; positivity
  have he : 4000000*(50*ρ) = t^3 := by dsimp [ρ]; ring
  have h₃ : t^3 ≤ t^2 := by nlinarith only [mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith only [hs]) (sq_nonneg t)]
  have h₂ : t^2 ≤ t := by nlinarith only [mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith only [hs]) ht.le]
  obtain ⟨K,hK⟩ := exists_nat_gt (max 270 (max (1/ρ) (197/t)))
  refine ⟨ρ,hr,K,?_⟩
  intro V _ k hk hc G H
  have hmax := hK.trans_le hk; simp only [max_lt_iff] at hmax
  have hbig := ((div_lt_iff₀ hr).mp hmax.2.1).le
  have htbig := ((div_lt_iff₀ ht).mp hmax.2.2).le
  obtain ⟨d,B⟩ := budget_of_prepared hc.symm (by linarith only [hmax.1]) hr (by linarith only [he,h₃,h₂,hs]) (by linarith only [hbig]) H
  obtain ⟨p,hp⟩ := at_scale H.square_free H.free B ht hs he.le hmax.1.le (by
    linarith only [hbig,mul_le_mul_of_nonneg_right (show ρ ≤ t^2 by linarith only [he,h₃,hr]) (show 0 ≤ k by linarith only [hmax.1])]) (by linarith only [htbig]) hδ'
  exact ⟨p,_,fun _ _ ↦ Iff.rfl,hp⟩

/-- Prepared host to `Trace.AtScale` for every sufficiently large real scale. -/
theorem host_to_trace (δ : ℝ) (hδ : 0 < δ) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℕ,
    ∀ (V : Type) [Fintype V] (k : ℝ), (K:ℝ) ≤ k → k^3 = Fintype.card V →
      ∀ G : SimpleGraph V, Prepared G k ρ → ∃ p : V, ∃ T : Trace {x : V // Safe G p x} V, T.AtScale k δ := by
  obtain ⟨ρ,hρ,K,H⟩ := host_to_trace_inc δ hδ
  refine ⟨ρ,hρ,K,?_⟩; intro V _ k hk hc G hG
  obtain ⟨p,T,_,hT⟩ := H V k hk hc G hG
  exact ⟨p,T,hT⟩

end
end Shadow713
