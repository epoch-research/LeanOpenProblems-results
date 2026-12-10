import Submission.RollWorld9
import Submission.RollNormStage10
import Submission.SignedPrefix19
import Submission.Phase27

/-! Fully normalized, unconditional signed-grid flatness on adjacent epochs of `World9`. -/
namespace Erdos66.Roll
open Filter Finset Raw27 Norm10

/-- All four near chart pairs obtain their universal grid target relative discrepancy from the
one prechosen global sign table of the model. No further stage demand is needed. -/
theorem World9.gridClose19 {C : ℕ} {pmin : ℕ → ℕ} (W : World9 C pmin) :
    ∀ᶠ v : ℕ in atTop, ∀ r ∈ Icc (v-1) v, ∀ s ∈ Icc (v-1) v, Norm10.GridClose W.M r s := by
  classical
  obtain ⟨a,ha⟩ := eventually_atTop.mp W.layer_width
  filter_upwards [eventually_ge_atTop (a+1)] with v hv
  intro t ht s hs z
  have HT := mem_Icc.mp ht; have HS := mem_Icc.mp hs
  let u := bot W.M t s
  let d := len W.M t s
  have hud : u+d=max t s := bot_add_len ..
  have hmem {t' : ℕ} {c : Fin d} (hr : c ∈ active W.M u d t') : u+c.val ∈ W.M.wall t' :=
    (mem_filter.mp hr).2
  have h₁ {c : Fin d} (hr : c ∈ shared W.M u d t s) : u+c.val ∈ W.M.wall t :=
    hmem (mem_inter.mp hr).1
  have h₂ {c : Fin d} (hr : c ∈ shared W.M u d t s) : u+c.val ∈ W.M.wall s :=
    hmem (mem_inter.mp hr).2
  have hcap {t' c : ℕ} (hc : c ∈ W.M.wall t') : W.M.k t' ≤ W.G.capacity c :=
    W.layout.label_le_cap (by omega) hc
  have hgrid := Raw27.gridDensity_eq_signed W.M t s z
    (min_le_left .. : u ≤ W.M.left t) ((le_max_left ..).trans_eq hud.symm)
    (min_le_right .. : u ≤ W.M.left s) ((le_max_right ..).trans_eq hud.symm)
    (fun c _ => (W.fact (u+c.val)).char_ne_two)
    (fun c hc i hi => (W.fact (u+c.val)).nz (hi.trans_le (hcap (hmem hc))))
    (fun c hc j hj => (W.fact (u+c.val)).nz (hj.trans_le (hcap (hmem hc))))
    (fun c hc i hi j hj => (W.fact (u+c.val)).sum_nz (hi.trans_le (hcap (h₁ hc)))
      (hj.trans_le (hcap (h₂ hc))))
    (fun c _ i _ j _ => by
      simpa only [Nat.cast_add] using
        congrArg (fun x : ℕ => (x : ZMod (W.M.p (u+c.val)))) ((W.fact (u+c.val)).layer_constant i j))
  obtain ⟨hd₁,hd₂⟩ := adj_dvd _ W.G W.layout.left_eq W.layout.b_eq W.layout.k_eq ht hs
  have bal := W.M.signed_prefix_near W.layers W.k_eq W.sign_eq u t s z.1 (shared W.M u d t s)
    (fun _ hc => h₁ hc) (fun _ hc => max_le (W.active_round (h₁ hc)) (W.active_round (h₂ hc)))
    (ha _ (by omega)) ((W.G.round_mono (show t ≤ s + 1 from by omega)).trans (W.G.round_succ s))
    ((W.G.round_mono (show s ≤ t + 1 from by omega)).trans (W.G.round_succ t)) hd₁ hd₂ (phase W.M z)
    (fun c _ k => phase_le W.M z c k)
  rw [hgrid]
  simpa only [neg_div] using bal

end Erdos66.Roll
#print axioms Erdos66.Roll.World9.gridClose19
