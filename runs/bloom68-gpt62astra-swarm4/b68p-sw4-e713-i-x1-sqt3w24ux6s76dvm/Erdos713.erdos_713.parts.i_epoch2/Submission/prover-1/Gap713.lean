import FormalConjecturesUtil
import Submission.Fano713

/-! # A singleton necessary condition at the midpoint field scales -/
open Asymptotics Filter Topology Real SimpleGraph
noncomputable section

namespace Fano713
/-- The normalization relevant to the characteristic-two construction. -/
def normalized (n : ℕ) : ℝ := (extremalNumber n J : ℝ) / (n:ℝ)^(3/2:ℝ)

theorem peak (ε : ℝ) (h : 0 < ε) : ∀ᶠ k : ℕ in atTop, 1/2-ε ≤ normalized (nVerts k) := by
  filter_upwards [eventually_extremalNumber_lower ε h] with k hk
  exact (le_div_iff₀ (by dsimp [nVerts]; positivity)).mpr hk

theorem normalize_power {f : ℕ → ℝ} {a c b : ℝ}
    (h : f ~[atTop] (fun n ↦ c*(n:ℝ)^a)) :
    (fun n ↦ f n / (n:ℝ)^b) ~[atTop] (fun n ↦ c*(n:ℝ)^(a-b)) := by
  let g (n : ℕ) := (n:ℝ)^b
  have hh := h.div (IsEquivalent.refl (l:=atTop) (u:=g))
  refine hh.congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  simp [g, Real.rpow_sub hpos, mul_div_assoc]

/-- Any pure-power law for the 15-vertex graph has exponent at least `3/2`;
if equal, its coefficient is at least `1/2`. -/
theorem forced_exponent {a c : ℝ} (_hc : 0 < c)
    (h : (fun n : ℕ ↦ (extremalNumber n J : ℝ)) ~[atTop] (fun n ↦ c*(n:ℝ)^a)) :
    (3/2 : ℝ) < a ∨ a = 3/2 ∧ 1/2 ≤ c := by
  have hpow : normalized ~[atTop] fun n : ℕ ↦ c*(n:ℝ)^(a-3/2) := normalize_power h
  rcases lt_trichotomy a (3/2:ℝ) with hal | heq | hgt
  · exfalso
    have hz0 := (tendsto_rpow_neg_atTop (sub_pos.mpr hal)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have hz : Tendsto normalized atTop (𝓝 0) := hpow.tendsto_nhds_iff.mpr (by
      simpa [Function.comp_def, neg_sub] using hz0.const_mul c)
    have hp := peak (1/4) (by norm_num)
    have hlt := (hz.comp tendsto_nVerts).eventually_lt_const (by norm_num : 0 < (1/4 : ℝ))
    obtain ⟨k, hk, hk'⟩ := (hp.and hlt).exists
    change normalized (nVerts k) < 1/4 at hk'; linarith
  · subst a; right; refine ⟨rfl, ?_⟩
    have hz : Tendsto normalized atTop (𝓝 c) := hpow.tendsto_nhds_iff.mpr (by simp)
    by_contra! hlt
    have hε : 0 < (1/2-c)/2 := by linarith
    obtain ⟨k, h1, h2⟩ := ((peak _ hε).and ((hz.comp tendsto_nVerts).eventually_lt_const (by linarith : c < (1/2+c)/2))).exists
    change normalized (nVerts k) < (1/2+c)/2 at h2; linarith
  · exact Or.inl hgt

theorem peak_propagation {a c : ℝ} (hc : 0 < c)
    (h : (fun n : ℕ ↦ (extremalNumber n J : ℝ)) ~[atTop] (fun n ↦ c*(n:ℝ)^a))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, 1/2-ε < normalized n := by
  have hpow : normalized ~[atTop] fun n : ℕ ↦ c*(n:ℝ)^(a-3/2) := normalize_power h
  rcases forced_exponent hc h with hlt | ⟨rfl,hc'⟩
  · have ht : Tendsto normalized atTop atTop := hpow.tendsto_atTop_iff.mpr <|
      Tendsto.const_mul_atTop hc <| (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually_gt_atTop _
  · have ht : Tendsto normalized atTop (𝓝 c) := hpow.tendsto_nhds_iff.mpr (by simp)
    exact ht.eventually_const_lt (by linarith)

open scoped Classical in
/-- To disprove the singleton conjecture it would suffice to find a uniform
coefficient gap infinitely often for `J` alone. A bound for hosts that also
avoid `C4` cannot be substituted for this hypothesis. -/
theorem no_power_of_singleton_gap (hgap : ∃ η : ℝ, 0 < η ∧
    ∃ᶠ n : ℕ in atTop, (extremalNumber n J : ℝ) ≤ (1/2-η)*(n:ℝ)^(3/2:ℝ)) :
    ¬ ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ a c : ℝ, a ∈ Set.Ico 1 2 ∧ 0 < c ∧
        (fun n : ℕ ↦ (extremalNumber n G : ℝ)) ~[atTop] (fun n ↦ c*(n:ℝ)^a) := by
  rintro hyp
  obtain ⟨a,c,_,hc,h⟩ := hyp 15 J J_isBipartite (by
    convert! (by decide : (2:ℕ) ≤ 22).trans J_card_edges.ge)
  obtain ⟨η, hη, hgap⟩ := hgap
  apply hgap
  filter_upwards [peak_propagation hc h η hη, eventually_ge_atTop 1] with n hn hpn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hpn
  exact not_le_of_gt ((lt_div_iff₀ (Real.rpow_pos_of_pos hp _)).mp hn)
end Fano713
#print axioms Fano713.no_power_of_singleton_gap
