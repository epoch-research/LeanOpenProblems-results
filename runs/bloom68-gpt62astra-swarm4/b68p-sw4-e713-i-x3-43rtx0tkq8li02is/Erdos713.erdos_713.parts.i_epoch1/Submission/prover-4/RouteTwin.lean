import Submission.RouteLeak
import Submission.RoutePalette
import Submission.RouteMass
import Submission.Twin713

/-! # Local saturation inputs for compression of fan-free graphs -/
namespace Erdos713.Routing
open Erdos713.Fan Erdos713.Compress SimpleGraph Filter Finset
set_option backward.isDefEq.respectTransparency false

private lemma parameters {u : ℝ} (hu : 0 < u) :
    ∀ᶠ r : ℕ in atTop, m₀ r ≤ m r ∧ (m r : ℝ) ≤ u^10*(s r : ℝ) ∧
      2 ≤ u^10*(s r : ℝ) ∧ 2 ≤ Real.sqrt (s r) := by
  have hlim := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (r := u^10) (by positivity)
  filter_upwards [hlim.eventually_ge_atTop 2, eventually_ge_atTop (2 : ℕ)] with r hU hr
  change 2 ≤ u^10 * (r:ℝ) at hU
  have hrs : r ≤ s r := by dsimp [s]; omega
  have hratio : m r * r ≤ 2 * s r := by
    unfold m
    have := Nat.div_mul_le_self (s r) r
    rw [add_mul, one_mul]; omega
  have h0 : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsr : 4 ≤ s r := by simp [s]; omega
  have h₀ : m₀ r * r ≤ s r := by
    unfold m₀ s t
    nlinarith only [hr, Nat.mul_le_mul_right (r^2) hr, Nat.mul_le_mul_right r hr]
  have h₁ : m₀ r ≤ s r / r := (Nat.le_div_iff_mul_le (by omega)).2 h₀
  have hrat : (m r : ℝ) * r ≤ 2 * s r := by exact_mod_cast hratio
  refine ⟨h₁.trans (Nat.le_succ _), (le_of_mul_le_mul_right ?_ h0),
    hU.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hrs) (by positivity)), ?_⟩
  · calc _ ≤ _ := hrat
         _ ≤ (u^10*r) * s r := mul_le_mul_of_nonneg_right hU (by positivity)
         _ = _ := by ring
  · apply (Real.le_sqrt (by norm_num) (by positivity)).mpr; exact_mod_cast hsr

private theorem natSqrt_large : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.mpr
  exact fun k ↦ (eventually_ge_atTop (k^2)).mono (fun _ hk ↦ Nat.le_sqrt'.mpr hk)

/-- For every fixed relative accuracy, at every sufficiently large fan parameter, and then
for sufficiently large host orders at each fixed maximum degree constant, there exists
an actual symmetric twin relation furnishing *all* the palette, leakage, and tail bounds. -/
theorem eventually_twinInputs {u : ℝ} (hu : 0<u) (hu1 : u ≤ 1) :
    ∀ᶠ r : ℕ in atTop, ∀ D : ℝ, 0<D → ∀ᶠ n : ℕ in atTop,
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], (G r).Free H →
        (∀ x, (H.degree x : ℝ) ≤ D*Real.sqrt n) → ∃ T,
          TwinInputs H T (s r) (Real.sqrt (s r) * Real.sqrt n) u := by
  classical
  filter_upwards [parameters hu] with r hr
  intro D hD
  obtain ⟨hr0,hm,huS,hsqr⟩ := hr
  obtain ⟨A,hA⟩ := exists_nat_gt (2*D)
  have hAp : 0<A := by exact_mod_cast (lt_trans (by positivity) hA : (0:ℝ)<A)
  obtain ⟨q,hq,hle⟩ := negligible_leaky hr0 A 1 hAp Nat.one_pos
  obtain ⟨cap,dmin,hpal⟩ := exists_thick_bounds.{0} r A q hq
  have hs : 0 < (s r : ℝ) := by exact_mod_cast (show 0 < s r by dsimp [s]; omega)
  have sz : Tendsto (fun n : ℕ ↦ Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have budgetlim := sz.const_mul_atTop (r := u^2 * s r * Real.sqrt (s r)) (by positivity)
  filter_upwards [natSqrt_large.eventually hle, natSqrt_large.eventually_ge_atTop dmin,
    natSqrt_large.eventually_ge_atTop 1, budgetlim.eventually_ge_atTop ((cap:ℝ)^2),
    sz.eventually_ge_atTop ((cap:ℝ)*D)] with n route hncap hd herr hbudget
  intro H _ hfree hdeg
  let d := n.sqrt
  have hdn : d^2 ≤ n := Nat.sqrt_le' n
  have hnd : n ≤ 4*d^2 := by
    have h := Nat.lt_succ_sqrt' n
    change n < (d+1)^2 at h
    change 1 ≤ d at hd
    nlinarith only [h, Nat.mul_le_mul_right d hd, hd]
  have hdn' : (d:ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by positivity) (by positivity)).mpr
    (by exact_mod_cast hdn)
  have hnd' : Real.sqrt n ≤ 2*d := (Real.sqrt_le_iff).mpr ⟨by positivity, by
    have h : (n:ℝ) ≤ 4*(d:ℝ)^2 := by exact_mod_cast hnd
    nlinarith only [h]⟩
  have hg (x : Fin n) : (Nbh H x).card ≤ A*d := by
    rw [mass_Nbh_eq_neighborFinset, card_neighborFinset_eq_degree]
    exact_mod_cast ((hdeg x).trans (mul_le_mul_of_nonneg_left hnd' hD.le) |>.trans
      (show D*(2*(d:ℝ)) ≤ A*d by nlinarith only [mul_le_mul_of_nonneg_right hA.le (Nat.cast_nonneg (α:=ℝ) d)]))
  let T := thick H d q
  specialize route H T (by simpa using hdn) (by simpa using hnd) hg
    (fun _ _ h ↦ (mul_codeg_lt_of_not_mem_thick h).le) hfree
  simp only [one_mul, Fintype.card_fin] at route
  have hroute : ((∑ x, (leaky H T (m r) x).card : ℕ):ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast route
  have hpal' := hpal d hncap H hfree hg
  change (cap:ℝ)^2 ≤ u^2 * (s r:ℝ) * Real.sqrt (s r) * Real.sqrt n at herr
  change (cap:ℝ)*D ≤ Real.sqrt n at hbudget
  let d₀ := Real.sqrt (s r) * Real.sqrt n
  have hub : 2*(n:ℝ)^2 ≤ u^10*(s r:ℝ)*(n:ℝ)^2 := mul_le_mul_of_nonneg_right huS (sq_nonneg _)
  refine ⟨T, thick_symm H d q, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply mem_thick.mpr
    have heq : (Nbh H x ∩ Nbh H y).card = satCodeg H x y := by simp only [satCodeg,mass_Nbh_eq_neighborFinset]
    rw [heq]
    have hle' : (d:ℝ) ≤ (satCodeg H x y:ℝ) := by
      have := mul_le_mul_of_nonneg_right hsqr (Real.sqrt_nonneg (n:ℝ))
      linarith
    exact (show d ≤ satCodeg H x y by exact_mod_cast hle').trans (Nat.le_mul_of_pos_left _ hq)
  · intro x
    have hi := thick_first_moment_le (hpal' x).1 (hpal' x).2
    have := mass_first_moment_le_real hi (err := u^2 * (s r:ℝ) * d₀) (by simpa only [d₀, mul_assoc] using herr)
    simpa only [twinMass, T, d₀, satCodeg, massCodeg, mass_Nbh_eq_neighborFinset, card_neighborFinset_eq_degree] using this
  · have hm2 : (m r:ℝ) ≤ u^2*(s r:ℝ) := hm.trans <| mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hu.le hu1 (by decide)) hs.le
    simpa only [twinLeak, twinOff, mass_Nbh_eq_neighborFinset, Fintype.card_fin] using
      (mass_leak_sum_le_real H T hm2).trans (hroute.trans (by nlinarith only [hub,sq_nonneg (n:ℝ)]))
  · have hcf (x) : (massCapFlags H T (s r) x).card ≤ cap := (hpal' x).2
    have htail := mass_real_tail_le_of_cap (m := m r) (thresh := (1 + u^10)*(s r:ℝ)) (by linarith) hcf
    have hsum : (∑ x, ((Nbh H x).card:ℝ)) ≤ n*(D*Real.sqrt n) := by
      simpa only [mass_Nbh_eq_neighborFinset, card_neighborFinset_eq_degree, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (sum_le_sum (s:=univ) (fun (x : Fin n) _ ↦ hdeg x))
    have hcs : (cap:ℝ) * ∑ x, ((Nbh H x).card:ℝ) ≤ (n:ℝ)^2 := calc
      _ ≤ (cap:ℝ) * (n*(D*Real.sqrt n)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (n*Real.sqrt n)*((cap:ℝ)*D) := by ring
      _ ≤ (n*Real.sqrt n)*Real.sqrt n := mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = (n:ℝ)^2 := by rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]; ring
    simpa only [satTailMass, satSelectedMass, satCodeg, massCodeg, mass_Nbh_eq_neighborFinset, Fintype.card_fin] using
      htail.trans (show _ ≤ u^10*(s r:ℝ)*(n:ℝ)^2 by linarith only [hub,hcs,hroute])

end Erdos713.Routing
