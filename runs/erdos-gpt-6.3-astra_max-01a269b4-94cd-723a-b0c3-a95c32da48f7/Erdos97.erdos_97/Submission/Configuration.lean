import Submission.Separation
import Submission.Low
import Submission.Weights

/-!
# A strictly supported configuration with four equal distances at every point

In layer zero we tilt the usual normal so it points exactly along the radius
from the corresponding layer-two point. This does not change its first-order
asymptotics. The comparison estimates then give strict support for every pair,
for one simultaneous choice of the parameters.
-/

noncomputable section
namespace Erdos97.Construction
open Complex Filter Topology
open scoped ComplexConjugate

variable {a : Index → ℝ}

/-- An adjustment involving a single omitted marker `m`. -/
def adjust (t : ℝ) (m : ℂ) : ℂ := normal t * m - ↑(t^2 / auxU t) * (m - 1)

lemma scale_adjust {t : ℝ} (ht : t ≠ 0) (m : ℂ) :
    (scale t : ℂ) * adjust t m = 1 - (turn t)^2 * m := by
  have hs : scale t * (t^2 / auxU t) = 1 := by
    rw [← mul_div_assoc, scale_mul ht, div_self (auxU_pos t).ne']
  rw [adjust, mul_sub, ← mul_assoc, ← one_sub_turn_sq ht, ← mul_assoc, ← ofReal_mul, hs,
    ofReal_one]
  ring

lemma jet_adjust {m : Param → ℂ} (hm : Jet a m 0) :
    Jet a (fun u => adjust u.1 (m u)) I := by
  have hc : Tendsto (fun u => ((u.1^2 / auxU u.1 : ℝ) : ℂ)) (paramFilter a) (𝓝 0) := by
    simpa [Pi.div_def] using (((tendsto_t a).pow 2).div (tendsto_auxU a) one_ne_zero).ofReal
  have hn := (jet_normal a).mul hm
  constructor
  · simpa only [adjust, sub_self, mul_zero, sub_zero] using
      hn.val.sub (hc.mul (hm.val.sub_const 1))
  · have h := hn.vel.sub (hc.mul hm.vel)
    rw [add_zero, mul_zero, sub_zero] at h
    refine h.congr' (Eventually.of_forall fun u => ?_)
    unfold adjust
    ring

def Site.tilt (p : Site) (F : Marker) (a : Index → ℝ) (u : Param) : ℂ :=
  if p.layer = 0 then adjust u.1 (pairs a u (p.missing F)) else normal u.1

lemma Site.jet_tilt (p : Site) (F : Marker) (a : Index → ℝ) : Jet a (p.tilt F a) I := by
  unfold tilt
  by_cases hp : p.layer = 0
  · have hm : Jet a (fun u => pairs a u (p.missing F)) 0 := by
      simpa using (shape_pairs a (p.missing F)).jet
    simpa [hp] using jet_adjust hm
  · simpa [hp] using jet_normal a

lemma Site.support_layer (F : Marker)
    (ha : ∀ i, 0 < a i ∧ a i < 1) (hi : Function.Injective a)
    (hw : Function.Injective (weight a)) {p q : Site} (hne : p ≠ q) (hl : p.layer = q.layer) :
    ∀ᶠ u in paramFilter a, (conj (p.tilt F a u * p.body F a u) *
      (q.body F a u - p.body F a u)).re < 0 := by
  by_cases hs : p.slots = q.slots
  · obtain ⟨hp, hd⟩ := Site.eq_or_low hl hs hne
    filter_upwards [eventually_ne_zero a, eventually_pairs_injective ha hi,
      eventually_pair_circle a, (p.shape_body F a).jet.val.eventually_ne one_ne_zero]
      with u ht hmi hc h0
    obtain ⟨hm0, s, hr⟩ := hc
    apply Site.low_support hp (hl.symm.trans hp) hs hd F (singles a u) (pairs a u)
      (turn u.1) (p.tilt F a u) s (scale u.1) (scale_pos ht) _ hm0 hmi hr h0
    rw [tilt, if_pos hp, scale_adjust ht]
  · exact support_same (p.shape_body F a) (q.shape_body F a) (p.jet_tilt F a) (hw.ne hs)

/-- Undo the common similarity in a comparison of two layers. -/
lemma support_layers {f g D : Param → ℂ} {x y : ℝ}
    (hf : Shape a f x) (hg : Shape a g y) (hD : Jet a D I)
    (hx : x ∈ Set.Ico (0 : ℝ) (1/4)) (hy : y ∈ Set.Ico (0 : ℝ) (1/4))
    (j l : Fin 3)
    (heq : j = l → ∀ᶠ u in paramFilter a, (conj (D u * f u) * (g u - f u)).re < 0) :
    ∀ᶠ u in paramFilter a, (conj ((turn u.1)^j.val * (D u * f u)) *
      ((turn u.1)^l.val * g u - (turn u.1)^j.val * f u)).re < 0 := by
  have cases : l.val < j.val ∨ j = l ∨ l.val = j.val + 1 ∨ l.val = j.val + 2 := by omega
  rcases cases with hl | rfl | hl | hl
  · filter_upwards [eventually_ne_zero a,
      support_down hf hg hD (j.val - l.val) (by omega)] with u ht hu
    have hw := turn_ne ht
    have h := support_mul (pow_ne_zero j.val hw) hu
    have hh : (turn u.1)^j.val * ((turn u.1)⁻¹ ^ (j.val - l.val) * g u) =
        (turn u.1)^l.val * g u := by
      rw [← mul_assoc, inv_pow]
      nth_rw 1 [← Nat.add_sub_of_le hl.le]
      rw [pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ hw)]
    rw [hh] at h
    exact h
  · filter_upwards [eventually_ne_zero a, heq rfl] with u ht hu
    exact support_mul (pow_ne_zero _ (turn_ne ht)) hu
  · filter_upwards [eventually_ne_zero a, support_next hf hg hD hx hy] with u ht hu
    rw [hl, pow_succ, mul_assoc _ _ (g u)]
    exact support_mul (pow_ne_zero _ (turn_ne ht)) hu
  · filter_upwards [eventually_ne_zero a, support_far hf hg hD] with u ht hu
    rw [hl, pow_add, mul_assoc _ _ (g u)]
    exact support_mul (pow_ne_zero _ (turn_ne ht)) hu

def positions (F : Marker) (a : Index → ℝ) (u : Param) (p : Site) : ℂ :=
  p.pos F (turn u.1) (singles a u) (pairs a u)

def directions (F : Marker) (a : Index → ℝ) (u : Param) (p : Site) : ℂ :=
  (turn u.1)^p.layer.val * (p.tilt F a u * p.body F a u)

lemma eventually_support (F : Marker) (ha : ∀ i, 0 < a i ∧ a i < 1) (hi : Function.Injective a)
    (hb : ∀ U, weight a U ∈ Set.Ico (0 : ℝ) (1/4)) (hw : Function.Injective (weight a)) :
    ∀ᶠ u in paramFilter a, ∀ p q, p ≠ q →
      (conj (directions F a u p) * (positions F a u q - positions F a u p)).re < 0 := by
  refine eventually_all.mpr fun p => eventually_all.mpr fun q =>
    eventually_imp_distrib_left.mpr fun hne => ?_
  exact support_layers (p.shape_body F a) (q.shape_body F a) (p.jet_tilt F a)
    (hb _) (hb _) p.layer q.layer (Site.support_layer F ha hi hw hne)

/-- The resulting configuration, expressed solely in terms of strict support and distances. -/
theorem configuration :
    ∃ z n : Site → ℂ,
      (∀ p q, p ≠ q → (conj (n p) * (z q - z p)).re < 0) ∧
      ∀ p, ∃ (f : Fin 4 → Site) (R : ℝ), Function.Injective f ∧
        ∀ i, f i ≠ p ∧ ‖z (f i) - z p‖ = R := by
  obtain ⟨F, -, hF⟩ := marker_exists
  obtain ⟨a, ha, hi, hb, hw⟩ := weights_exist
  have : (paramFilter a).NeBot := paramFilter_neBot ha
  have h := eventually_support F ha hi hb hw
  obtain ⟨u, hu, ht, hm0, s, hs⟩ :=
    (h.and ((eventually_ne_zero a).and (eventually_pair_circle a))).exists
  refine ⟨positions F a u, directions F a u, hu, ?_⟩
  exact Site.four F hF (turn u.1) (singles a u) (partners a u) (pairs a u)
    (fun _ => rfl) hm0 ‖turn u.1 - 1‖ s (fun i => norm_forward ht (a i))
    (fun i => norm_forward ht (-a i + u.1 * u.2 i)) hs

end Erdos97.Construction
