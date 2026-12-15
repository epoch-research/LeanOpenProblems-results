import Submission.P.Box

noncomputable section
namespace Erdos104.P
open Erdos104 D A M W T Z H Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

namespace TransportAux
open Finset

def crossing (c : Clock) (s : Pair → Pair) (A : Finset Pair) (b : Pair → ℝ) (p : Pair) :=
  |flag A (c.step p) * b (c.step p) - flag A p * b (s p)|

/-- Charge each old exit twice, plus the signed change of the flag along the new
permutation. This also covers steps that skip a gap and land back in the core. -/
lemma crossing_total (c : Clock) (s : Pair → Pair) (A : Finset Pair) (hA : A ⊆ c.P)
    (hs : ∀ p ∈ c.P, s p ∈ A → c.step p = s p) {L : ℝ} {b : Pair → ℝ}
    (hb : ∀ p ∈ c.P, |b p| ≤ L ∧ |b (s p)| ≤ L) :
    ∑ p ∈ c.P, crossing c s A b p ≤ 2 * L * (A.filter fun p => s p ∉ A).card := by
  let D := A.filter fun p => s p ∉ A
  have hD : D ⊆ c.P := (filter_subset _ _).trans hA
  have hperm : ∑ p ∈ c.P, flag A (c.step p) = ∑ p ∈ c.P, flag A p :=
    sum_nbij c.step (fun _ hp => c.bij.mapsTo hp) c.bij.injOn c.bij.surjOn (fun _ _ => rfl)
  have hcard : ∑ p ∈ c.P, flag D p = (D.card:ℝ) := by
    unfold flag
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hD]
  calc
    _ ≤ ∑ p ∈ c.P, L * (2 * flag D p + (flag A (c.step p) - flag A p)) := by
      refine sum_le_sum fun p hp => ?_
      have ho := (hb p hp).2
      have hn := (hb _ (c.bij.mapsTo hp)).1
      by_cases h : p ∈ A
      · by_cases h' : s p ∈ A
        · simp [crossing,flag,D,h,h',hs p hp h']
        · by_cases h'' : c.step p ∈ A
          · simp [crossing,flag,D,h,h',h'']
            exact ((abs_sub _ _).trans (add_le_add hn ho)).trans_eq (by ring)
          · norm_num [crossing,flag,D,h,h',h'']; exact ho
      · by_cases h'' : c.step p ∈ A
        · simpa [crossing,flag,D,h,h''] using hn
        · simp [crossing,flag,D,h,h'']
    _ = _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,hcard,sum_sub_distrib,hperm,sub_self,add_zero]
      change L * (2 * (D.card:ℝ)) = 2 * L * (D.card:ℝ)
      ring

lemma flag_nn (A : Finset Pair) (p : Pair) : 0 ≤ flag A p := by
  unfold flag; split <;> simp

lemma shift_max {x y t g d δ α β : ℝ} (hg : g ≤ x - y + δ * d) (ha : 0 ≤ α)
    (hn : 0 ≤ δ * d) :
    max (α*g - (α*x - β*t)) 0 ≤ δ * (α*d) + |β*t - α*y| := by
  apply max_le
  · linarith only [mul_le_mul_of_nonneg_left hg ha, le_abs_self (β*t - α*y)]
  · rw [mul_left_comm δ]
    exact add_nonneg (mul_nonneg ha hn) (abs_nonneg _)

lemma shift_abs {x y t d δ α β : ℝ} (h : |y-x| ≤ δ * d) (ha : 0 ≤ α) :
    |β*t - α*x| ≤ δ * (α*d) + |β*t - α*y| := by
  rw [add_comm]
  refine (abs_sub_le _ (α*y) _).trans (add_le_add le_rfl ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg ha,mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left h ha

lemma time_eq (w : Crop z) : w.B.s.U = z.U := by
  change w.B.t.U = z.time.U
  rw [w.time]

/-- The bulk error is paid from the count on the core. The crossing error is
linear in the number of curves, hence negligible on the quadratic scale. -/
lemma transport (w : Crop z) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℝ, 0 < L → ∀ᶠ i in z.U,
      ∀ b : Pair → ℝ, (∀ p ∈ (Y.s (parent i)).P, |b p| ≤ L) →
      ∀ f : Pair → ℝ, (∀ p ∈ (w.B.s i).P, f p ≤ δ * inner z C i p +
        crossing (w.B.s i) (Y.s (parent i)).step (core (z.atI i)) b p) →
      (w.B.s i).avg f ≤ ε := by
  obtain ⟨R,hR,hc⟩ := w.count
  let δ := ε/2/R
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro L hL
  obtain ⟨K,_,hk⟩ := w.B.count
  rw [w.time] at hk
  have hb : ∀ᶠ i in z.U, 16 * L * K / (ε/2) ≤ (k i:ℝ) :=
    Y.t.big.eventually (eventually_ge_atTop _)
  filter_upwards [hc,hk,hb] with i hi hki hbi b hbound f hf
  rw [w.curves,w.size] at hki
  have hcross := crossing_total (w.B.s i) (Y.s (parent i)).step (core (z.atI i))
    (w.inside i).1 (fun p hp hx => w.step i p hp ((w.inside i).1 hx))
    (b := b) (L := L) (fun p hp => ⟨hbound p ((w.inside i).2 hp),
      hbound _ ((Y.s (parent i)).bij.mapsTo ((w.inside i).2 hp))⟩)
  have hj : (((core (z.atI i)).filter fun p =>
      (Y.s (parent i)).step p ∉ core (z.atI i)).card:ℝ) ≤ 8 * (curves (z.atI i)).card := by
    exact_mod_cast jumps (z.atI i)
  have hsum : ∑ p ∈ (w.B.s i).P, inner z C i p = ∑ p ∈ core (z.atI i), C (parent i) p := by
    simp only [inner,flag,ite_mul,one_mul,zero_mul]
    rw [sum_ite_mem,inter_eq_right.mpr (w.inside i).1]
  apply (div_le_iff₀ (w.B.s i).pos).mpr
  refine (sum_le_sum hf).trans ?_
  rw [sum_add_distrib,← mul_sum,hsum]
  change _ ≤ ε * w.B.size i ^ 2
  conv_rhs => rw [w.size]
  refine (add_le_add (mul_le_mul_of_nonneg_left hi hd.le)
    (hcross.trans (mul_le_mul_of_nonneg_left hj (by positivity)))).trans ?_
  have hdR : δ * R = ε/2 := div_mul_cancel₀ _ hR.ne'
  rw [← mul_assoc δ,hdR]
  have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos he)).mp hbi)
    (Nat.cast_nonneg (α := ℝ) (k i))
  linarith only [ht,mul_le_mul_of_nonneg_left hki (show 0 ≤ 16 * L by positivity)]

end TransportAux

open TransportAux

theorem Crop.move (w : Crop z) {g : Pay} (h : Capped Y.s C g) : Cheap w.B.s (inner z g) := by
  intro ε he
  obtain ⟨δ,hd,ht⟩ := transport w he
  obtain ⟨L,hL,hb⟩ := h δ hd
  refine ⟨L,hL,?_⟩
  rw [time_eq w]
  filter_upwards [ht L hL,z.charge,Y.t.inherit.eventually hb] with i hi hc hbi
  obtain ⟨b,hb⟩ := hbi
  refine ⟨fun p => flag (core (z.atI i)) p * b p,?_,?_⟩
  · intro p hp
    by_cases h : p ∈ core (z.atI i)
    · simpa [flag,h] using (hb p ((w.inside i).2 hp)).1
    · simpa [flag,h] using hL.le
  · refine hi b (fun p hp => (hb p hp).1) _ ?_
    intro p hp
    have hp' := (w.inside i).2 hp
    exact shift_max (hb p hp').2 (flag_nn _ _) (mul_nonneg hd.le (zero_le_one.trans (hc p hp')))

theorem Crop.slow (w : Crop z) {g : Pay} (h : Bounded Y.s g) (hc : Calm Y.s C g) :
    Slow w.B.s (inner z g) := by
  unfold Slow
  rw [time_eq w]
  refine tendsto_order.mpr ⟨fun _ hr => Eventually.of_forall fun i => hr.trans_le ?_,?_⟩
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (w.B.s i).pos.le
  · intro ε he
    obtain ⟨δ,hd,ht⟩ := transport w (half_pos he)
    obtain ⟨L,hL,hb⟩ := h
    filter_upwards [ht L hL,Y.t.inherit.eventually hb,Y.t.inherit.eventually (hc δ hd)]
      with i hi hbi hci
    refine lt_of_le_of_lt (hi (g (parent i)) hbi _ ?_) (half_lt_self he)
    intro p hp
    exact shift_abs (hci p ((w.inside i).2 hp)) (flag_nn _ _)

end Erdos104.P
