import Submission.Clipping
import Submission.WorldNearBox

/-!
# Clipping the near contexts of the sampled world

`bad` uses strict overflow of a low class in the actual near pool. It has the
same definition as `WorldNear.Slice.Bad` on this pool and modulus, but does not
require the concentration, profile, or mean-comparison files. The coordinate
law in the witness estimate is the world's single global product law.
-/

namespace Erdos66.NearWorldClip
open Finset Filter Real MeasureTheory Window Schedule ScheduleNear WorldNearBox
open scoped Erdos66.Sampler ENNReal Topology
noncomputable section

variable {C : ℝ} (G : Geometry C) (W : World)

abbrev pool (N cut : ℕ) := W.layout.nearContexts N cut

lemma modulus_pos (N : ℕ) : 0 < D G N :=
  period_pos (fun k ↦ (G.prime k).two_le) _

abbrev red (N x : ℕ) : Fin (D G N) := ⟨x % D G N, Nat.mod_lt _ (modulus_pos G N)⟩
abbrev cl (N : ℕ) (v : Raw) := red G N v.low
abbrev born (v : Raw) (o : Option (W.Palette v)) : Prop := o.isSome

/-- Independent of the target and of its profile representative. -/
def bad (N cut : ℕ) : Set W.Ω := {ω | ∃ l ∈ (pool W N cut).image (cl G N),
  40 < (Clip.live (pool W N cut) (cl G N) (born W) l ω).card}

abbrev pBad (N cut : ℕ) : ℝ := W.μ.real (bad G W N cut)

/-- Convert the real sums of activation probabilities to the ENNReal class
masses and apply the witness bound to the actual infinite product. Strict
`40 < card` implies `40 ≤ card`; the extra factor of mass is not needed. -/
theorem prob_le_of_mass {N cut : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (mass : ∀ l : Fin (D G N), ∑ v ∈ (pool W N cut).filter (fun v ↦ cl G N v = l),
      W.q v ≤ lam) : pBad G W N cut ≤ (D G N : ℝ) * lam^40 := by
  classical
  let V := pool W N cut
  let A (v : Raw) : Set (Option (W.Palette v)) := {o | o.isSome}
  have h := Clip.any_overflow W.coordLaw V (cl G N) A (fun _ ↦ .of_discrete)
    univ 40 (ENNReal.ofReal lam) (fun l _ ↦ by
      simp only [A, W.coordLaw_isSome, ← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ (W.q_mem v).1)]
      apply ENNReal.ofReal_le_ofReal
      convert! mass l using 1
      apply sum_congr _ (fun _ _ ↦ rfl)
      ext v; simp [V])
  have hp : W.μ (bad G W N cut) ≤ (D G N : ℝ≥0∞) * (ENNReal.ofReal lam)^40 := by
    rw [W.μ_eq]
    refine (measure_mono ?_).trans (by simpa only [card_univ, Fintype.card_fin] using h)
    rintro ω ⟨l, _, hl⟩
    exact ⟨l, mem_univ _, hl.le⟩
  simpa only [pBad, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hlam] using ENNReal.toReal_mono (by finiteness) hp

variable {G W} {N cut : ℕ}

theorem prob_le (s : Slab G W N cut) : pBad G W N cut ≤ exp (-12*F G N) :=
  (prob_le_of_mass G W (exp_nonneg _) s.mass_fin).trans s.clip_factor

/-- Price of clipping even if every ordered edge on a bad outcome costs `B`. -/
theorem weighted_loss_le (s : Slab G W N cut) {B : ℝ} (hB : 0 ≤ B) (hBF : B ≤ exp (F G N)) :
    ((pool W N cut).card:ℝ)^2 * B * pBad G W N cut ≤ exp (-8*F G N) :=
  NearBox.clip_expectation_loss (by linarith [s.large]) (prob_le s) hB hBF s.card

theorem loss_le (s : Slab G W N cut) :
    ((pool W N cut).card:ℝ)^2 * pBad G W N cut ≤ exp (-8*F G N) := by
  simpa using weighted_loss_le s zero_le_one (one_le_exp (by linarith [s.large]))

/-- A marked independent-copy pair, with the world's actual single-colour
marginals. Keeping two palette sums even at `v = w` is intentional. -/
abbrev fakePair (W : World) (n : ℕ) (R : ℕ → Bool) (v w : Raw) : ℝ :=
  W.marginal v * W.marginal w * ∑ k, ∑ l,
    if R (W.frameWeight n v w k l) then (W.frameWeight n v w k l : ℝ) else 0

lemma fakePair_le {v w : Raw} {n : ℕ} (R : ℕ → Bool) {B : ℝ} (hB : 0 ≤ B)
    (hcap : ∀ k l, (W.frameWeight n v w k l : ℝ) ≤ B) :
    fakePair W n R v w ≤ B * W.q v * W.q w := by
  calc
    _ ≤ W.marginal v * W.marginal w * ∑ _k : W.Palette v, ∑ _l : W.Palette w, B := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (W.marginal_nonneg _) (W.marginal_nonneg _))
      exact sum_le_sum fun k _ ↦ sum_le_sum fun l _ ↦ by split <;> first | exact hcap k l | exact hB
    _ = _ := by
      simp only [World.marginal, sum_const, card_univ, nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := W.Palette v)),
        Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := W.Palette w))]

/-- Fake mass on a *single* low residue, without assuming independence of
coincident real vertices. -/
theorem fake_class_le (s : Slab G W N cut) (l : Fin (D G N)) (n : ℕ) (R : ℕ → Bool)
    {B : ℝ} (hB : 0 ≤ B) (hcap : ∀ v ∈ pool W N cut, ∀ w ∈ pool W N cut,
      ∀ k a, (W.frameWeight n v w k a : ℝ) ≤ B) :
    let S := (pool W N cut).filter fun v ↦ cl G N v = l
    ∑ v ∈ S, ∑ w ∈ S, fakePair W n R v w ≤ B * exp (-(2*F G N)/3) := by
  dsimp only
  let S := (pool W N cut).filter fun v ↦ cl G N v = l
  have hS : S ⊆ pool W N cut := filter_subset ..
  have hmass : ∑ v ∈ S, W.q v ≤ exp (-F G N/3) := s.mass_fin l
  calc
    _ ≤ ∑ v ∈ S, ∑ w ∈ S, B * W.q v * W.q w := sum_le_sum fun v hv ↦ sum_le_sum fun w hw ↦
      fakePair_le R hB (hcap v (hS hv) w (hS hw))
    _ = B * (∑ v ∈ S, W.q v)^2 := by simp only [sq, ←mul_sum, ←sum_mul, mul_assoc]
    _ ≤ B * exp (-F G N/3)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun v _ ↦ (W.q_mem v).1) hmass _) hB
    _ = _ := by rw [sq, ←exp_add]; congr 2; ring

/-- Contribution of all self-complementary low classes of target `n` in the
independent-copy model, diagonal included. The bound is uniform in the mark. -/
def fakeFixed (G : Geometry C) (W : World) (N cut n : ℕ) (R : ℕ → Bool) : ℝ :=
  ∑ l ∈ univ.filter (fun l : Fin (D G N) ↦ red G N n - l = l),
    let S := (pool W N cut).filter fun v ↦ cl G N v = l
    ∑ v ∈ S, ∑ w ∈ S, fakePair W n R v w

theorem fake_fixed_le (s : Slab G W N cut) (n : ℕ) (R : ℕ → Bool)
    {B : ℝ} (hB : 0 ≤ B) (hcap : ∀ v ∈ pool W N cut, ∀ w ∈ pool W N cut,
      ∀ k l, (W.frameWeight n v w k l : ℝ) ≤ B) :
    fakeFixed G W N cut n R ≤ 2*B*exp (-(2*F G N)/3) := by
  let K := univ.filter (fun l : Fin (D G N) ↦ red G N n - l = l)
  calc
    _ ≤ ∑ _l ∈ K, B * exp (-(2*F G N)/3) := sum_le_sum fun l _ ↦ fake_class_le s l n R hB hcap
    _ = (K.card:ℝ) * (B * exp (-(2*F G N)/3)) := by simp
    _ ≤ 2 * (B * exp (-(2*F G N)/3)) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Clip.fixed_fin_sub_le_two (red G N n)) (by positivity)
    _ = _ := (mul_assoc ..).symm

/-- The only nonzero fake terms with equal classes are on the fixed classes.
This uses actual points of the two fibres and divisibility by the common
modulus; it does not assume independence or distinctness. -/
lemma frame_compatible (s : Slab G W N cut) {n : ℕ} {v w : Raw}
    (hv : v ∈ pool W N cut) (hw : w ∈ pool W N cut)
    {k : W.Palette v} {l : W.Palette w} (hn : W.frameWeight n v w k l ≠ 0) :
    cl G N w = red G N n - cl G N v := by
  rw [World.frameWeight, Carry.kernel_eq_card] at hn
  obtain ⟨⟨x,y⟩,hxy⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨hm,ha⟩ := mem_filter.mp hxy
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  have hs : x+y=n := by simpa using ha
  have hx' := (((W.tab v k).mem_fiber _ _ _ _ x (W.layout.nearContexts_bounds hv).low_lt).mp hx).1
  have hy' := (((W.tab w l).mem_fiber _ _ _ _ y (W.layout.nearContexts_bounds hw).low_lt).mp hy).1
  have h₁ : v.low ≡ x [MOD D G N] := hx' ▸ Nat.mod_mod_of_dvd x (s.divisor hv)
  have h₂ : w.low ≡ y [MOD D G N] := hy' ▸ Nat.mod_mod_of_dvd y (s.divisor hw)
  let : NeZero (D G N) := ⟨s.modulus_pos.ne'⟩
  apply eq_sub_of_add_eq'
  apply Fin.ext
  exact (Nat.add_mod ..).symm.trans (hs ▸ h₁.add h₂)

lemma fakePair_compatible (s : Slab G W N cut) {n : ℕ} {v w : Raw}
    (hv : v ∈ pool W N cut) (hw : w ∈ pool W N cut) (R : ℕ → Bool)
    (hn : fakePair W n R v w ≠ 0) : cl G N w = red G N n - cl G N v := by
  by_contra h
  have hz : ∀ k l, W.frameWeight n v w k l = 0 := fun _ _ ↦
    not_ne_iff.mp (fun hkl ↦ h (frame_compatible s hv hw hkl))
  exact hn (by simp [fakePair, hz])

/-- Reindexing as the exact equal-class part of the full marked fake sum
(`FixedClasses.same`), not just a majorant for two designated classes. -/
theorem fakeFixed_eq_same (s : Slab G W N cut) (n : ℕ) (R : ℕ → Bool) :
    fakeFixed G W N cut n R = ∑ v ∈ pool W N cut,
      ∑ w ∈ (pool W N cut).filter (fun w ↦ cl G N v = cl G N w), fakePair W n R v w := by
  let V := pool W N cut
  let K := univ.filter (fun l : Fin (D G N) ↦ red G N n - l = l)
  let P (v : Raw) := ∑ w ∈ V.filter (fun w ↦ cl G N v = cl G N w), fakePair W n R v w
  have supp (v : Raw) (hv : v ∈ V) (hn : P v ≠ 0) : cl G N v ∈ K := by
    obtain ⟨w, hw, hne⟩ := exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _, (fakePair_compatible s hv hw R hne).symm.trans he.symm⟩
  calc
    _ = ∑ l ∈ K, ∑ v ∈ V.filter (fun v ↦ cl G N v = l), P v := by
      refine sum_congr rfl fun l _ ↦ sum_congr rfl fun v hv ↦ sum_congr ?_ (fun _ _ ↦ rfl)
      ext w
      simp only [V, mem_filter, (mem_filter.mp hv).2, eq_comm]
    _ = _ := (sum_fiberwise_eq_sum_filter V K (cl G N) P).trans (sum_filter_of_ne supp)

/-- The event uses the image of the pool, but its complement caps *every*
class, including a class with no candidate vertices. -/
lemma live_le_of_good {ω : W.Ω} (hg : ω ∉ bad G W N cut) (l : Fin (D G N)) :
    (Clip.live (pool W N cut) (cl G N) (born W) l ω).card ≤ 40 := by
  by_contra! h
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.zero_lt_of_lt h)
  obtain ⟨hV, hl, _⟩ := Clip.mem_live.mp hv
  exact hg ⟨l, mem_image.mpr ⟨v,hV,hl⟩, h⟩

/-- Positively scaled versions of the schedule's dyadic summability bound. -/
lemma summable_decay (G : Geometry C) (hg : ∀ᶠ k in atTop, G.growthBudget k ≤ k)
    {a : ℝ} (ha : 0 < a) : Summable (fun b : ℕ ↦ exp (-a * F G (2^b))) := by
  simp only [neg_mul]
  apply NearBox.summable_exp_neg
  filter_upwards [dyadic_log_paid G hg (d := a/2) (by positivity)] with b hb
  linarith

/-- Only an eventual certificate is needed. In particular there are no
assumptions on the first finitely many residues, masses, or capacities. -/
structure Dyadic (G : Geometry C) (W : World) (cuts : ℕ → ℕ) : Prop where
  growth : ∀ᶠ k in atTop, G.growthBudget k ≤ k
  slabs : ∀ᶠ b : ℕ in atTop, Slab G W (2^b) (cuts b)

/-- A bridge for an arbitrary sequence of sufficiently large cutoffs. -/
theorem of_certificates (a : Align G W) (hg : ∀ᶠ k in atTop, G.growthBudget k ≤ k)
    (hs : ∀ᶠ b : ℕ in atTop, Certificate G (slotK W) (2^b)) {cuts : ℕ → ℕ}
    (hc : ∀ᶠ b : ℕ in atTop, let N : ℕ := 2^b; ⌊(N:ℝ)^(1-G.κ (J G N))⌋₊ ≤ cuts b) :
    Dyadic G W cuts := ⟨hg, hs.mp (hc.mono fun _ hcut H ↦ a.slab H hcut)⟩

/-- Take `Q b := NearScale.Q W.layout (2^b)`. The resulting cut is
`NearScale.A G (2^b) + NearScale.Q W.layout (2^b)` by definition. -/
abbrev dyadicCut (G : Geometry C) (Q : ℕ → ℕ) (b : ℕ) :=
  let N : ℕ := 2^b
  ⌊(N:ℝ)^(1-G.κ (J G N))⌋₊ + Q b

theorem dyadic_of_slotBudget (G : Geometry C) (W : World) (a : Align G W)
    (hC : 0 ≤ C) (hg : ∀ᶠ k in atTop, G.growthBudget k ≤ k)
    (hK : SlotBudget G (slotK W)) (Q : ℕ → ℕ) : Dyadic G W (dyadicCut G Q) :=
  of_certificates a hg (dyadic_master G hC hg hK) (.of_forall fun b ↦ Nat.le_add_right _ (Q b))

theorem dyadic (G : Geometry C) (W : World) (a : Align G W) (hC : 0 ≤ C)
    (hg : ∀ᶠ k in atTop, G.growthBudget k ≤ k) {M : ℝ} (hM : 0 ≤ M)
    (ht : ∀ᶠ k in atTop, ((W.D k).t : ℝ) * (1+log (W.D k).K) ≤ M * G.rate 1 k * log (G.p k))
    (Q : ℕ → ℕ) : Dyadic G W (dyadicCut G Q) :=
  ⟨hg, (WorldNearBox.dyadic G W a hC hg hM ht).mono fun b h ↦ h _ (Nat.le_add_right _ (Q b))⟩

namespace Dyadic
variable {cuts : ℕ → ℕ} (d : Dyadic G W cuts)
include d

theorem overflow : ∀ᶠ b : ℕ in atTop, pBad G W (2^b) (cuts b) ≤ exp (-12*F G (2^b)) :=
  d.slabs.mono fun _ s ↦ prob_le s

theorem summable : Summable (fun b : ℕ ↦ pBad G W (2^b) (cuts b)) := by
  apply (summable_decay G d.growth (a := 12) (by norm_num)).of_norm_bounded_eventually
  simpa only [Nat.cofinite_eq_atTop, Real.norm_of_nonneg measureReal_nonneg] using d.overflow

theorem ae_good : ∀ᵐ ω ∂W.μ, ∀ᶠ b : ℕ in atTop, ω ∉ bad G W (2^b) (cuts b) := by
  apply ae_eventually_notMem
  have h (b : ℕ) : ENNReal.ofReal (pBad G W (2^b) (cuts b)) = W.μ (bad G W (2^b) (cuts b)) :=
    ofReal_measureReal (measure_ne_top _ _)
  simpa only [h] using d.summable.tsum_ofReal_lt_top.ne

theorem ae_live_le : ∀ᵐ ω ∂W.μ, ∀ᶠ b : ℕ in atTop, ∀ l : Fin (D G (2^b)),
    (Clip.live (pool W (2^b) (cuts b)) (cl G (2^b)) (born W) l ω).card ≤ 40 :=
  d.ae_good.mono fun _ h ↦ h.mono fun _ hg ↦ live_le_of_good hg

theorem loss_exp : ∀ᶠ b : ℕ in atTop,
    ((pool W (2^b) (cuts b)).card:ℝ)^2 * pBad G W (2^b) (cuts b) ≤ exp (-8*F G (2^b)) :=
  d.slabs.mono fun _ s ↦ loss_le s

/-- This is also useful with the run cap: `wsmall 1 zero_lt_one` gives the
hypothesis, without any independent comparison of the cap with `exp F`. -/
theorem cap_paid {B : ℕ → ℕ} (hb : ∀ᶠ b in atTop, (B b : ℝ) ≤ b) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ b : ℕ in atTop, (B b:ℝ) ≤ exp (a*F G (2^b)) := by
  filter_upwards [hb, dyadic_log_paid G d.growth ha, eventually_ge_atTop 1] with b hB hpay hpos
  exact hB.trans ((log_le_iff_le_exp (Nat.cast_pos.mpr hpos)).mp hpay)

theorem weighted_exp {B : ℕ → ℕ} (hb : ∀ᶠ b in atTop, (B b : ℝ) ≤ b) :
    ∀ᶠ b : ℕ in atTop, ((pool W (2^b) (cuts b)).card:ℝ)^2 * B b * pBad G W (2^b) (cuts b)
      ≤ exp (-8*F G (2^b)) := by
  filter_upwards [d.slabs, d.cap_paid hb zero_lt_one] with b s h
  exact weighted_loss_le s (Nat.cast_nonneg _) (by simpa using h)

theorem exp_small (ε : ℝ) (hε : 0 < ε) : ∀ᶠ b : ℕ in atTop, exp (-8*F G (2^b)) ≤ ε*b := by
  filter_upwards [d.slabs, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/ε)] with b s hb
  exact (exp_le_one_iff.mpr (by linarith [s.large])).trans (by simpa [mul_comm] using (div_le_iff₀ hε).mp hb)

theorem exp_isLittleO : (fun b : ℕ ↦ exp (-8*F G (2^b))) =o[atTop] (fun b : ℕ ↦ (b:ℝ)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  simpa only [Real.norm_of_nonneg (exp_nonneg _), Real.norm_natCast] using d.exp_small ε hε

theorem weighted_isLittleO {B : ℕ → ℕ} (hb : ∀ᶠ b in atTop, (B b : ℝ) ≤ b) :
    (fun b : ℕ ↦ ((pool W (2^b) (cuts b)).card:ℝ)^2 * B b * pBad G W (2^b) (cuts b))
      =o[atTop] (fun b : ℕ ↦ (b:ℝ)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [d.weighted_exp hb, d.exp_small ε hε] with b h h'
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) measureReal_nonneg),
    Real.norm_natCast]
  exact h.trans h'

/-- The unweighted loss as requested by the light-tail gate. -/
theorem loss (ε : ℝ) (hε : 0 < ε) : ∀ᶠ b : ℕ in atTop,
    ((pool W (2^b) (cuts b)).card:ℝ)^2 * pBad G W (2^b) (cuts b) ≤ ε*b :=
  (d.loss_exp.and (d.exp_small ε hε)).mono fun _ h ↦ h.1.trans h.2

/-- Exactly the `clip` and `loss` arguments of `WorldNear.ae_core` for the
canonical choices of its `Slice.V` and `Slice.M`; `Slice.W` and `Slice.T`
are irrelevant. -/
theorem gate : Summable (fun b : ℕ ↦ pBad G W (2^b) (cuts b)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop, ((pool W (2^b) (cuts b)).card:ℝ)^2 *
      pBad G W (2^b) (cuts b) ≤ ε*b := ⟨d.summable, d.loss⟩

/-- If desired, discard the entire fixed classes in the comparison model. The
single dyadic threshold works for every target, selector and frame-weight
bound on that slab. The right side is itself summable by `summable_decay`. -/
theorem fake_fixed_exp {B : ℕ → ℕ} (hb : ∀ᶠ b in atTop, (B b : ℝ) ≤ b) :
    ∀ᶠ b : ℕ in atTop, let N : ℕ := 2^b
      ∀ n (R : ℕ → Bool), (∀ v ∈ pool W N (cuts b), ∀ w ∈ pool W N (cuts b),
        ∀ k l, W.frameWeight n v w k l ≤ B b) →
        fakeFixed G W N (cuts b) n R ≤ 2 * exp (-F G N/3) := by
  filter_upwards [d.slabs, d.cap_paid hb (a := 1/3) (by norm_num)] with b s h
  dsimp only
  intro n R hcap
  calc
    _ ≤ 2 * B b * exp (-(2*F G (2^b))/3) := fake_fixed_le s n R (Nat.cast_nonneg (B b))
      (fun v hv w hw k l ↦ Nat.cast_le.mpr (hcap v hv w hw k l))
    _ ≤ 2 * exp ((1/3)*F G (2^b)) * exp (-(2*F G (2^b))/3) := by gcongr
    _ = _ := by rw [mul_assoc, ←exp_add]; congr 2; ring

end Dyadic

end
end Erdos66.NearWorldClip
