import Submission.WorldBranch
import Submission.RawMeans
import Submission.E66WorldLaw
import Submission.NearTailGate

/-! # Near-context counts in the global law

We remove just pairs of *identical* raw vertices before taking expectations. Different
vertices of the same low residue may remain: the clipping bound groups these together.
There are at most two diagonal vertices on which any representation is possible, even
for two independent copies of the same vertex. -/
noncomputable section
namespace Erdos66.WorldNear
open Window Finset Filter Real MeasureTheory NearTailGate
open scoped Erdos66.Sampler BigOperators ENNReal
variable (G : World)

abbrev Color := fun v : Raw ↦ Option (G.Palette v)
abbrev born : Born (Color G) := fun _ a ↦ a.isSome

/-- Real weight of a selected edge; the selector can test its multiplicity. -/
def sel (R : ℕ → Bool) (k : ℕ) : ℝ := if R k then (k:ℝ) else 0

@[simp] lemma sel_zero (R : ℕ → Bool) : sel R 0 = 0 := by simp [sel]
lemma sel_nonneg (R : ℕ → Bool) (k : ℕ) : 0 ≤ sel R k := by unfold sel; split <;> positivity
lemma sel_le (R : ℕ → Bool) (k : ℕ) : sel R k ≤ k := by unfold sel; split <;> first | rfl | positivity

abbrev lit (k : ℕ) : Bool := decide (k ≤ 1)
abbrev hvy (k : ℕ) : Bool := decide (1 < k)
abbrev all (_ : ℕ) : Bool := true

lemma light_heavy (k : ℕ) : sel lit k + sel hvy k = sel all k := by
  by_cases h : k ≤ 1 <;> simp [sel,all,lit,hvy,h,Nat.lt_of_not_ge]
lemma sel_lit_le_one (k : ℕ) : sel lit k ≤ 1 := by
  by_cases h : k ≤ 1 <;> simp [sel,lit,h, Nat.cast_le_one.mpr]

/-- Individual random edge restricted to distinct raw vertices. -/
def marked (n : ℕ) (R : ℕ → Bool) : Edge (Color G) :=
  fun v w a b ↦ if v=w then 0 else sel R (G.edge n v w a b)

def actual (V : Finset Raw) (n : ℕ) (R : ℕ → Bool) :=
  NearMass.raw V (born G) (marked G n R)

/-- The independent-copy summand, including the diagonal. -/
def fakePair (n : ℕ) (R : ℕ → Bool) (v w : Raw) : ℝ :=
  G.marginal v * G.marginal w * ∑ k, ∑ l, sel R (G.frameWeight n v w k l)

/-- Deterministic (fake) independent-copy mean, with a mark on each colored edge. -/
def fake (V : Finset Raw) (n : ℕ) (R : ℕ → Bool) := ∑ v ∈ V, ∑ w ∈ V, fakePair G n R v w

lemma actual_eq_sum (V : Finset Raw) (n : ℕ) (R : ℕ → Bool) (ω : G.Ω) :
    actual G V n R ω = ∑ v ∈ V, ∑ w ∈ V, marked G n R v w (ω v) (ω w) := by
  classical
  unfold actual NearMass.raw Clip.edges
  rw [sum_filter]
  apply sum_congr rfl; intro v _
  rw [sum_filter]
  cases hv : ω v with
  | none => simp [born,marked,World.edge]
  | some k =>
    simp only [born,Option.isSome_some,if_true]
    apply sum_congr rfl; intro w _
    cases ω w <;> simp [marked,World.edge]

lemma integrable_on_pair (v w : Raw) (F : Color G v → Color G w → ℝ) :
    Integrable (fun ω : G.Ω ↦ F (ω v) (ω w)) G.μ := by
  let f : Color G v × Color G w → ℝ := fun z ↦ F z.1 z.2
  have hm := (measurable_of_countable f).comp ((measurable_pi_apply v).prodMk (measurable_pi_apply w))
  apply Integrable.of_bound hm.aestronglyMeasurable (∑ z : Color G v × Color G w, ‖f z‖)
  exact ae_of_all _ (fun ω ↦ single_le_sum (f := fun z ↦ ‖f z‖) (fun _ _ ↦ norm_nonneg _) (mem_univ (ω v,ω w)))

lemma integral_marked (n : ℕ) (R : ℕ → Bool) (v w : Raw) :
    (∫ ω, marked G n R v w (ω v) (ω w) ∂G.μ) = if v=w then 0 else fakePair G n R v w := by
  classical
  by_cases hvw : v = w
  · simp [marked,hvw]
  let F k l := sel R (G.frameWeight n v w k l)
  have hm (k : G.Palette v) (l : G.Palette w) : MeasurableSet {ω : G.Ω | ω v = some k ∧ ω w = some l} :=
    (measurable_pi_apply v (measurableSet_singleton _)).inter (measurable_pi_apply w (measurableSet_singleton _))
  have h := RawMeans.integral_activePair (μ := G.μ) (fun ω ↦ ω v) (fun ω ↦ ω w) F hm
  have he (a : Color G v) (b : Color G w) : marked G n R v w a b = RawMeans.activePair F a b := by
    cases a <;> cases b <;> simp [marked,hvw,World.edge,F,RawMeans.activePair]
  simp_rw [he]; rw [h,if_neg hvw]; simp only [G.μ_pair hvw,fakePair,F,mul_sum]

lemma integral_actual (V : Finset Raw) (n : ℕ) (R : ℕ → Bool) :
    (∫ ω, actual G V n R ω ∂G.μ) = ∑ v ∈ V, ∑ w ∈ V, if v=w then 0 else fakePair G n R v w := by
  simp_rw [actual_eq_sum]
  have hi (v w : Raw) := integrable_on_pair G v w (marked G n R v w)
  rw [integral_finsetSum _ (fun v _ ↦ integrable_finsetSum _ (fun w _ ↦ hi v w))]
  exact sum_congr rfl fun v _ ↦ by rw [integral_finsetSum _ (fun w _ ↦ hi v w)]; exact sum_congr rfl fun w _ ↦ integral_marked G n R v w

lemma fakePair_nonneg (n : ℕ) (R : ℕ → Bool) (v w : Raw) : 0 ≤ fakePair G n R v w :=
  mul_nonneg (mul_nonneg (G.marginal_nonneg _) (G.marginal_nonneg _))
    (sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ sel_nonneg ..)))

lemma fake_nonneg (V : Finset Raw) (n : ℕ) (R : ℕ → Bool) : 0 ≤ fake G V n R :=
  sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ fakePair_nonneg ..))

lemma fake_split (V : Finset Raw) (n : ℕ) : fake G V n lit + fake G V n hvy = fake G V n all := by
  simp only [fake, fakePair, ←sum_add_distrib, ←mul_add,light_heavy]

lemma actual_le_fake (V : Finset Raw) (n : ℕ) (R : ℕ → Bool) :
    (∫ ω, actual G V n R ω ∂G.μ) ≤ fake G V n R := by
  rw [integral_actual]; exact sum_le_sum fun v _ ↦ sum_le_sum fun w _ ↦ by split <;> first | exact le_rfl | exact fakePair_nonneg ..

/-- Remove the diagonal from both endpoint summations, leaving its own sum as the gap. -/
lemma diag_split {I : Type*} [DecidableEq I] (s : Finset I) (f : I → I → ℝ) :
    (∑ v ∈ s, ∑ w ∈ s, f v w) = (∑ v ∈ s, ∑ w ∈ s, if v=w then 0 else f v w) + ∑ v ∈ s, f v v := by
  rw [←sum_add_distrib]
  refine sum_congr rfl fun v hv ↦ ?_
  conv_rhs => rhs; rw [←sum_ite_eq_of_mem s v (f v) hv]
  rw [←sum_add_distrib]
  exact sum_congr rfl fun w _ ↦ by split_ifs <;> simp

lemma mem_diag {n : ℕ} {v : Raw} (hv : G.layout.valid v) (k l : G.Palette v)
    (hn : G.frameWeight n v v k l ≠ 0) : v ∈ G.layout.diagonalFrames n :=
  G.layout.mem_diagonalFrames_of_kernel hv (fun _ ↦ G.tab v k) (fun _ ↦ G.tab v l) hn

lemma diagonal_bound (V : Finset Raw) {n : ℕ} (F : Raw → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (loc : ∀ v ∈ V, F v ≠ 0 → v ∈ G.layout.diagonalFrames n)
    (cap : ∀ v ∈ V, F v ≤ D) : (∑ v ∈ V, F v) ≤ 2*D := by
  classical
  let S := V.filter (· ∈ G.layout.diagonalFrames n)
  have hs : S.card ≤ 2 := (card_le_card (t := G.layout.diagonalFrames n) (fun v hv ↦ (mem_filter.mp hv).2)).trans (G.layout.card_diagonalFrames n)
  calc
    _ = ∑ v ∈ S, F v := (sum_filter_of_ne loc).symm
    _ ≤ ∑ _v ∈ S, D := sum_le_sum fun v hv ↦ cap v (mem_filter.mp hv).1
    _ = S.card * D := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hD

lemma fake_light_loss (V : Finset Raw) (n : ℕ) (valid : ∀ v ∈ V, G.layout.valid v) :
    fake G V n lit ≤ (∫ ω, actual G V n lit ω ∂G.μ) + 2 := by
  rw [integral_actual, fake, diag_split V (fakePair G n lit)]
  apply add_le_add_right
  refine (diagonal_bound G V (n := n) _ zero_le_one ?_ ?_).trans_eq (mul_one 2)
  · intro v hv hn
    by_contra h
    have hz (k l : G.Palette v) : G.frameWeight n v v k l = 0 := not_ne_iff.mp (fun hk ↦ h (mem_diag G (valid v hv) k l hk))
    exact hn (by simp [fakePair,hz])
  · intro v hv
    unfold fakePair
    calc
      _ ≤ G.marginal v * G.marginal v * ∑ _k : G.Palette v, ∑ _l : G.Palette v, (1:ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (G.marginal_nonneg _) (G.marginal_nonneg _))
        exact sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ sel_lit_le_one _
      _ = G.q v * G.q v := by
        have hc : (Fintype.card (G.Palette v):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        simp only [World.marginal,sum_const,card_univ,nsmul_eq_mul,mul_one]; field_simp
      _ ≤ _ := by simpa using mul_le_mul (G.q_mem v).2 (G.q_mem v).2 (G.q_mem v).1 zero_le_one

/-- Full actual near weight, including literal repeated raw vertices. -/
def core (V : Finset Raw) (n : ℕ) (ω : G.Ω) := ∑ v ∈ V, ∑ w ∈ V, G.edge n v w (ω v) (ω w)

lemma core_gap (V : Finset Raw) (n : ℕ) (ω : G.Ω) (valid : ∀ v ∈ V, G.layout.valid v) {W : ℕ}
    (bound : ∀ v ∈ V, ∀ k l : G.Palette v, G.frameWeight n v v k l ≤ W) :
    |(core G V n ω : ℝ) - actual G V n lit ω - actual G V n hvy ω| ≤ 2*(W:ℝ) := by
  classical
  let f v w := (G.edge n v w (ω v) (ω w) : ℝ)
  have hsum : actual G V n lit ω + actual G V n hvy ω =
    ∑ v ∈ V, ∑ w ∈ V, if v=w then 0 else f v w := by
    simp only [actual_eq_sum,←sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ sum_congr rfl fun w _ ↦ by
      by_cases h : v=w
      · simp [marked,h]
      · simp only [marked,h,if_false,light_heavy]; rfl
  have hc : (core G V n ω : ℝ) = ∑ v ∈ V, ∑ w ∈ V, f v w := by simp [core,f]
  have he := (diag_split V f).trans (congrArg (· + ∑ v ∈ V, f v v) hsum.symm)
  have hd : (∑ v ∈ V, f v v) ≤ 2*(W:ℝ) := by
    apply diagonal_bound G V (n := n) _ (Nat.cast_nonneg W)
    · intro v hv hn; cases hv' : ω v with
      | none => simp [f,hv',World.edge] at hn
      | some k => exact mem_diag G (valid v hv) k k (by simpa [f,hv',World.edge] using hn)
    · intro v hv; cases hv' : ω v with
      | none => simp [f,hv',World.edge]
      | some k => simpa [f,hv',World.edge] using bound v hv k k
  have h0 : 0 ≤ ∑ v ∈ V, f v v := sum_nonneg fun v _ ↦ Nat.cast_nonneg _
  rw [hc, he, show actual G V n lit ω + actual G V n hvy ω + (∑ v ∈ V, f v v) - actual G V n lit ω - actual G V n hvy ω = ∑ v ∈ V, f v v by ring,abs_of_nonneg h0]
  exact hd

/-- Deterministic geometry of one near slab. `T` contains representative natural targets. -/
structure Slice where
  V : Finset Raw
  M : ℕ
  M_pos : 0 < M
  T : Finset ℕ
  W : ℕ

namespace Slice
variable (S : Slice)

def red (n : ℕ) : Fin S.M := ⟨n % S.M, Nat.mod_lt _ S.M_pos⟩
abbrev cl (v : Raw) : Fin S.M := S.red v.low
abbrev turn (n : ℕ) (r : Fin S.M) : Fin S.M := S.red n-r

lemma inv (n : ℕ) : Function.Involutive (S.turn n) := by
  have : NeZero S.M := ⟨S.M_pos.ne'⟩
  exact sub_sub_cancel _

lemma compat {v w : Raw} {n : ℕ} (h : v.low+w.low ≡ n [MOD S.M]) : S.cl w = S.turn n (S.cl v) := by
  have : NeZero S.M := ⟨S.M_pos.ne'⟩
  apply eq_sub_of_add_eq'
  apply Fin.ext
  exact (Nat.add_mod _ _ _).symm.trans h

def frame : Frame Raw (Color G) where
  vertices := S.V
  modulus := S.M
  residue := S.cl
  prof := S.T
  turn := S.turn
  light n := marked G n lit
  heavy n := marked G n hvy
  W := S.W

def Bad := NearMass.bad 40 S.V S.cl (born G)

/-- All pointwise geometric conditions are restricted to the vertices and targets used. -/
structure Geometric (b : ℕ) : Prop where
  valid : ∀ v ∈ S.V, G.layout.valid v
  divisor : ∀ v ∈ S.V, S.M ∣ G.L v.era
  targets : ∀ r ∈ S.T, band b r
  W_pos : 0 < S.W
  bounded : ∀ n, band b n → ∀ v ∈ S.V, ∀ w ∈ S.V, ∀ k l, G.frameWeight n v w k l ≤ S.W
  reps : ∀ n, band b n → ∃ r ∈ S.T, ∀ v ∈ S.V, ∀ w ∈ S.V, ∀ k l,
    G.frameWeight n v w k l = G.frameWeight r v w k l

lemma edge_le_of_cap {n : ℕ} {v w : Raw} (k : Color G v) (l : Color G w)
    (h : ∀ a b, G.frameWeight n v w a b ≤ S.W) : G.edge n v w k l ≤ S.W := by
  cases k <;> cases l <;> simp [World.edge,h]

lemma reg {b : ℕ} (g : S.Geometric G b) : (S.frame G).Regular (born G) := by
  refine ⟨Nat.cast_pos.mpr g.W_pos,fun r _ ↦ S.inv r,?_,?_⟩
  all_goals intro r hr v hv w hw k l _ _
  all_goals change 0 ≤ marked G r _ v w k l ∧ marked G r _ v w k l ≤ _ ∧ _
  all_goals by_cases heq : v=w
  all_goals first | (simp [marked,heq,frame]; done) | skip
  all_goals refine ⟨by rw [marked,if_neg heq]; exact sel_nonneg ..,?_,?_⟩
  · rw [marked,if_neg heq]; exact sel_lit_le_one _
  · intro he; apply S.compat
    apply G.edge_complementary (g.valid v hv) (g.valid w hw) (g.divisor v hv) (g.divisor w hw) (k := k) (l := l)
    intro h; apply he; change marked G r lit v w k l = 0; simp [marked,h]
  · rw [marked,if_neg heq]; apply (sel_le ..).trans
    change (G.edge r v w k l:ℝ) ≤ (S.W:ℝ)
    exact_mod_cast S.edge_le_of_cap G k l (g.bounded r (g.targets r hr) v hv w hw)
  · intro he; apply S.compat
    apply G.edge_complementary (g.valid v hv) (g.valid w hw) (g.divisor v hv) (g.divisor w hw) (k := k) (l := l)
    intro h; apply he; change marked G r hvy v w k l = 0; simp [marked,h]

lemma actual_congr {n r : ℕ} (h : ∀ v ∈ S.V, ∀ w ∈ S.V, ∀ k l,
      G.frameWeight n v w k l = G.frameWeight r v w k l) (R : ℕ → Bool) :
    actual G S.V n R = actual G S.V r R := by
  funext ω
  simp only [actual_eq_sum]
  apply sum_congr rfl; intro v hv; apply sum_congr rfl; intro w hw
  cases ω v <;> cases ω w <;> simp [marked,World.edge,h v hv w hw]

/-- Occupancy bound directly in terms of the *canonical* `q` of the World. -/
lemma bad_small {lam : ℝ} (hlam : 0 ≤ lam)
    (small : ∀ r : Fin S.M, (∑ v ∈ S.V with S.cl v = r, G.q v) ≤ lam) :
    G.μ.real (S.Bad G) ≤ (S.M:ℝ)*lam^40 := by
  classical
  let A (v : Raw) := {o : Color G v | o.isSome}
  have hsum (l : Fin S.M) : (∑ v ∈ S.V with S.cl v = l, G.coordLaw v (A v)) ≤ ENNReal.ofReal lam := by
    simp_rw [A,G.coordLaw_isSome]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (G.q_mem i).1)]
    exact ENNReal.ofReal_le_ofReal (small l)
  have h := Clip.any_overflow G.coordLaw S.V S.cl A (fun v ↦ Set.Countable.measurableSet (Set.to_countable _)) univ 40 (ENNReal.ofReal lam) (fun l _ ↦ by
    convert! hsum l using 2; ext; simp)
  have hμ : G.μ (S.Bad G) ≤ (S.M:ℝ≥0∞)*(ENNReal.ofReal lam)^40 := by
    refine (measure_mono (μ := G.μ) (t := {ω | ∃ l ∈ (univ : Finset (Fin S.M)), 40 ≤ (Clip.live S.V S.cl (fun v o ↦ o ∈ A v) l ω).card}) ?_).trans ?_
    · rintro ω ⟨l,_,hl⟩; exact ⟨l,mem_univ _,Nat.le_of_lt hl⟩
    · change (Measure.infinitePi G.coordLaw) _ ≤ _
      simpa using h
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,ENNReal.toReal_ofReal hlam] using ENNReal.toReal_mono (by finiteness) hμ

end Slice

/-- Slab hypotheses for analysis of the fake expectations. The selectors and weights
match `World.fake_mass_eq_sum_range` without any color loss on the marked side. -/
def Flat (S : ℕ → Slice) : Prop := SmallBand (fun b n ↦ fake G (S b).V n all - log n)
def Rare (S : ℕ → Slice) : Prop := ∀ d : ℝ, 0 < d → ∀ᶠ b in atTop, ∀ n, band b n →
  exp (S b).W * fake G (S b).V n hvy ≤ d*b

lemma log_lt_twice_index {b n : ℕ} (hb : 0 < b) (hn : band b n) : log n ≤ 2*b := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity : 0 < 2^b) hn.1
  have h := log_le_log (Nat.cast_pos.mpr hn') (by exact_mod_cast hn.2.le : (n:ℝ) ≤ 2^(b+1))
  rw [log_pow] at h
  have hh : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  push_cast at h; nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (b:ℝ)+1)]

/-- All stochastic input is deduced on the single infinite world. Clipping failure can
in turn be certified deterministically via `Slice.bad_small`. -/
theorem ae_core (S : ℕ → Slice)
    (geom : ∀ᶠ b in atTop, (S b).Geometric G b)
    (entropy : NoEntropy (fun b ↦ (S b).T))
    (clip : Summable (fun b ↦ G.μ.real ((S b).Bad G)))
    (loss : ∀ d : ℝ, 0 < d → ∀ᶠ b in atTop, ((S b).V.card:ℝ)^2*G.μ.real ((S b).Bad G) ≤ d*b)
    (wsmall : ∀ d : ℝ, 0 < d → ∀ᶠ b in atTop, ((S b).W:ℝ) ≤ d*b)
    (flat : Flat G S) (rare : Rare G S) :
    ∀ᵐ ω ∂G.μ, SmallBand (fun b n ↦ (core G (S b).V n ω : ℝ) - log n) := by
  let Z (b : ℕ) := (S b).frame G
  have bound (b n : ℕ) : (∫ ω, actual G (S b).V n lit ω ∂G.μ) ≤ fake G (S b).V n all := by
    have h := actual_le_fake G (S b).V n lit
    linarith only [h, fake_nonneg G (S b).V n hvy, fake_split G (S b).V n]
  have hl : ∀ᶠ b in atTop, ∀ r ∈ (Z b).prof, (Z b).lmean (born G) G.coordLaw r ≤ 3*b := by
    filter_upwards [geom,flat 1 zero_lt_one,eventually_gt_atTop 0] with b g hz hb r hr
    change (∫ ω, actual G (S b).V r lit ω ∂G.μ) ≤ _
    have h := le_abs_self _ |>.trans (hz r (g.targets r hr))
    linarith [bound b r,log_lt_twice_index hb (g.targets r hr)]
  have near := NearTailGate.ae_uniform Z (born G) G.coordLaw (C := 40) (by decide)
    (geom.mono fun b g ↦ (S b).reg G g) (geom.mono fun b g n hn ↦ by
      obtain ⟨r,hr,he⟩ := g.reps n hn
      exact ⟨r,hr,(S b).actual_congr G he lit,(S b).actual_congr G he hvy⟩)
    entropy clip loss (D := 3) (by norm_num) hl (fun d hd ↦ by
      filter_upwards [geom,rare d hd] with b g h r hr
      exact (mul_le_mul_of_nonneg_left (actual_le_fake G (S b).V r hvy) (exp_nonneg _)).trans (h r (g.targets r hr)))
  filter_upwards [near] with ω hω
  intro d hd
  have hp : 0 < d/8 := by linarith
  have hh : ∀ᶠ b : ℕ in atTop, 2 ≤ d/8*b := by
    obtain ⟨k,hk⟩ := exists_nat_gt (2/(d/8))
    filter_upwards [eventually_ge_atTop k] with b hb
    have := (div_le_iff₀ hp).mp (le_trans hk.le (Nat.cast_le.mpr hb)); linarith
  filter_upwards [geom,hω (d/8) hp,flat _ hp,rare _ hp,wsmall _ hp,hh] with b g dev hflat hrare hW htwo n hn
  have hd₁ := (dev n hn).1; have hd₂ := (dev n hn).2
  change |actual G (S b).V n lit ω - ∫ x, actual G (S b).V n lit x ∂G.μ| ≤ _ at hd₁
  change |actual G (S b).V n hvy ω| ≤ _ at hd₂
  have hgap := core_gap G (S b).V n ω g.valid (fun v hv k l ↦ g.bounded n hn v hv v hv k l)
  have h₁ := fake_light_loss G (S b).V n g.valid
  have h₃ := fake_split G (S b).V n
  have h₄ := bound b n
  have h₅ := hflat n hn
  have h₆ : fake G (S b).V n hvy ≤ d/8*b := by
    apply (le_mul_of_one_le_left (fake_nonneg ..) (one_le_exp (Nat.cast_nonneg _))).trans (hrare n hn)
  rw [abs_le] at hgap hd₁ hd₂ h₅ ⊢
  constructor <;> linarith

end Erdos66.WorldNear
