import Submission.Projection

/-!
# Algebraic projective data and frequent patterns

After normalizing a projective frame, the infinitesimal projective equation forces
every coordinate ratio to be killed by every rational derivation. On a single edge
the same argument makes its cross ratio algebraic. For a positive-probability event,
`Scene.floodLemma` supplies many translates with their prescribed finite patches
contained in a single secured family of wires.
-/

/- Frequent finite patterns, hyperplane tests, and normalizing projective frames. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

/-- Not covered by as many proper hyperplanes as the vector space dimension. -/
def Broad {ι J : Type} [Fintype J] (u : ι → Vec J) :=
  ∀ a : J → Vec J, (∀ j, a j ≠ 0) → ∃ i, ∀ j, a j ⬝ᵥ u i ≠ 0

abbrev Coord (J : Type) := Vec J ≃ₗ[ℝ] Vec J

/-- After the change of coordinates, the point set contains the coordinate frame. -/
def Standard {ι J : Type} [DecidableEq J] (u : ι → Vec J) :=
  (∀ j : J, ∃ i c, c ≠ (0:ℝ) ∧ u i = c • Pi.single j (1:ℝ)) ∧
    ∃ i c, c ≠ (0:ℝ) ∧ u i = c • (1:Vec J)

def StandardLemma := ∀ {ι J : Type} [Fintype J] [DecidableEq J] (u : ι → Vec J),
  Broad u → ∃ T : Coord J, Standard (fun i => T (u i))

/-- A template with allowed entries in A. -/
def Written {ι J : Type} (u : ι → Vec J) (A : Set ℝ) :=
  ∃ T : Coord J, ∀ i, ∃ c : ℝ, c ≠ 0 ∧ ∀ j, c * T (u i) j ∈ A

def algReals := {x : ℝ | IsAlgebraic ℚ x}

def WrittenLemma := ∀ {ι J : Type} [Fintype J] (u : ι → Vec J),
  Broad u → Pinned u → Written u algReals

/-- The cross ratio giving the affine division after sending `d` to infinity. -/
def ratio4 (v : Slot → ℝ) (a b c d : Slot) :=
  ((v c-v a)*(v b-v d))/((v c-v b)*(v a-v d))

def Dist4 (a b c d : Slot) := a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def Diffuse (d : ℕ) (ν : Measure Hue) :=
  ∀ a : Vec (Axis d), a ≠ 0 → ∀ᵐ s ∂ν, a ⬝ᵥ zed d s ≠ 0

def ThinOn {ι J : Type} [Fintype ι] [Fintype J] (u : ι → Vec J) (r : ℝ) :=
  ∀ a : Vec J, a ≠ 0 → ((univ.filter fun i => a ⬝ᵥ u i = 0).card : ℝ) ≤ r

abbrev pts (d : ℕ) (L : Finset Wire) : ↥L → Vec (Ext d) := fun l => pointLift d l

namespace Scene
variable {g : ℝ}

def Cloud (d : ℕ) (μ : Law g) := ∃ r : ℝ, 0 < g ∧ Price g r ∧ Maximal μ r d ∧ Frozen μ d

def Frequent (μ : Law g) (E : Set (Scene g)) := MeasurableSet E ∧ 0 < (μ : Measure (Scene g)).real E

/-- A positive density of copies of the event E, each with a patch in the same secured family. -/
structure Flood (d : ℕ) (E : Set (Scene g)) (R n : ℕ) (δ : ℝ)
    (x : Scene g) (L : Finset Wire) (S : Finset Z) : Prop where
  fine : x.Fine
  fits : Fits d x
  pin : Secured d L
  bound : L.card ≤ n
  many : δ*(n:ℝ)^2 ≤ S.card
  shifts : ∀ i ∈ S, (act g).shift i x ∈ E
  patches : ∀ i ∈ S, x.patch (sqAt i R) ⊆ L

def FloodLemma := ∀ {g : ℝ} {d : ℕ} {μ : Law g}, Cloud d μ →
  ∀ {E}, Frequent μ E → ∀ R : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ,
    ∃ n ≥ N, ∃ x L S, Flood d E R n δ x L S

def RatioLemma := ∀ {g : ℝ} {d : ℕ} {x : Scene g} {L : Finset Wire} {i : Z},
  0 < g → Fits d x → Secured d L → x.live i → (∀ k, x.line i k ∈ L) →
    ∀ a b c e, Dist4 a b c e → IsAlgebraic ℚ (ratio4 (x.vel i) a b c e)

def DivideLemma := ∀ {g : ℝ} {d : ℕ} {x : Scene g} {i : Z},
  0 < g → Fits d x → x.live i → ∀ a b c e, Dist4 a b c e → ∀ f : Vec (Axis d),
  let h := fun l : Wire => f ⬝ᵥ zed d l.hue
  let u := fun k => pointLift d (x.line i k)
  let y := fun k => h (x.line i k)
  let t := ratio4 (x.vel i) a b c e
  y e = 0 → (∃ m, y m ≠ 0) →
    t / y b ≠ 0 ∧ (1-t) / y c ≠ 0 ∧ 1 / y a ≠ 0 ∧
      (t / y b) • u b + ((1-t) / y c) • u c = (1 / y a) • u a

def DiffuseLemma := ∀ {g : ℝ} {d : ℕ} {μ : Law g}, Cloud d μ → Diffuse d (palette μ)

def ThinLemmaWin := ∀ {g : ℝ} {d : ℕ} {μ : Law g} {x : Scene g}, Cloud d μ →
  Diffuse d (palette μ) → Typical μ x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ThinOn (pts d (x.win n)) (ε*n)
end Scene
end
end Four

/- Positive-density returns whose entire patches lie in one secured core. -/
namespace Four.Scene
noncomputable section
open Filter Topology MeasureTheory Finset

variable {g : ℝ}

open scoped Classical in
/-- Half the limiting frequency in a square still gives twice the required count. -/
private lemma many_visits {μ : Law g} (he : Extremal (Invar g) μ)
    {E : Set (Scene g)} (hE : Frequent μ E) :
    ∀ᵐ x ∂(μ : Measure (Scene g)), ∀ᶠ m : ℕ in atTop,
      2 * (μ : Measure (Scene g)).real E * (m : ℝ)^2 ≤
        (((sq m).filter fun i => (act g).shift i x ∈ E).card : ℝ) := by
  have havg := (act g).avg_ae he (f := E.indicator 1)
    ((integrable_const (1 : ℝ)).indicator hE.1) (measurable_const.indicator hE.1)
  rw [integral_indicator_one hE.1] at havg
  simp only [Act.avg, Set.indicator, Pi.one_apply, sum_boole] at havg
  let p := (μ : Measure (Scene g)).real E
  have hp : 0 < p := hE.2
  filter_upwards [havg] with x hx
  filter_upwards [hx.eventually_const_lt (half_lt_self hp)] with m hm
  calc
    _ = p / 2 * (2 * (m : ℝ))^2 := by dsimp [p]; ring
    _ ≤ p / 2 * (sq m).card := by
      rw [sq_card]
      push_cast
      gcongr
      linarith
    _ ≤ _ := ((lt_div_iff₀ (Nat.cast_pos.mpr (sq_card_pos m))).mp hm).le

open scoped Classical in
/-- Every failed patch meets a discarded wire, since the larger zone covers all
active lines in the doubled square. -/
private lemma missed_count {x : Scene g} (hx : x.Fine) (L : Finset Wire)
    {R m : ℕ} (hR : R ≤ m) (hm : 1 ≤ m) :
    ((sq m).filter fun i => ¬ x.patch (sqAt i R) ⊆ L).card ≤
      (sq R).card * ((2*(m+R)+1) * (x.zone (4*m) \ L).card) := by
  refine (card_le_card ?_).trans (x.touches_neighbors m R _)
  intro i hi
  obtain ⟨hi, hbad⟩ := mem_filter.mp hi
  obtain ⟨l, hl, hmiss⟩ := Finset.not_subset.mp hbad
  obtain ⟨j, hj, hjlive, k, rfl⟩ := x.mem_patch.mp hl
  refine mem_filter.mpr ⟨hi, j, hj, hjlive, k, mem_sdiff.mpr ⟨?_, hmiss⟩⟩
  refine hx.zone_mem.mpr ⟨x.line_mem hjlive k, ?_⟩
  unfold Wire.inside
  refine (x.line_bound (sqAt_subset_sq_double hi hR hj) k).trans ?_
  push_cast
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact le_trans (show 2 * (2 * (m : ℝ) + 1) ≤ 4 * m * 2 by linarith)
    (mul_le_mul_of_nonneg_left (width_lo _) (by positivity))

private lemma tendsto_four_mul : Tendsto (fun m : ℕ => 4*m) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun m => Nat.le_mul_of_pos_left m (by decide : 0 < 4)) tendsto_id

open scoped Classical in
/-- The core loses sublinearly many wires, hence for fixed radius the number of
centers losing a patch is subquadratic. -/
private lemma few_missed {x : Scene g} (hx : x.Fine) {c : ℝ} {L : ℕ → Finset Wire}
    (hc : x.Core c L) (R : ℕ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ m : ℕ in atTop,
      (((sq m).filter fun i => ¬ x.patch (sqAt i R) ⊆ L (4*m)).card : ℝ) ≤ p * (m : ℝ)^2 := by
  have hcard : (0 : ℝ) < (sq R).card := Nat.cast_pos.mpr (sq_card_pos R)
  let ε := p / (20 * (sq R).card)
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop 1,
    tendsto_four_mul.eventually (hc.loss ε hε)] with m hR hm hloss
  let D := x.zone (4*m) \ L (4*m)
  have hD : (D.card : ℝ) ≤ ε * (4 * (m : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hloss
  have hlen : 2 * ((m : ℝ) + R) + 1 ≤ 5 * m := by
    exact_mod_cast (show 2*(m+R)+1 ≤ 5*m by omega)
  calc
    _ ≤ ((sq R).card : ℝ) * ((2 * ((m : ℝ) + R) + 1) * D.card) := by
      exact_mod_cast missed_count hx (L (4*m)) hR hm
    _ ≤ ((sq R).card : ℝ) * ((5 * (m : ℝ)) * (ε * (4 * (m : ℝ)))) := by gcongr
    _ = p * (m : ℝ)^2 := by unfold ε; field_simp; ring

/-- Convert the linear growth bound for windows to an integer size scale. -/
private lemma core_size {μ : Law g} {x : Scene g} (hx : Typical μ x)
    {c : ℝ} {L : ℕ → Finset Wire} (hc : x.Core c L) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ m : ℕ in atTop, (L (4*m)).card ≤ K*m := by
  classical
  obtain ⟨C, hC, hslow⟩ := hx.slow 3
  obtain ⟨K, hK⟩ := exists_nat_gt (4*C)
  refine ⟨K, Nat.cast_pos.mp (show (0 : ℝ) < K by linarith), ?_⟩
  filter_upwards [tendsto_four_mul.eventually hslow] with m hm
  have hwin : L (4*m) ⊆ x.win (3 * ((4*m : ℕ) : ℝ)) :=
    fun _ hl => (mem_filter.mp (hc.sub _ hl)).1
  refine (card_le_card hwin).trans ?_
  apply (Nat.cast_le (α := ℝ)).mp
  calc
    _ ≤ C * ((4*m : ℕ) : ℝ) := by simpa only [Nat.cast_ofNat] using hm
    _ = (4*C) * m := by push_cast; ring
    _ ≤ _ := by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg _)

/-- Choose one normal scene and keep visits to the event whose patches avoid
all wires discarded from the large secured core. -/
theorem floodLemma : FloodLemma := by
  classical
  intro g d μ hcloud E hE R
  obtain ⟨r, hg, hr, hmax, hfr⟩ := hcloud
  let p := (μ : Measure (Scene g)).real E
  have hp : 0 < p := hE.2
  obtain ⟨x, hx, hvis⟩ := ((normal_ae hg hmax hfr).and (many_visits hmax.ext hE)).exists
  obtain ⟨c, hc, hcore⟩ := cores hg hr
  obtain ⟨L, hL⟩ := hcore hmax.toBest hx.typical
  have hreg : Regular μ d x L := ⟨hx, c, hc, hL⟩
  have hpin := tendsto_four_mul.eventually (secure hg hr hmax hreg)
  have hmiss := few_missed hx.typical.1 hL R hp
  obtain ⟨K, hK, hsize⟩ := core_size hx.typical hL
  refine ⟨p / (K : ℝ)^2, by positivity, ?_⟩
  intro N
  obtain ⟨m, hm, hsec, hbound, hV, hB⟩ :=
    ((eventually_ge_atTop N).and (hpin.and (hsize.and (hvis.and hmiss)))).exists
  let V := (sq m).filter fun i => (act g).shift i x ∈ E
  let B := (sq m).filter fun i => ¬ x.patch (sqAt i R) ⊆ L (4*m)
  refine ⟨K*m, hm.trans (Nat.le_mul_of_pos_left _ hK), x, L (4*m), V \ B,
    hx.typical.1, hx.fits, hsec, hbound, ?_, ?_, ?_⟩
  · have hVB : (V.card : ℝ) ≤ ((V \ B).card : ℝ) + B.card := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := V) (t := B))
    change 2 * p * (m : ℝ)^2 ≤ (V.card : ℝ) at hV
    change (B.card : ℝ) ≤ p * (m : ℝ)^2 at hB
    calc
      _ = p * (m : ℝ)^2 := by rw [Nat.cast_mul, mul_pow]; field_simp
      _ ≤ _ := by linarith only [hVB, hV, hB]
  · intro i hi
    obtain ⟨_, hvisit⟩ := mem_filter.mp (mem_sdiff.mp hi).1
    exact hvisit
  · intro i hi
    obtain ⟨hiv, hib⟩ := mem_sdiff.mp hi
    by_contra hbad
    exact hib (mem_filter.mpr ⟨(mem_filter.mp hiv).1, hbad⟩)

end
end Four.Scene

/- Hyperplanes and normalization of a projective frame in a broad family. -/
namespace Four
noncomputable section
open Module

private lemma dot_of_form {J : Type} [Fintype J] {f : Vec J →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    ∃ a : Vec J, a ≠ 0 ∧ ∀ v : Vec J, a ⬝ᵥ v = f v := by
  classical
  obtain ⟨a, rfl⟩ := (dotProductEquiv ℝ J).surjective f
  exact ⟨a, (dotProductEquiv ℝ J).map_ne_zero_iff.mp hf, fun _ => rfl⟩

/-- A set that does not span is contained in a proper linear hyperplane. -/
lemma exists_annihilator {J : Type} [Fintype J] (s : Set (Vec J))
    (h : Submodule.span ℝ s ≠ ⊤) : ∃ a : Vec J, a ≠ 0 ∧ ∀ v ∈ s, a ⬝ᵥ v = 0 := by
  obtain ⟨f, hf, he⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top h.lt_top inferInstance
  obtain ⟨a, ha, hdot⟩ := dot_of_form hf
  refine ⟨a, ha, fun v hv => ?_⟩
  rw [hdot, ← Submodule.mem_bot ℝ, ← he]
  exact Submodule.mem_map_of_mem (Submodule.subset_span hv)

private lemma span_of_broad {ι J : Type} [Fintype J] {u : ι → Vec J} (hu : Broad u) :
    Submodule.span ℝ (Set.range u) = ⊤ := by
  by_contra h
  obtain ⟨a, ha, han⟩ := exists_annihilator _ h
  obtain ⟨j, _⟩ := Function.ne_iff.mp ha
  obtain ⟨i, hi⟩ := hu (fun _ => a) (fun _ => ha)
  exact hi j (han _ (Set.mem_range_self i))

/-- A broad family contains a projective frame, which can be sent to the
coordinate points and the all-ones point. -/
theorem standardLemma : StandardLemma := by
  intro ι J _ _ u hu
  -- Extract a basis from the family and index it by the coordinate set.
  obtain ⟨b, hb⟩ : ∃ b : Basis J ℝ (Vec J), Set.range b ⊆ Set.range u := by
    let b₀ := Basis.ofSpan (span_of_broad hu).ge
    refine ⟨b₀.reindex (b₀.indexEquiv (Pi.basisFun ℝ J)), ?_⟩
    rw [Basis.range_reindex]
    exact Basis.ofSpan_subset (span_of_broad hu).ge
  -- Avoid all coordinate hyperplanes in this basis simultaneously.
  have hcoord (j : J) : b.coord j ≠ 0 := by
    intro h
    have h' := LinearMap.congr_fun h (b j)
    simp [Basis.coord_apply] at h'
  choose a ha hdot using fun j => dot_of_form (hcoord j)
  obtain ⟨i, hi⟩ := hu a ha
  let w (j : J) := b.coord j (u i)
  have hw (j : J) : w j ≠ 0 := by simpa only [hdot, w] using hi j
  -- Divide each coordinate by its value on the chosen point.
  let D : Coord J := LinearEquiv.piCongrRight fun j =>
    LinearEquiv.smulOfNeZero ℝ ℝ (w j)⁻¹ (inv_ne_zero (hw j))
  refine ⟨b.equivFun.trans D, ?_, i, 1, one_ne_zero, ?_⟩
  · intro j
    obtain ⟨k, hk⟩ := hb (Set.mem_range_self j)
    refine ⟨k, (w j)⁻¹, inv_ne_zero (hw j), ?_⟩
    funext l
    change (w l)⁻¹ * b.equivFun (u k) l = _
    rw [hk, b.equivFun_self, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases h : j = l
    · simp [h]
    · simp [h, Ne.symm h]
  · rw [one_smul]
    funext j
    exact inv_mul_cancel₀ (hw j)

end
end Four

/- In the coordinates of a projective frame, pinned points have algebraic representatives. -/
namespace Four
noncomputable section

variable {ι J : Type} [Fintype J] [DecidableEq J] {u : ι → Vec J}

/-- It suffices that on each column the matrix acts coordinatewise by a single
function preserving zero. This also allows the function to involve a derivation. -/
private lemma Standard.scalar_of_coord (h : Standard u) (M : J → Vec J)
    (he : ∀ i, ∃ f : ℝ → ℝ, f 0 = 0 ∧ ∀ j, M j ⬝ᵥ u i = f (u i j)) :
    ∃ c : ℝ, ∀ v : Vec J, ∀ j, M j ⬝ᵥ v = c * v j := by
  -- The coordinate points force all off-diagonal entries to vanish.
  have off (j k : J) (hk : k ≠ j) : M j k = 0 := by
    obtain ⟨i, a, ha, hi⟩ := h.1 k
    obtain ⟨f, h0, hf⟩ := he i
    have hz : a * M j k = 0 := by
      simpa [hi, Pi.single_eq_of_ne hk.symm, h0] using hf j
    exact (mul_eq_zero.mp hz).resolve_left ha
  -- The all-ones point determines a common diagonal entry.
  obtain ⟨i, a, ha, hi⟩ := h.2
  obtain ⟨f, _, hf⟩ := he i
  refine ⟨f a / a, fun v j => ?_⟩
  have diag (w : Vec J) : M j ⬝ᵥ w = M j j * w j := by
    unfold dotProduct
    refine Finset.sum_eq_single_of_mem j (Finset.mem_univ j) ?_
    intro k _ hk
    rw [off j k hk, zero_mul]
  have hj : M j j * a = f a := by
    simpa [hi] using (diag (u i)).symm.trans (hf j)
  rw [diag, (eq_div_iff ha).mpr hj]

/-- A linear map having every point of a standard family as an eigenvector is scalar. -/
lemma Standard.scalar (h : Standard u) (M : J → Vec J)
    (he : ∀ i, ∃ c : ℝ, ∀ j, M j ⬝ᵥ u i = c * u i j) :
    ∃ c : ℝ, ∀ v : Vec J, ∀ j, M j ⬝ᵥ v = c * v j := by
  apply h.scalar_of_coord M
  intro i
  obtain ⟨c, hc⟩ := he i
  exact ⟨fun x => c * x, mul_zero c, hc⟩

/-- In standard coordinates every derivation acts by a scalar on each column,
so it annihilates the ratios of coordinates within a column. -/
private lemma Standard.alg_div (h : Standard u) (ht : TangentField u) (i : ι) (j k : J) :
    IsAlgebraic ℚ (u i j / u i k) := by
  apply alg_of_deriv
  intro D
  obtain ⟨M, q, hM⟩ := ht D
  obtain ⟨c, hc⟩ := h.scalar_of_coord M fun t =>
    ⟨fun x => D x - q t * x, by simp, fun l => eq_sub_of_add_eq (hM t l).symm⟩
  have hd (l : J) : D (u i l) = (c + q i) * u i l := by
    rw [hM, hc, add_mul]
  simp only [D.leibniz_div, hd, smul_eq_mul]
  ring

theorem writtenLemma (hs : StandardLemma) : WrittenLemma := by
  classical
  intro ι J _ u hu hp
  obtain ⟨T, hT⟩ := hs u hu
  refine ⟨T, fun i => ?_⟩
  by_cases hz : ∃ k, T (u i) k ≠ 0
  · obtain ⟨k, hk⟩ := hz
    refine ⟨_, inv_ne_zero hk, fun j => ?_⟩
    change IsAlgebraic ℚ ((T (u i) k)⁻¹ * T (u i) j)
    rw [mul_comm, ← div_eq_mul_inv]
    exact hT.alg_div (hp.map T).2 i j k
  · push Not at hz
    refine ⟨1, one_ne_zero, fun j => ?_⟩
    rw [hz, mul_zero]
    exact isAlgebraic_zero

end
end Four

/- Algebraicity of velocity cross ratios in secured pencils. -/
namespace Four.Scene
noncomputable section

/-- A quadratic velocity field multiplies both products in the cross ratio
by the same factor under differentiation. The quotient rule holds even at zero. -/
private lemma deriv_ratio4 (D : Derivation ℚ ℝ ℝ) (v : Slot → ℝ) (A B C : ℝ)
    (hv : ∀ k, D (v k) = A + B * v k + C * v k ^ 2) (a b c e : Slot) :
    D (ratio4 v a b c e) = 0 := by
  have diff (j k : Slot) :
      D (v j - v k) = (v j - v k) * (B + C * (v j + v k)) := by
    rw [map_sub, hv, hv]
    ring
  have prod (j k l m : Slot) :
      D ((v j - v k) * (v l - v m)) =
        (v j - v k) * (v l - v m) * (2 * B + C * (v j + v k + v l + v m)) := by
    rw [D.leibniz, diff, diff, smul_eq_mul, smul_eq_mul]
    ring
  have cancel (u w r : ℝ) : w • (u * r) - u • (w * r) = 0 := by
    rw [smul_eq_mul, smul_eq_mul, mul_left_comm, sub_self]
  rw [ratio4, D.leibniz_div, prod, prod, add_right_comm (v c) (v a) (v b), cancel, smul_zero]

/-- The extra intercept coordinate is also affine in velocity at a live event. -/
private lemma flat_pointLift_dot {g : ℝ} {d : ℕ} {x : Scene g} {i : Z}
    (hf : Fits d x) (hi : x.live i) (f : Vec (Ext d)) :
    Flat (x.vel i) (fun k => f ⬝ᵥ pointLift d (x.line i k)) := by
  obtain ⟨a, b, hab⟩ := hf.dot (fun j => f (some j)) i hi
  refine ⟨f none * (x.pos i).2 + a, b - f none * (x.pos i).1, fun k => ?_⟩
  have hb : (x.line i k).b = (x.pos i).2 - (x.pos i).1 * x.vel i k :=
    eq_sub_of_add_eq (x.hits i k).symm
  dsimp only at hab ⊢
  rw [dotProduct, Fintype.sum_option]
  change f none * (x.line i k).b + (fun j => f (some j)) ⬝ᵥ zed d (x.line i k).hue = _
  rw [hb, hab k]
  ring

theorem ratioLemma : RatioLemma := by
  intro g d x L i _ hf hL hi hm a b c e _
  apply alg_of_deriv
  intro D
  obtain ⟨M, q, hM⟩ := hL.2 D
  obtain ⟨s, t, hs⟩ := flat_pointLift_dot hf hi (M (unitIx d))
  obtain ⟨r, u, hr⟩ := flat_pointLift_dot hf hi (M (velIx d))
  refine deriv_ratio4 D (x.vel i) r (u - s) (-t) ?_ a b c e
  intro k
  let l : ↥L := ⟨x.line i k, hm k⟩
  -- The unit coordinate determines the radial term of the tangent field.
  have h1 : D 1 = M (unitIx d) ⬝ᵥ pointLift d (x.line i k) + q l * 1 := hM l (unitIx d)
  have hv : D (x.vel i k) = M (velIx d) ⬝ᵥ pointLift d (x.line i k) + q l * x.vel i k :=
    hM l (velIx d)
  dsimp only at hs hr
  rw [D.map_one_eq_zero, hs k, mul_one] at h1
  rw [hv, hr k, eq_neg_of_add_eq_zero_right h1.symm]
  ring

end
end Four.Scene

/- Affine division on a live pencil after sending one of its slots to infinity. -/
namespace Four.Scene
noncomputable section

/-- All lifted coordinates, including the line intercept, are affine in velocity. -/
lemma Fits.point {g : ℝ} {d : ℕ} {x : Scene g} (h : Fits d x) {i : Z} (hi : x.live i)
    (j : Ext d) : Flat (x.vel i) (fun k => pointLift d (x.line i k) j) := by
  cases j with
  | none =>
    refine ⟨(x.pos i).2, -(x.pos i).1, fun k => ?_⟩
    calc
      (x.line i k).b = (x.pos i).2 - (x.pos i).1 * x.vel i k :=
        eq_sub_of_add_eq (x.hits i k).symm
      _ = (x.pos i).2 + x.vel i k * (-(x.pos i).1) := by ring
  | some j => exact h j i hi

/-- In the affine chart cut out by `f`, the cross ratio is the division parameter. -/
theorem divideLemma : DivideLemma := by
  intro g d x i hg hf hi a b c e hd f h u y t he hm
  let v := x.vel i
  have hv : StrictMono v := fun j k hjk =>
    (lt_add_of_pos_right _ hg).trans_le (x.gap (x.line_mem hi j) (x.line_mem hi k) hjk)
  have dv {j k : Slot} (hjk : j ≠ k) : v j - v k ≠ 0 :=
    sub_ne_zero.mpr (hv.injective.ne hjk)
  obtain ⟨hab, hac, hae, hbc, hbe, hce⟩ := hd
  -- The affine denominator vanishes at e and is not identically zero.
  obtain ⟨A, E, hAE⟩ : Flat v y := hf.dot f i hi
  rw [hAE e] at he
  have hy (k : Slot) : y k = E * (v k - v e) := by
    rw [hAE k, eq_neg_of_add_eq_zero_left he]
    ring
  obtain ⟨m, hm⟩ := hm
  rw [hy] at hm
  have hE : E ≠ 0 := (mul_ne_zero_iff.mp hm).1
  have ha : y a ≠ 0 := by rw [hy]; exact mul_ne_zero hE (dv hae)
  -- The two weights reduce to ordinary affine interpolation with a common denominator.
  have hb : t / y b = (v c - v a) / ((v c - v b) * y a) := by
    change ratio4 v a b c e / y b = _
    rw [ratio4, hy b, hy a]
    field_simp [dv hbc.symm, dv hae, dv hbe]
  have hc : (1 - t) / y c = (v a - v b) / ((v c - v b) * y a) := by
    change (1 - ratio4 v a b c e) / y c = _
    rw [ratio4, hy c, hy a]
    field_simp [dv hbc.symm, dv hae, dv hce]
    ring
  rw [hb, hc]
  have hden := mul_ne_zero (dv hbc.symm) ha
  refine ⟨div_ne_zero (dv hac.symm) hden, div_ne_zero (dv hab) hden,
    div_ne_zero one_ne_zero ha, ?_⟩
  funext j
  obtain ⟨r, s, hu⟩ : Flat v (fun k => u k j) := hf.point hi j
  dsimp only at hu
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu]
  field_simp [dv hbc.symm]
  ring

end
end Four.Scene

/- Quantitative conditions and measurable tests on finite windows. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

theorem algebraic_template : WrittenLemma := writtenLemma standardLemma

/-- The family of windows scales by `n`, with a factor of four so it contains
all the active wires in the radius `n` square. -/
def Plenty (L : Finset Wire) (r : ℝ) := ∀ k : Slot, r ≤ ((L.filter fun l => l.k = k).card:ℝ)

def Shape (L : Finset Wire) (c C : ℝ) (n : ℕ) :=
  Plenty L (c*n) ∧ (L.card:ℝ) ≤ C*n

/-- The predicate is Borel on any finite enumeration. -/
def Recognized (P : Finset Wire → Prop) :=
  ∀ (ι : Type) [Fintype ι], ∃ Q : (ι → Wire) → Prop, MeasurableSet {w | Q w} ∧
    ∀ (L : Finset Wire) (e : ι ≃ ↥L), Q (fun i => (e i).val) ↔ P L

lemma Recognized.and {P Q : Finset Wire → Prop} (h : Recognized P) (k : Recognized Q) :
    Recognized (fun L => P L ∧ Q L) := by
  intro ι _
  obtain ⟨A,hA,hA'⟩ := h ι
  obtain ⟨B,hB,hB'⟩ := k ι
  exact ⟨fun w => A w ∧ B w,hA.inter hB,fun L e => and_congr (hA' L e) (hB' L e)⟩

lemma Recognized.imp {P Q : Finset Wire → Prop} (h : Recognized P) (k : Recognized Q) :
    Recognized (fun L => P L → Q L) := by
  intro ι _
  obtain ⟨A,hA,hA'⟩ := h ι
  obtain ⟨B,hB,hB'⟩ := k ι
  refine ⟨fun w => ¬ A w ∨ B w,hA.compl.union hB,fun L e => ?_⟩
  dsimp
  rw [hA',hB',imp_iff_not_or]

/-- Finitely many allowed coordinates suffice on each subfamily admitting
coordinates over a specified field. -/
def Catalog (d : ℕ) (A B : Set ℝ) (L : Finset Wire) :=
  ∀ M ⊆ L, Written (pts d M) A → Written (pts d M) B

namespace Scene
variable {g : ℝ}

lemma Cloud.pos {μ : Law g} {d : ℕ} (h : Cloud d μ) : 0 < g := h.choose_spec.1
lemma Cloud.best {μ : Law g} {d : ℕ} (h : Cloud d μ) : Best μ h.choose := h.choose_spec.2.2.1.toBest
lemma Cloud.ext {μ : Law g} {d : ℕ} (h : Cloud d μ) : Extremal (Invar g) μ := h.best.ext
lemma Cloud.density {μ : Law g} {d : ℕ} (h : Cloud d μ) : 0 < density μ := h.best.pos

/-- Any test holding on the secured patches holds almost surely. -/
theorem inherit_patch {μ : Law g} {d : ℕ} (h : Cloud d μ) {P : Scene g → Prop}
    (hm : MeasurableSet {x | P x}) (m : ℕ)
    (hp : ∀ x, x.Fine → Fits d x → Secured d (x.patch (sq m)) → P x) :
    ∀ᵐ x ∂(μ : Measure (Scene g)), P x := by
  classical
  by_contra hP
  have hf : Frequent μ {x | P x}ᶜ := by
    refine ⟨hm.compl, ENNReal.toReal_pos ?_ (measure_ne_top _ _)⟩
    intro h0; exact hP (ae_iff.mpr h0)
  obtain ⟨δ,hδ,hs⟩ := floodLemma h hf m
  obtain ⟨n,hn,x,L,S,hx⟩ := hs 1
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by
    have : 0 < n := hn; positivity) hx.many))
  apply hx.shifts i hi
  apply hp _ (hx.fine.shift i)
  · intro j t ht
    rw [live_shift] at ht
    obtain ⟨a,b,hab⟩ := hx.fits j _ ht
    exact ⟨a,b,fun k => by simp only [vel,line_shift]; exact hab k⟩
  · refine (hx.pin.unshift i).sub ?_
    rw [patch_shift]
    exact image_mono _ (hx.patches i hi)

abbrev viewAt (n : ℕ) (x : Scene g) := x.win (4*n)

def WinLemma := ∀ {g : ℝ} (R : ℝ) {P : Finset Wire → Prop}, Recognized P →
    MeasurableSet {x : Scene g | x.Fine ∧ P (x.win R)} ∧
    ∀ m : ℕ, MeasurableSet {x : Scene g | x.Fine ∧ x.win R ⊆ x.patch (sq m)}

def ShapeLemma := ∀ {g : ℝ} {d : ℕ} {μ : Law g}, Cloud d μ →
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ᵐ x ∂(μ : Measure (Scene g)),
      ∀ᶠ n : ℕ in atTop, Shape (x.viewAt n) c C n

end Scene
end
end Four
