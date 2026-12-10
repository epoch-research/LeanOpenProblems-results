import Submission.DistanceSlice

/-! Intrinsic cardinality bounds for Euclidean configurations and spherical configurations, along
with dimension lifting and a conversion to the lower exponent of the minimum-distance function. -/

namespace Erdos1083.DimensionCap
open Filter
open scoped EuclideanGeometry RealInnerProductSpace
noncomputable section

/-- The standard uniform form `#X ≪_{d,ε} (s+1)^(d/2+ε)` for all Euclidean clouds. -/
def Euclidean (d : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧
  ∀ P : Finset (ℝ^d), (P.card:ℝ) ≤ C * ((distinctDistances P : ℝ) + 1)^((d : ℝ)/2+ε)

/-- The same bound for finite clouds on a sphere of intrinsic dimension `d` (unit-radius model). -/
def Spherical (d : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧
  ∀ P : Finset (ℝ^(d+1)), (∀ x ∈ P, ‖x‖ = 1) →
    (P.card:ℝ) ≤ C * ((distinctDistances P : ℝ) + 1)^((d : ℝ)/2+ε)

private def pad {j : ℕ} (x : ℝ^j) : ℝ^(j+1) := WithLp.toLp 2 (Fin.snoc x.ofLp 0)

private theorem pad_dist {j : ℕ} (x y : ℝ^j) : dist (pad x) (pad y) = dist x y := by
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_castSucc, pad, Fin.snoc_castSucc,
    Fin.snoc_last, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]

private theorem pad_norm {j : ℕ} (x : ℝ^j) : ‖pad x‖ = ‖x‖ := by
  have hz : pad (0 : ℝ^j) = 0 := by
    ext i
    exact Fin.lastCases (by simp [pad]) (fun i => by simp [pad]) i
  simpa only [hz, dist_zero_right] using pad_dist x 0

/-- Embed a finite cloud in any higher-dimensional Euclidean space. The final norm-preservation
condition is recorded precisely when it is needed for spherical data. -/
theorem raise_copy {j k : ℕ} (hle : j ≤ k) (P : Finset (ℝ^j)) :
    ∃ Q : Finset (ℝ^k), Q.card = P.card ∧ distinctDistances Q = distinctDistances P ∧
      ((∀ x ∈ P, ‖x‖ = 1) → ∀ y ∈ Q, ‖y‖ = 1) := by
  classical
  induction hle with
  | refl => exact ⟨P,rfl,rfl,id⟩
  | step h IH =>
    obtain ⟨Q,hc,hd,hu⟩ := IH
    obtain ⟨hc',_,hd'⟩ := DistanceSlice.map_palette Q pad 1 one_ne_zero
      (fun x _ y _ => by simpa only [one_mul] using pad_dist x y)
    refine ⟨_,hc'.trans hc,hd'.trans hd,?_⟩
    intro hs y hy
    have hy' : ∃ q ∈ Q, pad q = y := by simpa only [Finset.mem_image] using hy
    obtain ⟨q,hq,rfl⟩ := hy'
    exact (pad_norm _).trans (hu hs _ hq)

section Transport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- All codimension statements share one constant when dimensions of supporting flats vary: the
caller only needs the cardinality bound in the single dimension `k`. -/
theorem Euclidean.flat_bounds {k : ℕ} (h : Euclidean k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P Q : Finset E), Q ⊆ P → ∀ (a : E) (V : Submodule ℝ E),
      Module.finrank ℝ V ≤ k → (∀ x ∈ Q, x-a ∈ V) →
      (Q.card : ℝ) ≤ C * ((distinctDistances P : ℝ) + 1)^((k : ℝ)/2+ε) := by
  obtain ⟨C,hC,hu⟩ := h ε hε
  refine ⟨C,hC,?_⟩
  intro P Q hsub a V hd hflat
  obtain ⟨R,hc,hs⟩ := DistanceSlice.affine_copy Q a V hflat
  obtain ⟨T,hc',hs',_⟩ := raise_copy hd R
  have hb := hu T
  rw [hc',hc,hs',show distinctDistances R = distinctDistances Q from congrArg Finset.card hs] at hb
  refine hb.trans ?_
  have hd' : (distinctDistances Q:ℝ) ≤ distinctDistances P := by exact_mod_cast DistanceSlice.subset_palette hsub
  gcongr

/-- Uniform bound on any spherical slice admitting an ambient `(k+1)`-dimensional Euclidean
flat, including lower-dimensional, point and empty sections. -/
theorem Spherical.flat_bounds {k : ℕ} (h : Spherical k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P Q : Finset E), Q ⊆ P → ∀ (a p : E) (r : ℝ) (V : Submodule ℝ E),
      Module.finrank ℝ V ≤ k+1 → (∀ x ∈ Q, x-a ∈ V) → (∀ x ∈ Q, dist x p = r) →
      (Q.card:ℝ) ≤ C * ((distinctDistances P:ℝ)+1)^((k:ℝ)/2+ε) := by
  obtain ⟨C,hC,hu⟩ := h ε hε
  refine ⟨C,hC,?_⟩
  intro P Q hsub a p r V hd hflat hsph
  rcases DistanceSlice.sphere_copy Q p a r V hflat hsph with hs | ⟨R,hc,hs,hn⟩
  · have hbase : 1 ≤ (distinctDistances P:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) (distinctDistances P)]
    have := Real.one_le_rpow hbase (show 0 ≤ (k:ℝ)/2+ε by positivity)
    have hq : (Q.card:ℝ) ≤ 1 := by exact_mod_cast hs
    nlinarith
  · obtain ⟨T,hc',hs',hn'⟩ := raise_copy hd R
    have hb := hu T (hn' hn)
    rw [hc',hc,hs',hs] at hb
    refine hb.trans ?_
    have hd' : (distinctDistances Q:ℝ) ≤ distinctDistances P := by exact_mod_cast DistanceSlice.subset_palette hsub
    gcongr

/-- In the spherical directional model, if `x-⟪p,x⟫•p` lies in an `r`-space then `x`
lies on a spherical slice of intrinsic dimension at most `r`. No special coordinates needed. -/
theorem Spherical.tangent_bounds {k : ℕ} (h : Spherical k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P Q : Finset E), Q ⊆ P → (∀ x ∈ Q, ‖x‖ = 1) →
      ∀ (p : E) (V : Submodule ℝ E), Module.finrank ℝ V ≤ k →
      (∀ x ∈ Q, x-⟪p,x⟫ • p ∈ V) →
      (Q.card:ℝ) ≤ C * ((distinctDistances P:ℝ)+1)^((k:ℝ)/2+ε) := by
  obtain ⟨C,hC,hcap⟩ := Spherical.flat_bounds (E:=E) h hε
  refine ⟨C,hC,?_⟩
  intro P Q hsub hQ p V hdim hdir
  let W := V ⊔ ℝ ∙ p
  apply hcap P Q hsub 0 0 1 W
  · have hd := V.finrank_sup_add_finrank_inf_eq (ℝ ∙ p)
    have hl : Module.finrank ℝ (ℝ ∙ p) ≤ 1 := by
      by_cases hz : p = 0
      · rw [Submodule.span_singleton_eq_bot.mpr hz]; simp
      · simp [finrank_span_singleton hz]
    dsimp [W]; omega
  · intro x hx
    rw [sub_zero]
    exact Submodule.mem_sup.mpr ⟨x-⟪p,x⟫ • p, hdir x hx, ⟪p,x⟫ • p,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), sub_add_cancel ..⟩
  · intro x hx; simpa only [dist_zero_right] using hQ x hx

end Transport

/-- A finite initial segment of small clouds can always be absorbed into the implied constant. -/
theorem of_large_clouds {X : Type*} [MetricSpace X] (I : Finset X → Prop) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset X, I P → N ≤ P.card →
      (P.card:ℝ) ≤ ((distinctDistances P:ℝ)+1)^(a+ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset X, I P →
      (P.card:ℝ) ≤ C * ((distinctDistances P:ℝ)+1)^(a+ε) := by
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨max 1 N, le_max_left .., fun P hi => ?_⟩
  have hbase : 1 ≤ ((distinctDistances P:ℝ) + 1)^(a+ε) := by
    apply Real.one_le_rpow _ (by positivity)
    linarith [Nat.cast_nonneg (α:=ℝ) (distinctDistances P)]
  by_cases hn : N ≤ P.card
  · exact (hN P hi hn).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))
  · have hle : (P.card:ℝ) ≤ N := by exact_mod_cast le_of_not_ge hn
    exact (hle.trans (le_max_right 1 _)).trans (le_mul_of_one_le_right (by positivity) hbase)

/-- An induction giving the bound in cardinality form implies all the necessary fixed-slack
power *lower* bounds, with all changes of exponent and constants absorbed. -/
theorem eventual_lower_of_uniform {X : Type*} [MetricSpace X] {a : ℝ} (ha : 0 < a)
    (h : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset X,
      (P.card:ℝ) ≤ C*((distinctDistances P:ℝ)+1)^(a⁻¹+δ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ P : Finset X, P.card=n →
      (n:ℝ)^(a-ε) ≤ (distinctDistances P : ℝ) := by
  intro ε hε
  let b := max (a-ε) (a/2)
  have hb : 0 < b := lt_of_lt_of_le (by linarith : (0:ℝ)<a/2) (le_max_right ..)
  have hba : b<a := max_lt (by linarith) (by linarith)
  let q := (a⁻¹+b⁻¹)/2
  have hinv : a⁻¹ < b⁻¹ := (inv_lt_inv₀ ha hb).mpr hba
  have hq : a⁻¹<q := by dsimp [q]; linarith
  have hq' : q<b⁻¹ := by dsimp [q]; linarith
  have hqpos : 0 < q := (inv_pos.mpr ha).trans hq
  have hbq : b*q < 1 := by calc
    _ < b*b⁻¹ := mul_lt_mul_of_pos_left hq' hb
    _ = 1 := mul_inv_cancel₀ hb.ne'
  obtain ⟨C,hC,hcap⟩ := h (q-a⁻¹) (sub_pos.mpr hq)
  rw [show a⁻¹+(q-a⁻¹)=q by ring] at hcap
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^(1-b*q)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_gt_atTop (C*(2:ℝ)^q), eventually_ge_atTop (1:ℕ)] with n hn hn1 P hP
  have hn1' : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have hnpos : 0 < (n:ℝ) := by linarith
  have htarget : (n:ℝ)^b ≤ distinctDistances P := by
    by_contra! hbad
    have hnb := Real.one_le_rpow hn1' hb.le
    have hs : (distinctDistances P:ℝ)+1 ≤ 2*(n:ℝ)^b := by linarith
    have hu := hcap P
    rw [hP] at hu
    have hupper : (n:ℝ) ≤ C*(2:ℝ)^q*(n:ℝ)^(b*q) := calc
      _ ≤ C*((distinctDistances P:ℝ)+1)^q := hu
      _ ≤ C*(2*(n:ℝ)^b)^q := by gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_mul hnpos.le]; ring
    have hmul := mul_lt_mul_of_pos_right hn (Real.rpow_pos_of_pos hnpos (b*q))
    rw [← Real.rpow_add hnpos, sub_add_cancel, Real.rpow_one] at hmul
    exact (not_lt_of_ge hupper) hmul
  exact (Real.rpow_le_rpow_of_exponent_le hn1' (le_max_left ..)).trans htarget

theorem Euclidean.eventual_lower {d : ℕ} (hd : 0 < d) (h : Euclidean d) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ P : Finset (ℝ^d), P.card=n →
    (n:ℝ)^((2:ℝ)/(d:ℝ)-ε) ≤ distinctDistances P := by
  apply eventual_lower_of_uniform (by positivity)
  simpa only [Euclidean, inv_div] using h

/-- Joint strong induction starts at the planar and three-dimensional cases; intrinsic dimension
one is handled by the line and circle lemmas, not by a false exponent `2/1`. -/
theorem simultaneous (h2 : Euclidean 2 ∧ Spherical 2) (h3 : Euclidean 3 ∧ Spherical 3)
    (hstep : ∀ d : ℕ, 4 ≤ d → (∀ j : ℕ, 2 ≤ j → j < d → Euclidean j ∧ Spherical j) →
      Euclidean d ∧ Spherical d) : ∀ d : ℕ, 2 ≤ d → Euclidean d ∧ Spherical d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    by_cases hd2 : d=2
    · simpa only [hd2] using h2
    by_cases hd3 : d=3
    · simpa only [hd3] using h3
    exact hstep d (by omega) (fun j hj2 hjd => ih j hjd hj2)

end
end Erdos1083.DimensionCap
