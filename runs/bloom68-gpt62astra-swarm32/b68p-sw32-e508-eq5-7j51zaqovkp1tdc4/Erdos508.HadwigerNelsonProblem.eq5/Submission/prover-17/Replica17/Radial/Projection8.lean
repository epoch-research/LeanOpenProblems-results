import Submission.Replica17.Radial.Radial1API

/-! # Detecting continuity of an isometric plane orbit on two lines -/

namespace Motion8

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- For an additive representation by isometries, varying two summands costs at most
    the sum of the two distances measured on the orbit of the original vector. -/
theorem orbit_dist_add_le (T : ℂ → H ≃ₗᵢ[ℝ] H)
    (hadd : ∀ (a b : ℂ) (v : H), T (a + b) v = T a (T b v))
    (w : H) (a b a' b' : ℂ) :
    dist (T (a + b) w) (T (a' + b') w) ≤
      dist (T a w) (T a' w) + dist (T b w) (T b' w) := by
  calc
    _ ≤ dist (T (a + b) w) (T (a' + b) w) + dist (T (a' + b) w) (T (a' + b') w) :=
      dist_triangle _ _ _
    _ = _ := by
      congr 1
      · simp only [add_comm a b, add_comm a' b, hadd, LinearIsometryEquiv.dist_map]
      · simp only [hadd, LinearIsometryEquiv.dist_map]

/-- Continuous parametrized orbits of `w` can be added in the plane parameter, with no
    continuity assumption on the representation or on its orbits at other vectors. -/
theorem continuous_orbit_add (T : ℂ → H ≃ₗᵢ[ℝ] H)
    (hadd : ∀ (a b : ℂ) (v : H), T (a + b) v = T a (T b v))
    (w : H) {X : Type*} [TopologicalSpace X] {f g : X → ℂ}
    (hf : Continuous fun p => T (f p) w) (hg : Continuous fun p => T (g p) w) :
    Continuous fun p => T (f p + g p) w := by
  refine Metric.continuous_iff'.2 fun p ε hε => ?_
  filter_upwards [Metric.continuous_iff'.1 hf p (ε / 2) (half_pos hε),
    Metric.continuous_iff'.1 hg p (ε / 2) (half_pos hε)] with q h₁ h₂
  apply lt_of_le_of_lt (orbit_dist_add_le T hadd w (f q) (g q) (f p) (g p))
  simpa only [add_halves] using add_lt_add h₁ h₂

/-- Continuity of the orbit of `w` along two lines of distinct real slopes implies
    continuity on the whole plane. In particular this holds in any real Hilbert space. -/
theorem continuous_orbit_of_two_lines (T : ℂ → H ≃ₗᵢ[ℝ] H)
    (hadd : ∀ (a b : ℂ) (v : H), T (a + b) v = T a (T b v))
    (w : H) (m n : ℝ) (hmn : m ≠ n)
    (hm : Continuous fun t : ℝ => T ((t : ℂ) * (1 + (m : ℂ) * Complex.I)) w)
    (hn : Continuous fun t : ℝ => T ((t : ℂ) * (1 + (n : ℂ) * Complex.I)) w) :
    Continuous fun z : ℂ => T z w := by
  let x : ℂ → ℝ := fun z => (z.im - n * z.re) / (m - n)
  let y : ℂ → ℝ := fun z => z.re - x z
  have hx : Continuous x :=
    (Complex.continuous_im.sub (continuous_const.mul Complex.continuous_re)).div_const _
  have hy : Continuous y := Complex.continuous_re.sub hx
  have decomp (z : ℂ) : (x z : ℂ) * (1 + (m : ℂ) * Complex.I) +
      (y z : ℂ) * (1 + (n : ℂ) * Complex.I) = z := by
    apply Complex.ext
    · simp [y]
    · simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.one_im, Complex.I_im,
        mul_one, zero_add, y, x]
      field_simp [sub_ne_zero.mpr hmn]
      ring
  simpa only [decomp] using continuous_orbit_add T hadd w
    (f := fun z => (x z : ℂ) * (1 + (m : ℂ) * Complex.I))
    (g := fun z => (y z : ℂ) * (1 + (n : ℂ) * Complex.I)) (hm.comp hx) (hn.comp hy)

end Motion8

namespace Motion8

/-- An orthogonal sequence of constant norm must vanish at zero if each term's
inner product with a fixed vector is its squared norm. -/
theorem orthogonal_seq_zero_of_inner_eq_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : ℕ → H) (v : H) (horth : Pairwise fun m n => inner ℝ (x m) (x n) = 0)
    (hv : ∀ n, inner ℝ v (x n) = ‖x n‖ ^ 2) (hnorm : ∀ n, ‖x n‖ = ‖x 0‖) :
    x 0 = 0 := by
  have energy (n : ℕ) : ‖v - ∑ i ∈ Finset.range n, x i‖ ^ 2 =
      ‖v‖ ^ 2 - (n : ℝ) * ‖x 0‖ ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hperp : inner ℝ (∑ i ∈ Finset.range n, x i) (x n) = 0 := by
        rw [sum_inner]
        exact Finset.sum_eq_zero fun i hi => horth (Finset.mem_range.mp hi).ne
      rw [Finset.sum_range_succ, ← sub_sub, norm_sub_sq_real, inner_sub_left, hperp,
        hv, hnorm n, ih, Nat.cast_succ]
      ring
  by_contra hx
  obtain ⟨n, hn⟩ := exists_lt_nsmul (sq_pos_of_pos (norm_pos_iff.mpr hx)) (‖v‖ ^ 2)
  have hneg := sub_neg.mpr hn
  rw [nsmul_eq_mul, ← energy n] at hneg
  exact (sq_nonneg _).not_gt hneg

end Motion8

/-! # Continuous and singular vectors of an isometric plane representation

Ordinary line-continuity has no component in a rotation-fixed plane-singular vector. -/

noncomputable section
open Filter Topology

namespace Motion8
variable {D H : Type*} [TopologicalSpace D] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous vectors for an arbitrary family of linear isometries. -/
def contSub (T : D → H ≃ₗᵢ[ℝ] H) : Submodule ℝ H where
  carrier := {v | Continuous fun d => T d v}
  zero_mem' := by simpa using (continuous_const : Continuous fun _ : D => (0 : H))
  add_mem' := by
    intro u v hu hv
    change Continuous fun d => T d (u+v)
    simp only [map_add]
    exact continuous_add.comp (Continuous.prodMk hu hv)
  smul_mem' := by
    intro a u hu
    simp only [Set.mem_ofPred_eq, map_smul] at *
    exact hu.const_smul a

@[simp] theorem mem_contSub (T : D → H ≃ₗᵢ[ℝ] H) (v : H) :
    v ∈ contSub T ↔ Continuous fun d => T d v := Iff.rfl

theorem isClosed_contSub (T : D → H ≃ₗᵢ[ℝ] H) : IsClosed (contSub T : Set H) := by
  let F : D → H → H := fun i x => T i x
  have hF : Equicontinuous F := (LipschitzWith.uniformEquicontinuous F 1
    (fun d => (T d).isometry.lipschitz)).equicontinuous
  have heq : (contSub T : Set H) = ⋂ i : D, {x : H | Tendsto (fun d => F d x) (𝓝 i) (𝓝 (F i x))} := by
    ext x
    simp only [SetLike.mem_coe, mem_contSub, Set.mem_iInter, Set.mem_ofPred_eq]
    exact continuous_iff_continuousAt
  rw [heq]
  exact isClosed_iInter fun i => hF.isClosed_setOfPred_tendsto (T i).continuous

instance [CompleteSpace H] (T : D → H ≃ₗᵢ[ℝ] H) : CompleteSpace (contSub T) :=
  (isClosed_contSub T).completeSpace_coe

theorem decompose (T : D → H ≃ₗᵢ[ℝ] H) [CompleteSpace H] (v : H) :
    ∃ c s, v = c + s ∧ Continuous (fun d => T d c) ∧
      ∀ w, Continuous (fun d => T d w) → inner ℝ s w = 0 := by
  let K := contSub T
  exact ⟨K.starProjection v, v - K.starProjection v, by abel,
    K.starProjection_apply_mem v, fun w hw => Submodule.starProjection_inner_eq_zero v w hw⟩

/-- Transport of orthogonal projection under a linear isometry preserving subspace membership. -/
theorem starProjection_iso (K L : Submodule ℝ H) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    (R : H ≃ₗᵢ[ℝ] H) (h : ∀ w, w ∈ K ↔ R w ∈ L) (v : H) :
    L.starProjection (R v) = R (K.starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((h _).mp (K.starProjection_apply_mem _)) ?_
  intro w hw
  obtain ⟨w, rfl⟩ := R.surjective w
  rw [← map_sub, R.inner_map_map]
  exact Submodule.starProjection_inner_eq_zero _ _ ((h w).mpr hw)

variable (T : ℂ → H ≃ₗᵢ[ℝ] H)
variable (hadd : ∀ (a b : ℂ) (v : H), T (a + b) v = T a (T b v))

include hadd in
/-- All translations commute with the projection onto the vectors continuous on a parametrized family. -/
theorem proj_translate [CompleteSpace H] (f : D → ℂ) (x : ℂ) (v : H) :
    (contSub (fun d => T (f d))).starProjection (T x v) =
      T x ((contSub (fun d => T (f d))).starProjection v) := by
  apply starProjection_iso
  intro w
  simp only [mem_contSub]
  have comm (d : D) (u : H) : T (f d) (T x u) = T x (T (f d) u) := by
    rw [← hadd, add_comm, hadd]
  simp_rw [comm]
  exact ⟨fun h => (T x).continuous.comp h,
    fun h => by simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      (T x).symm.continuous.comp h⟩

/-- A rotation intertwining the plane representation preserves the continuous subspace. -/
theorem proj_rotate [CompleteSpace H] (R : Circle → H ≃ₗᵢ[ℝ] H)
    (hRT : ∀ a x w, R a (T x w) = T ((a : ℂ) * x) (R a w)) (a : Circle) (v : H) :
    (contSub T).starProjection (R a v) = R a ((contSub T).starProjection v) := by
  apply starProjection_iso
  intro w
  simp only [mem_contSub]
  constructor
  · intro h
    have hc := (R a).continuous.comp (h.comp (continuous_const.mul continuous_id :
        Continuous fun z : ℂ => (a : ℂ)⁻¹ * z))
    refine hc.congr fun z => ?_
    simp [Function.comp_def, hRT]
  · intro h
    have hc := (R a).symm.continuous.comp (h.comp (continuous_const.mul continuous_id :
        Continuous fun z : ℂ => (a : ℂ) * z))
    refine hc.congr fun z => ?_
    change (R a).symm (T ((a:ℂ)*z) (R a w)) = T z w
    rw [← hRT, LinearIsometryEquiv.symm_apply_apply]


/-- The subspace of vectors continuous along the oriented real line generated by `d`. -/
abbrev lineSub (d : ℂ) := contSub fun t : ℝ => T ((t : ℂ) * d)

/-- Orthogonal projections onto line-continuous spaces are intertwined by rotations. -/
theorem proj_line_rotate [CompleteSpace H] (R : Circle → H ≃ₗᵢ[ℝ] H)
    (hRT : ∀ a x w, R a (T x w) = T ((a : ℂ) * x) (R a w))
    (a : Circle) {r : ℝ} (hr : r ≠ 0) (v : H) :
    (lineSub T ((r:ℂ)*a)).starProjection (R a v) =
      R a ((contSub (fun t : ℝ => T (t:ℂ))).starProjection v) := by
  apply starProjection_iso
  intro w
  simp only [lineSub, mem_contSub]
  constructor
  · intro h
    refine ((R a).continuous.comp (h.comp (continuous_id.mul continuous_const :
      Continuous fun t:ℝ => t*r))).congr fun t => ?_
    change R a (T ((↑(t*r)):ℂ) w) = _
    rw [hRT, Complex.ofReal_mul]
    congr 2
    ring
  · intro h
    refine ((R a).symm.continuous.comp (h.comp (continuous_id.div_const r))).congr fun t => ?_
    change (R a).symm (T ((↑(t/r):ℂ)*((r:ℂ)*a)) (R a w)) = T (t:ℂ) w
    rw [show (↑(t/r):ℂ)*((r:ℂ)*a) = (a:ℂ)*(t:ℂ) by
      rw [Complex.ofReal_div]; have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr
      field_simp [hr'], ← hRT, LinearIsometryEquiv.symm_apply_apply]

/-- Norm of a projected exactly rotation-fixed vector on any line away from the origin. -/
theorem norm_line_proj_eq [CompleteSpace H] (R : Circle → H ≃ₗᵢ[ℝ] H)
    (hRT : ∀ a x w, R a (T x w) = T ((a : ℂ) * x) (R a w))
    (v:H) (hvR : ∀a, R a v = v) {d : ℂ} (hd : d ≠ 0) :
    ‖(lineSub T d).starProjection v‖ = ‖(contSub (fun t : ℝ => T (t:ℂ))).starProjection v‖ := by
  let a : Circle := ⟨d / (‖d‖:ℂ), by
    change d / (‖d‖:ℂ) ∈ Metric.sphere (0:ℂ) 1
    simp [norm_ne_zero_iff.mpr hd]⟩
  have ha : (‖d‖:ℂ) * a = d := by
    change (‖d‖:ℂ)*(d/(‖d‖:ℂ))=d
    have hn : (‖d‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hd
    field_simp
  have h := proj_line_rotate T R hRT a (norm_ne_zero_iff.mpr hd) v
  simpa only [ha, hvR, LinearIsometryEquiv.norm_map] using congrArg (‖·‖) h

/-- A rotationally fixed singular plane-vector is singular on the real axis. -/
theorem singular_line [CompleteSpace H] (hadd : ∀ (a b : ℂ) (v : H), T (a + b) v = T a (T b v))
    (R : Circle → H ≃ₗᵢ[ℝ] H) (hRT : ∀ a x w, R a (T x w) = T ((a : ℂ) * x) (R a w))
    (v:H) (hvR : ∀a, R a v = v) (hv : v ∈ (contSub T)ᗮ) :
    v ∈ (contSub (fun t : ℝ => T (t:ℂ)))ᗮ := by
  let d : ℕ → ℂ := fun n => 1 + (n : ℂ) * Complex.I
  let P (n : ℕ) := (lineSub T (d n)).starProjection
  let x : ℕ → H := fun n => P n v
  have hx (n:ℕ) : x n ∈ lineSub T (d n) := Submodule.starProjection_apply_mem _ _
  have hp (m n:ℕ) : P m (x n) ∈ lineSub T (d n) := by
    refine (((P m).continuous).comp (mem_contSub _ _ |>.mp (hx n))).congr fun t => ?_
    exact proj_translate T hadd (fun t:ℝ => (t:ℂ)*d m) ((t:ℂ)*d n) (x n)
  have horth : Pairwise fun m n => inner ℝ (x m) (x n) = 0 := by
    intro m n hmn
    rw [show inner ℝ (x m) (x n) = inner ℝ v (P m (x n)) from
      (lineSub T (d m)).inner_starProjection_left_eq_right _ _]
    apply (Submodule.mem_orthogonal' _ _).mp hv
    apply continuous_orbit_of_two_lines T hadd (P m (x n)) (m:ℝ) (n:ℝ) (by exact_mod_cast hmn)
    · simpa only [← Nat.cast_ofNat, Complex.ofReal_natCast] using
        (mem_contSub _ _ |>.mp ((lineSub T (d m)).starProjection_apply_mem (x n)))
    · simpa only [Complex.ofReal_natCast] using (mem_contSub _ _ |>.mp (hp m n))
  have hvinner (n:ℕ) : inner ℝ v (x n) = ‖x n‖^2 := by
    have h := Submodule.starProjection_inner_eq_zero v (x n) (hx n)
    change inner ℝ (v - x n) (x n) = 0 at h
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at h
    exact sub_eq_zero.mp h
  have hnorm (n:ℕ) : ‖x n‖ = ‖(contSub (fun t:ℝ => T (t:ℂ))).starProjection v‖ := by
    apply norm_line_proj_eq T R hRT v hvR
    intro heq
    have : (1:ℝ) = 0 := by simpa [d] using congrArg Complex.re heq
    exact one_ne_zero this
  have hx0 := orthogonal_seq_zero_of_inner_eq_norm_sq x v horth hvinner
    (fun n => (hnorm n).trans (hnorm 0).symm)
  apply (Submodule.starProjection_apply_eq_zero_iff _).mp
  apply norm_eq_zero.mp
  rw [← hnorm 0, hx0, norm_zero]


section Rep
variable {G : Type*} [AddGroup G]

/-- A unitary-mode action with unbundled inverse automatically gives linear isometric equivalences. -/
def repIso (π : Radial1.Rep G H) (g : G) : H ≃ₗᵢ[ℝ] H :=
  LinearIsometryEquiv.ofSurjective (π.op g) (fun w => ⟨π.op (-g) w, by
    rw [← π.add_op, add_neg_cancel, π.zero_op]⟩)

@[simp] theorem repIso_apply (π : Radial1.Rep G H) (g : G) (w : H) :
    repIso π g w = π.op g w := rfl

/-- Decompose any vector in any complete real isometric representation. -/
theorem rep_decompose [TopologicalSpace G] [CompleteSpace H] (π : Radial1.Rep G H) (v : H) :
    ∃ c s, v = c + s ∧ Continuous (fun d => π.op d c) ∧
      ∀ w, Continuous (fun d => π.op d w) → inner ℝ s w = 0 :=
  decompose (repIso π) v

/-- Restriction to the horizontal real line. -/
def realRep (π : Radial1.Rep ℂ H) : Radial1.Rep ℝ H where
  op t := π.op (t:ℂ)
  zero_op w := by simp only [Complex.ofReal_zero, π.zero_op]
  add_op a b w := by simp only [Complex.ofReal_add, π.add_op]

/-- Coefficients built from a rotation-fixed vector depend only on the complex norm. -/
theorem radial_coeff (π : Radial1.Rep ℂ H) (R : Circle → H ≃ₗᵢ[ℝ] H)
    (hRT : ∀ a x w, R a (π.op x w) = π.op ((a:ℂ)*x) (R a w))
    (s:H) (hsR : ∀ a, R a s = s) (z:ℂ) :
    inner ℝ (π.op z s) s = inner ℝ (π.op (‖z‖:ℂ) s) s := by
  obtain rfl | hz := eq_or_ne z 0
  · simp
  let a : Circle := ⟨z / (‖z‖:ℂ), by
    change z / (‖z‖:ℂ) ∈ Metric.sphere (0:ℂ) 1
    simp [norm_ne_zero_iff.mpr hz]⟩
  have ha : (a:ℂ) * (‖z‖:ℂ) = z := by
    change (z/(‖z‖:ℂ))*(‖z‖:ℂ)=z
    have hn : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    field_simp
  simpa only [hRT, hsR, ha] using (R a).inner_map_map (π.op (‖z‖:ℂ) s) s

/-- Gram formula for the component with a rotation-fixed base vector. -/
theorem radial_gram (π : Radial1.Rep ℂ H) (R : Circle → H ≃ₗᵢ[ℝ] H)
    (hRT : ∀ a x w, R a (π.op x w) = π.op ((a:ℂ)*x) (R a w))
    (s:H) (hsR : ∀ a, R a s = s) (x y:ℂ) :
    inner ℝ (π.op x s) (π.op y s) = inner ℝ (π.op (‖x-y‖:ℂ) s) s := by
  have h := (π.op y).inner_map_map (π.op (x-y) s) s
  rw [← π.add_op, add_sub_cancel] at h
  exact h.trans (radial_coeff π R hRT s hsR (x-y))

/-- Continuous+singular radial splitting with the singular part *line* singular. -/
theorem plane_split [CompleteSpace H] (π : Radial1.Rep ℂ H) (R : Circle → H ≃ₗᵢ[ℝ] H)
    (hRT : ∀ a x w, R a (π.op x w) = π.op ((a:ℂ)*x) (R a w))
    (v:H) (hvR : ∀ a, R a v = v) :
    ∃ c s, v = c + s ∧ Continuous (fun z => π.op z c) ∧
      (∀ a, R a s = s) ∧
      (∀ w, Continuous (fun t:ℝ => π.op (t:ℂ) w) → inner ℝ s w = 0) ∧
      ∀ z, inner ℝ (π.op z v) v = inner ℝ (π.op z c) c + inner ℝ (π.op z s) s := by
  let K := contSub (repIso π)
  let c := K.starProjection v
  let s := v - c
  have hc : c ∈ K := K.starProjection_apply_mem v
  have hs : s ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hRc (a) : R a c = c := by
    exact (proj_rotate (repIso π) R hRT a v).symm.trans (congrArg K.starProjection (hvR a))
  have hRs (a) : R a s = s := by simp only [s, map_sub, hvR, hRc]
  refine ⟨c,s,by dsimp only [s]; abel, hc, hRs,(Submodule.mem_orthogonal' _ _).mp
    (singular_line (repIso π) π.add_op R hRT s hRs hs), ?_⟩
  intro z
  have hcz : π.op z c ∈ K := by
    change Continuous fun x => π.op x (π.op z c)
    simp_rw [← π.add_op]
    exact ((mem_contSub _ _).mp hc).comp (continuous_id.add_const _)
  have hsz : π.op z s ∈ Kᗮ := by
    apply (Submodule.starProjection_apply_eq_zero_iff _).mp
    have h := proj_translate (repIso π) π.add_op (fun z:ℂ => z) z s
    change K.starProjection (π.op z s) = π.op z (K.starProjection s) at h
    rw [h, (Submodule.starProjection_apply_eq_zero_iff _).mpr hs, map_zero]
  have hv : v = c + s := by dsimp only [s]; abel
  calc
    _ = inner ℝ (π.op z (c+s)) (c+s) := by rw [← hv]
    _ = _ := by simp only [map_add, inner_add_right, inner_add_left,
                      (Submodule.mem_orthogonal _ _).mp hs _ hcz,
                      (Submodule.mem_orthogonal' _ _).mp hsz _ hc, add_zero, zero_add]

end Rep
end Motion8
