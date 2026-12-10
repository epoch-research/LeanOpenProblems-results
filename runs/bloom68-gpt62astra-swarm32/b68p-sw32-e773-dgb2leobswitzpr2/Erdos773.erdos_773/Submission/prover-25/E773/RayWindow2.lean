import Submission.E773.Ensemble

/-! # Intersecting a dense ray with a local list of old intercepts

The scalar window is selected before using the list, which need only be valid on
one physical interval at a time. The final density loss is `2 * B * H` and the
comparison error is independent of the stride `u`. No recurrence is used here.
-/

namespace E773.Zoom2

private theorem large_cover_part {ι κ : Type*} {S : Finset ι} {C : Finset κ} {part : κ → Finset ι}
    (hS : S.Nonempty) (hcov : ∀ i ∈ S, ∃ c ∈ C, i ∈ part c) :
    ∃ c ∈ C, S.card ≤ C.card * (part c).card := by
  classical
  obtain ⟨i, hi⟩ := hS
  obtain ⟨c, hc, -⟩ := hcov i hi
  obtain ⟨m, hm, hmax⟩ := C.exists_max_image (fun z => (part z).card) ⟨c, hc⟩
  have hsub : S ⊆ C.biUnion part := fun i hi => Finset.mem_biUnion.mpr (hcov i hi)
  exact ⟨m, hm, (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul C part _ hmax)⟩

private theorem nonempty_of_density {ι : Type*} {S : Finset ι} {J K : ℕ}
    (hJ : 0 < J) (hd : J ≤ K * S.card) : S.Nonempty := by
  apply Finset.card_pos.mp
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at hd
  omega

/-- Some closed scalar window of span `J` retains density at least `1/(2B)`.
The intersection in the conclusion is the *whole* scalar slice, including its endpoints. -/
theorem dense_scalar_window {M B J : ℕ} {E : Finset ℤ} (hE : E ⊆ pos M) (hd : M ≤ B * E.card)
    (hJ : 0 < J) (hJM : J ≤ M) :
    ∃ s : ℤ, J ≤ (2 * B) * (E ∩ Finset.Icc s (s + (J : ℤ))).card := by
  let part := fun i : ℕ => E ∩ Finset.Icc ((i * J : ℕ) : ℤ) (((i * J : ℕ) : ℤ) + (J : ℤ))
  have hcov : ∀ e ∈ E, ∃ i ∈ Finset.range (M / J + 1), e ∈ part i := by
    intro e he
    obtain ⟨he₁, heM⟩ := Finset.mem_Icc.mp (hE he)
    have hcast : (e.toNat : ℤ) = e := Int.toNat_of_nonneg (by omega)
    have hi := Nat.div_le_div_right (c := J) (Int.toNat_le.mpr heM)
    refine ⟨e.toNat / J, Finset.mem_range.mpr (by omega), Finset.mem_inter.mpr ⟨he, ?_⟩⟩
    have hl := Nat.div_mul_le_self e.toNat J
    have hr : e.toNat < (e.toNat / J + 1) * J := (Nat.div_lt_iff_lt_mul hJ).mp (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hr
    apply Finset.mem_Icc.mpr
    constructor
    · exact (show (((e.toNat / J) * J : ℕ) : ℤ) ≤ (e.toNat : ℤ) by exact_mod_cast hl).trans_eq hcast
    · exact hcast.symm.le.trans (by exact_mod_cast hr.le)
  have hM := hJ.trans_le hJM
  obtain ⟨i, -, hbig⟩ := large_cover_part (nonempty_of_density hM hd) hcov
  rw [Finset.card_range] at hbig
  refine ⟨((i * J : ℕ) : ℤ), ?_⟩
  change J ≤ (2 * B) * (part i).card
  have hpad : (M / J + 1) * J ≤ 2 * M := by
    rw [Nat.add_mul, Nat.one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self M J) hJM
  apply Nat.le_of_mul_le_mul_left (c := M) _ hM
  calc
    M * J ≤ (B * E.card) * J := Nat.mul_le_mul_right J hd
    _ ≤ (B * ((M / J + 1) * (part i).card)) * J := by gcongr
    _ = ((M / J + 1) * J) * (B * (part i).card) := by ac_rfl
    _ ≤ (2 * M) * (B * (part i).card) := Nat.mul_le_mul_right _ hpad
    _ = M * ((2 * B) * (part i).card) := by ac_rfl

/-- Multiplication by the stride sends a scalar `J`-window into a physical `L`-window.
In particular use `huJ := Nat.mul_div_le L u` for the floor `J = L/u`. -/
theorem time_mem_stride_window {u J L : ℕ} {s e : ℤ} (huJ : u * J ≤ L)
    (he : e ∈ Finset.Icc s (s + (J : ℤ))) :
    (u : ℤ) * s ≤ (u : ℤ) * e ∧ (u : ℤ) * e ≤ (u : ℤ) * s + (L : ℤ) := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp he
  refine ⟨mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg u), ?_⟩
  calc
    (u : ℤ) * e ≤ (u : ℤ) * (s + (J : ℤ)) := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg u)
    _ = (u : ℤ) * s + (u : ℤ) * (J : ℤ) := mul_add ..
    _ ≤ (u : ℤ) * s + (L : ℤ) := add_le_add_right (by exact_mod_cast huJ) _

/-- A list valid on each physical interval. The list may depend on its left endpoint `t`;
it covers every index of `E` whose physical time is in the interval. -/
def WindowList {κ : Type*} (L u H : ℕ) (E : Finset ℤ) (fits : ℤ → κ → Prop) : Prop :=
  ∀ t : ℤ, ∃ C : Finset κ, C.card ≤ H ∧ ∀ e ∈ E,
    t ≤ (u : ℤ) * e ∧ (u : ℤ) * e ≤ t + (L : ℤ) → ∃ c ∈ C, fits e c

/-- One common center on a dense subset of a *single* local window. No metric, and no
uniformity of branch choices across different windows, is needed for this counting step. -/
theorem dense_window_center {κ : Type*} {M B J L u H : ℕ} {E : Finset ℤ} {fits : ℤ → κ → Prop}
    (hE : E ⊆ pos M) (hd : M ≤ B * E.card) (hJ : 0 < J) (hJM : J ≤ M) (huJ : u * J ≤ L)
    (listCover : WindowList L u H E fits) :
    ∃ (s : ℤ) (F : Finset ℤ) (c : κ), F ⊆ E ∧ F ⊆ Finset.Icc s (s + (J : ℤ)) ∧
      J ≤ (2 * B * H) * F.card ∧ (∀ e ∈ F, fits e c) := by
  classical
  obtain ⟨s, hs⟩ := dense_scalar_window hE hd hJ hJM
  let S := E ∩ Finset.Icc s (s + (J : ℤ))
  change J ≤ (2 * B) * S.card at hs
  obtain ⟨C, hC, hcov⟩ := listCover ((u : ℤ) * s)
  let part := fun c => S.filter fun e => fits e c
  have hparts : ∀ e ∈ S, ∃ c ∈ C, e ∈ part c := by
    intro e he
    obtain ⟨heE, heI⟩ := Finset.mem_inter.mp he
    obtain ⟨c, hc, hfit⟩ := hcov e heE (time_mem_stride_window huJ heI)
    exact ⟨c, hc, Finset.mem_filter.mpr ⟨he, hfit⟩⟩
  obtain ⟨c, -, hlarge⟩ := large_cover_part (nonempty_of_density hJ hs) hparts
  have hsub : part c ⊆ S := Finset.filter_subset ..
  refine ⟨s, part c, c, hsub.trans Finset.inter_subset_left, hsub.trans Finset.inter_subset_right,
    ?_, fun _ he => (Finset.mem_filter.mp he).2⟩
  calc
    J ≤ (2 * B) * S.card := hs
    _ ≤ (2 * B) * (C.card * (part c).card) := Nat.mul_le_mul_left _ hlarge
    _ ≤ (2 * B) * (H * (part c).card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC)
    _ = _ := (Nat.mul_assoc ..).symm

/-- Eliminate a single observation from the two affine fits. The combined intercept is
`q • c - a • b` (old intercept first); the factor `u` acts on the slope only. -/
theorem compare_ray_lines {a q u : ℕ} {e : ℤ} {x θ β b c : T} {δ η : ℝ}
    (hnew : ‖(q : ℤ) • x - e • β - b‖ ≤ δ)
    (hold : ‖(a : ℤ) • x - ((u : ℤ) * e) • θ - c‖ ≤ η) :
    ‖e • ((a : ℤ) • β - ((q : ℤ) * (u : ℤ)) • θ) - ((q : ℤ) • c - (a : ℤ) • b)‖ ≤
      (a : ℝ) * δ + (q : ℝ) * η := by
  let o := (a : ℤ) • x - ((u : ℤ) * e) • θ - c
  let n := (q : ℤ) • x - e • β - b
  have hid : e • ((a : ℤ) • β - ((q : ℤ) * (u : ℤ)) • θ) - ((q : ℤ) • c - (a : ℤ) • b) =
      (q : ℤ) • o - (a : ℤ) • n := by
    dsimp [o, n]
    simp only [smul_sub, smul_smul, mul_comm, mul_left_comm]
    abel
  have scale (k : ℕ) (y : T) : ‖(k : ℤ) • y‖ ≤ (k : ℝ) * ‖y‖ := by
    simpa only [Nat.cast_smul_eq_nsmul] using (norm_nsmul_le (a := y) (n := k))
  rw [hid]
  calc
    ‖(q : ℤ) • o - (a : ℤ) • n‖ ≤ ‖(q : ℤ) • o‖ + ‖(a : ℤ) • n‖ := norm_sub_le ..
    _ ≤ (q : ℝ) * ‖o‖ + (a : ℝ) * ‖n‖ := add_le_add (scale q o) (scale a n)
    _ ≤ (q : ℝ) * η + (a : ℝ) * δ := add_le_add (mul_le_mul_of_nonneg_left hold (Nat.cast_nonneg q))
      (mul_le_mul_of_nonneg_left hnew (Nat.cast_nonneg a))
    _ = _ := add_comm ..

/-- Data from intersecting a ray with one old strip. The last two fields are the old fit
and the residual on indices required by a finite recurrence theorem. -/
def CommonWindow (L J K u a q : ℕ) (θ β b : T) (η δ : ℝ) (E : Finset ℤ) (x : ℤ → T) : Prop :=
  ∃ (s : ℤ) (F : Finset ℤ) (c : T), F ⊆ E ∧ F ⊆ Finset.Icc s (s + (J : ℤ)) ∧
    J ≤ K * F.card ∧ (∀ e ∈ F, (u : ℤ) * s ≤ (u : ℤ) * e ∧ (u : ℤ) * e ≤ (u : ℤ) * s + (L : ℤ)) ∧
    (∀ e ∈ F, ‖(a : ℤ) • x e - ((u : ℤ) * e) • θ - c‖ ≤ η) ∧
    ∀ e ∈ F, ‖e • ((a : ℤ) • β - ((q : ℤ) * (u : ℤ)) • θ) - ((q : ℤ) • c - (a : ℤ) • b)‖ ≤
      (a : ℝ) * δ + (q : ℝ) * η

/-- Intersect the new ray with the old list. Neither a common center nor any local density
estimate is an input. The original scalar set is not required to hit every window. -/
theorem ray_list_intersection {M B J L u H a q : ℕ} {E : Finset ℤ} {x : ℤ → T} {θ β b : T}
    {δ η : ℝ} (hE : E ⊆ pos M) (hd : M ≤ B * E.card) (hJ : 0 < J) (hJM : J ≤ M)
    (huJ : u * J ≤ L) (hnew : ∀ e ∈ E, ‖(q : ℤ) • x e - e • β - b‖ ≤ δ)
    (listCover : WindowList L u H E fun e c => ‖(a : ℤ) • x e - ((u : ℤ) * e) • θ - c‖ ≤ η) :
    CommonWindow L J (2 * B * H) u a q θ β b η δ E x := by
  obtain ⟨s, F, c, hFE, hFI, hF, hold⟩ := dense_window_center hE hd hJ hJM huJ listCover
  exact ⟨s, F, c, hFE, hFI, hF, fun _ he => time_mem_stride_window huJ (hFI he), hold,
    fun e he => compare_ray_lines (hnew e (hFE he)) (hold e he)⟩

/-- Plane-list form of the old-cloud input, with centers that are actual points of the
slice. `Piece.listCover_cloud` supplies this at `D = 1`, without a covering assumption
on any preselected sequence of ray labels. -/
def PlaneListCover (L H a : ℕ) (θ : T) (η : ℝ) (A : Finset Plane) : Prop :=
  ∀ (Y : Finset Plane), Y ⊆ A → ∀ t : ℤ, (∀ z ∈ Y, t ≤ z.1 ∧ z.1 ≤ t + (L : ℤ)) →
    ∃ C ⊆ Y, C.card ≤ H ∧ ∀ z ∈ Y, ∃ w ∈ C,
      ‖((a : ℤ) • z.2 - z.1 • θ) - ((a : ℤ) • w.2 - w.1 • θ)‖ ≤ η

/-- Apply a plane list to the physical slice and take its image in residual coordinates. -/
theorem windowList_of_planeListCover {L u H a : ℕ} {θ : T} {η : ℝ} {A : Finset Plane}
    {E : Finset ℤ} {x : ℤ → T} (listCover : PlaneListCover L H a θ η A)
    (hx : ∀ e ∈ E, ((u : ℤ) * e, x e) ∈ A) :
    WindowList L u H E fun e c => ‖(a : ℤ) • x e - ((u : ℤ) * e) • θ - c‖ ≤ η := by
  classical
  intro t
  let Y := A.filter fun z => t ≤ z.1 ∧ z.1 ≤ t + (L : ℤ)
  let r := fun z : Plane => (a : ℤ) • z.2 - z.1 • θ
  obtain ⟨C, -, hcard, hc⟩ := listCover Y (Finset.filter_subset ..) t (fun _ hz => (Finset.mem_filter.mp hz).2)
  refine ⟨C.image r, Finset.card_image_le.trans hcard, fun e he ht => ?_⟩
  obtain ⟨w, hw, herr⟩ := hc ((u : ℤ) * e, x e) (Finset.mem_filter.mpr ⟨hx e he, ht⟩)
  exact ⟨r w, Finset.mem_image_of_mem r hw, herr⟩

/-- Version for a ray giving actual witnesses existentially. The returned labels are kept
on *all* of `E` for the later use of the full ray. Only the comparison uses `F ⊆ E`. -/
theorem ray_list_intersection_of_points {M B J L u H a q : ℕ} {E : Finset ℤ} {A : Finset Plane}
    {θ β b : T} {δ η : ℝ} (hE : E ⊆ pos M) (hd : M ≤ B * E.card) (hJ : 0 < J) (hJM : J ≤ M)
    (huJ : u * J ≤ L) (hnew : ∀ e ∈ E, ∃ x : T,
      ((u : ℤ) * e, x) ∈ A ∧ ‖(q : ℤ) • x - e • β - b‖ ≤ δ)
    (listCover : PlaneListCover L H a θ η A) :
    ∃ x : ℤ → T, (∀ e ∈ E, ((u : ℤ) * e, x e) ∈ A ∧ ‖(q : ℤ) • x e - e • β - b‖ ≤ δ) ∧
      CommonWindow L J (2 * B * H) u a q θ β b η δ E x := by
  classical
  choose! x hx hxfit using hnew
  exact ⟨x, fun e he => ⟨hx e he, hxfit e he⟩,
    ray_list_intersection hE hd hJ hJM huJ hxfit (windowList_of_planeListCover listCover hx)⟩

/-- For a target stride `W` and old width `W*l`, transfer two multiplicative stride bounds
to a floor window. Any required lower bound `G` is available as soon as `G*D ≤ l`. -/
theorem stride_floor_bounds {W l u A D G : ℕ} (hu : 0 < u) (hlo : W ≤ A * u)
    (hhi : u ≤ D * W) (hG : G * D ≤ l) : G ≤ W * l / u ∧ W * l / u ≤ A * l := by
  constructor
  · apply (Nat.le_div_iff_mul_le hu).mpr
    calc
      G * u ≤ G * (D * W) := Nat.mul_le_mul_left _ hhi
      _ = (G * D) * W := (Nat.mul_assoc ..).symm
      _ ≤ l * W := Nat.mul_le_mul_right _ hG
      _ = _ := Nat.mul_comm ..
  · apply Nat.le_of_mul_le_mul_left (c := u) _ hu
    calc
      u * (W * l / u) ≤ W * l := Nat.mul_div_le ..
      _ ≤ (A * u) * l := Nat.mul_le_mul_right _ hlo
      _ = u * (A * l) := by ac_rfl

/-- At `M = short l = l²` and `L = l^(j+2)`, the bounds on `u` from prescribed ray
selection imply the two bounds on `J = L/u` used by the local intersection/recurrence. -/
theorem power_window_bounds {l j u A D G : ℕ} (hu : 0 < u) (hlo : l ^ (j + 1) ≤ A * u)
    (hhi : u ≤ D * l ^ (j + 1)) (hA : A ≤ l) (hG : G * D ≤ l) :
    G ≤ l ^ (j + 2) / u ∧ l ^ (j + 2) / u ≤ short l := by
  obtain ⟨h₁, h₂⟩ := stride_floor_bounds hu hlo hhi hG
  rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
  exact ⟨h₁, h₂.trans (by simpa only [short, pow_two] using Nat.mul_le_mul_right l hA)⟩

/-- With the common `B^4` stride budget, a separation hypothesis `B^(g+4) ≤ l`
gives `J ≥ B^g` without dropping the floor. The lower bound is `1` already for `g=0`. -/
theorem selected_window_bounds {l B j u g : ℕ} (hB : 1 ≤ B) (hu : 0 < u)
    (hlo : l ^ (j + 1) ≤ B ^ 4 * u) (hhi : u ≤ B ^ 4 * l ^ (j + 1)) (hl : B ^ (g + 4) ≤ l) :
    B ^ g ≤ l ^ (j + 2) / u ∧ l ^ (j + 2) / u ≤ short l := by
  exact power_window_bounds hu hlo hhi ((pow_le_pow_right₀ hB (show 4 ≤ g + 4 by omega)).trans hl)
    (by simpa only [pow_add] using hl)

/-- The occupied physical span `u*J` and `L` are comparable even for a nondividing
stride, provided the floor window `J = L/u` is nonzero. -/
theorem floor_span {L u : ℕ} (hu : 0 < u) (hJ : 0 < L / u) :
    u * (L / u) ≤ L ∧ L < 2 * (u * (L / u)) := by
  refine ⟨Nat.mul_div_le .., ?_⟩
  calc
    L < (L / u + 1) * u := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self _)
    _ ≤ (2 * (L / u)) * u := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (u * (L / u)) := by ac_rfl

end E773.Zoom2
