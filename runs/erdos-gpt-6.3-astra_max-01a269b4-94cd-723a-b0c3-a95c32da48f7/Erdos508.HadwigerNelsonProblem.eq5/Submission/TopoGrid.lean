import Submission.Bound

/-!
# Oriented square meshes

A local identity on four sufficiently close points at each point of `square`
holds on *all* the cells of every sufficiently fine mesh. We use this together
with an exact telescoping identity for a sum of discrete curls.
-/

noncomputable section
open Set Filter Topology
namespace HN.Topo

def square : Set ℂ := {z | |z.re| ≤ 4 ∧ |z.im| ≤ 4}

def inside : Set ℂ := {z | |z.re| < 4 ∧ |z.im| < 4}

lemma compact_square : IsCompact square := by
  refine (isCompact_closedBall (0 : ℂ) 8).of_isClosed_subset ?_ ?_
  · exact (isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [hz.1, hz.2])

lemma open_inside : IsOpen inside :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

lemma inside_sub : inside ⊆ square := fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩

def coord (n i : ℕ) : ℝ := (i : ℝ) * (8 / n) - 4

def grid (n i j : ℕ) : ℂ := ⟨coord n i, coord n j⟩

@[simp] lemma coord_first (n : ℕ) : coord n 0 = -4 := by simp [coord]

lemma coord_last {n : ℕ} (hn : 0 < n) : coord n n = 4 := by
  have h : (n : ℝ) ≠ 0 := by positivity
  unfold coord
  field_simp
  ring

lemma coord_bound {n i : ℕ} (hi : i ≤ n) : |coord n i| ≤ 4 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · norm_num [coord]
  have h : (i : ℝ) * (8 / n) ≤ (n : ℝ) * (8 / n) := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
  have h' := coord_last hn
  unfold coord at *
  rw [abs_le]
  constructor
  · exact le_sub_iff_add_le.mpr (by simpa using (show 0 ≤ (i : ℝ) * (8 / n) by positivity))
  · linarith

lemma grid_mem {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) : grid n i j ∈ square :=
  ⟨coord_bound hi, coord_bound hj⟩

private def step (n : ℕ) : ℂ := ↑((8 : ℝ) / n)

private lemma step_lim : Tendsto step atTop (𝓝 0) := by
  unfold step
  simpa only [Complex.ofReal_zero, Function.comp_def] using
    ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (8 : ℝ)))

private lemma grid_right (n i j : ℕ) : grid n i j + step n = grid n (i+1) j := by
  apply Complex.ext <;> simp [grid, step, coord]
  ring

private lemma grid_up (n i j : ℕ) : grid n i j + step n * Complex.I = grid n i (j+1) := by
  apply Complex.ext <;> simp [grid, step, coord]
  ring

/-- The `≤` here also allows testing edges anchored on the far sides of the square. -/
theorem fine_mesh {P : ℂ → ℂ → ℂ → ℂ → Prop}
    (h : ∀ x ∈ square, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, P a b c d) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, ∀ j ≤ n,
      P (grid n i j) (grid n (i+1) j) (grid n i (j+1)) (grid n (i+1) (j+1)) := by
  let R : ℕ × ℂ → Prop := fun z ↦
    P z.2 (z.2 + step z.1) (z.2 + step z.1 * Complex.I)
      (z.2 + step z.1 + step z.1 * Complex.I)
  have hh : ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝ˢ square, R z := by
    apply compact_square.mem_prod_nhdsSet_of_forall
    intro x hx
    obtain ⟨U, hU, H⟩ := h x hx
    let l := (atTop : Filter ℕ) ×ˢ 𝓝 x
    have ha : Tendsto (fun z : ℕ × ℂ ↦ z.2) l (𝓝 x) := tendsto_snd
    have hs : Tendsto (fun z : ℕ × ℂ ↦ step z.1) l (𝓝 0) := step_lim.comp tendsto_fst
    have ht : Tendsto (fun z : ℕ × ℂ ↦ step z.1 * Complex.I) l (𝓝 0) := by
      simpa using hs.mul_const Complex.I
    have hb : Tendsto (fun z : ℕ × ℂ ↦ z.2 + step z.1) l (𝓝 x) := by
      simpa using ha.add hs
    have hc : Tendsto (fun z : ℕ × ℂ ↦ z.2 + step z.1 * Complex.I) l (𝓝 x) := by
      simpa using ha.add ht
    have hd : Tendsto (fun z : ℕ × ℂ ↦ z.2 + step z.1 + step z.1 * Complex.I) l (𝓝 x) := by
      simpa using hb.add ht
    filter_upwards [ha hU, hb hU, hc hU, hd hU] with z a b c d using H _ a _ b _ c _ d
  filter_upwards [hh.curry] with n h' i hi j hj
  simpa only [R, grid_right, grid_up] using h'.self_of_nhdsSet (grid n i j) (grid_mem hi hj)

/-- Values of `F` are summed with arguments in the order bottom left, bottom
right, top left, top right. -/
def tally (F : ℂ → ℂ → ℂ → ℂ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    F (grid n i j) (grid n (i+1) j) (grid n i (j+1)) (grid n (i+1) (j+1))

lemma tally_sub (F G : ℂ → ℂ → ℂ → ℂ → ℤ) (n : ℕ) :
    tally (fun a b c d ↦ F a b c d - G a b c d) n = tally F n - tally G n := by
  simp only [tally, Finset.sum_sub_distrib]

lemma tally_congr_local {F G : ℂ → ℂ → ℂ → ℂ → ℤ}
    (h : ∀ x ∈ square, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
       F a b c d = G a b c d) :
    ∀ᶠ n in atTop, tally F n = tally G n := by
  filter_upwards [fine_mesh (P := fun a b c d ↦ F a b c d = G a b c d) h] with n hn
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  exact hn i (Finset.mem_range.mp hi).le j (Finset.mem_range.mp hj).le

/-- Oriented curl. Each edge is evaluated in a fixed direction, with a minus
sign for an edge traversed backwards. -/
def curl (e : ℂ → ℂ → ℤ) (a b c d : ℂ) : ℤ := (e b d - e a c) + (e a b - e c d)

theorem stokes (e : ℂ → ℂ → ℤ) (n : ℕ) :
    tally (curl e) n =
      (∑ j ∈ Finset.range n, (e (grid n n j) (grid n n (j+1)) -
        e (grid n 0 j) (grid n 0 (j+1)))) +
      (∑ i ∈ Finset.range n, (e (grid n i 0) (grid n (i+1) 0) -
        e (grid n i n) (grid n (i+1) n))) := by
  simp only [tally, curl, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦
      Finset.sum_range_sub (fun i ↦ e (grid n i j) (grid n i (j+1))) n
  · exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_range_sub' (fun j ↦ e (grid n i j) (grid n (i+1) j)) n

theorem stokes_zero {e : ℂ → ℂ → ℤ} (h : ∀ x ∉ inside, ∀ y, e x y = 0) :
    ∀ᶠ n in atTop, tally (curl e) n = 0 := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [stokes]
  have hright (j : ℕ) := h (grid n n j) (by norm_num [grid, inside, coord_last hn])
  have hleft (j : ℕ) := h (grid n 0 j) (by norm_num [grid, inside])
  have htop (i : ℕ) := h (grid n i n) (by norm_num [grid, inside, coord_last hn])
  have hbot (i : ℕ) := h (grid n i 0) (by norm_num [grid, inside])
  simp [hright, hleft, htop, hbot]

end HN.Topo
