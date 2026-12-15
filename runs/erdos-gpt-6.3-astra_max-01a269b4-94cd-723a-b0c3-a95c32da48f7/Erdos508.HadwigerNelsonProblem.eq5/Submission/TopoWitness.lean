import Submission.TopoLocal

/-!
# A flux of one

Use the diameter hypothesis to split each color between the top and bottom
strips, and between the right and left strips. Multiply the gradient of the
first splitting by the second splitting on pairs. On the boundary, only the
right side contributes, and its integral telescopes to one. There is no curl
outside the central square in the fine mesh limit.
-/

noncomputable section
open Set Filter Topology
namespace HN.Topo.Lab

variable (D : Lab)

private structure Band (t : ℂ → ℝ) (p : C → ℂ → ℤ) : Prop where
  steady : ∀ i x, x ∈ square → x ∈ D.S i → Steady (p i) x
  pos : ∀ x, 2 ≤ t x → ∀ i, p i x = 1
  neg : ∀ x, t x ≤ -2 → ∀ i, p i x = 0

private lemma band_exists
    (small : ∀ i (K : Set ℂ), IsPreconnected K → K ⊆ D.S i → ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1)
    (t : ℂ → ℝ) (ht : Continuous t) (hd : ∀ x y, |t x - t y| ≤ dist x y) :
    ∃ p, D.Band t p := by
  let A := {z | 2 ≤ t z}
  let U := {z | -2 < t z}
  have ha : IsClosed A := isClosed_le continuous_const ht
  have hu : IsOpen U := isOpen_lt continuous_const ht
  have hs : A ⊆ U := fun z hz ↦ lt_of_lt_of_le (by norm_num : (-2 : ℝ) < 2) hz
  have hc (i : C) (L : Set ℂ) (hl : IsPreconnected L) (hL : L ⊆ square ∩ D.S i)
      (x : ℂ) (hx : x ∈ L) (hx' : x ∈ A) : L ⊆ U := by
    intro y hy
    have h := (hd x y).trans (small i L hl (hL.trans inter_subset_right) x hx y hy)
    change 2 ≤ t x at hx'
    change -2 < t y
    linarith [(abs_le.mp h).2]
  choose p hp hp₁ hp₀ using fun i ↦
    cutoff (compact_square.inter_right (D.closed i)) ha hu hs (hc i)
  exact ⟨p, fun i x hx hi ↦ hp i x ⟨hx, hi⟩, fun x hx i ↦ hp₁ i x hx,
    fun x hx i ↦ (hp₀ i x (not_lt.mpr hx)).self_of_nhds⟩

private def central : Set ℂ := {z | |z.re| ≤ 2 ∧ |z.im| ≤ 2}

private lemma closed_central : IsClosed central :=
  (isClosed_le Complex.continuous_re.abs continuous_const).inter
    (isClosed_le Complex.continuous_im.abs continuous_const)

private lemma central_inside : central ⊆ inside :=
  fun _ hz ↦ ⟨hz.1.trans_lt (by norm_num), hz.2.trans_lt (by norm_num)⟩

private def test (p q : C → ℂ → ℤ) : Weights := fun x i j ↦
  q i x * q j x * (p j x - p i x)

variable {D} {p q : C → ℂ → ℤ}

private lemma test_valid (hp : D.Band Complex.im p) (hq : D.Band Complex.re q) :
    D.Valid (test p q) := by
  constructor
  · intro x i j
    unfold test
    ring
  · intro x hx i j hi hj
    exact ((hq.steady i x hx hi).mul (hq.steady j x hx hj)).mul
      ((hp.steady j x hx hj).sub (hp.steady i x hx hi))

private lemma test_gradient (hp : D.Band Complex.im p) (hq : D.Band Complex.re q)
    {x : ℂ} (hx : x ∉ central) : ∃ r, D.Gradient (test p q) x r := by
  by_cases hr : 2 ≤ x.re
  · exact ⟨fun i ↦ p i x, fun i j _ _ ↦ by simp [test, hq.pos x hr]⟩
  by_cases hl : x.re ≤ -2
  · exact ⟨fun _ ↦ 0, fun i j _ _ ↦ by simp [test, hq.neg x hl]⟩
  by_cases ht : 2 ≤ x.im
  · exact ⟨fun _ ↦ 0, fun i j _ _ ↦ by simp [test, hp.pos x ht]⟩
  by_cases hb : x.im ≤ -2
  · exact ⟨fun _ ↦ 0, fun i j _ _ ↦ by simp [test, hp.neg x hb]⟩
  exact (hx ⟨abs_le.mpr ⟨le_of_not_ge hl, le_of_not_ge hr⟩,
    abs_le.mpr ⟨le_of_not_ge hb, le_of_not_ge ht⟩⟩).elim

/-- Although edges are evaluated at their initial point, the color potential
of the final endpoint can also be evaluated at that endpoint. -/
private lemma freeze_vertical (hp : D.Band Complex.im p) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, ∀ j ≤ n,
      p (D.tag (grid n i (j+1))) (grid n i j) =
        p (D.tag (grid n i (j+1))) (grid n i (j+1)) := by
  apply fine_mesh (P := fun a _ c _ ↦ p (D.tag c) a = p (D.tag c) c)
  intro x hx
  have he : ∀ᶠ z in 𝓝 x, ∀ i, x ∈ D.S i → p i z = p i x := by
    simp only [eventually_all]
    exact fun i hi ↦ hp.steady i x hx hi
  let U := {z | x ∈ D.S (D.tag z) ∧ ∀ i, x ∈ D.S i → p i z = p i x}
  refine ⟨U, ?_, ?_⟩
  · filter_upwards [D.stay x, he] with z hz h using ⟨hz _ (D.colored z), h⟩
  · intro a ha _ _ c hc _ _
    exact (ha.2 _ hc.1).trans (hc.2 _ hc.1).symm

private lemma boundary (hp : D.Band Complex.im p) (hq : D.Band Complex.re q) :
    ∀ᶠ n in atTop, D.flux (test p q) 1 n = 1 := by
  filter_upwards [eventually_gt_atTop 0, freeze_vertical hp] with n hn hf
  let e := D.edge (test p q)
  let P := fun z ↦ p (D.tag z) z
  have hleft (j : ℕ) : e (grid n 0 j) (grid n 0 (j+1)) = 0 := by
    have h := hq.neg (grid n 0 j) (by norm_num [grid])
    simp only [e, edge, test, h, zero_mul]
  have hbot (i : ℕ) : e (grid n i 0) (grid n (i+1) 0) = 0 := by
    have h := hp.neg (grid n i 0) (by norm_num [grid])
    simp only [e, edge, test, h, sub_self, mul_zero]
  have htop (i : ℕ) : e (grid n i n) (grid n (i+1) n) = 0 := by
    have h := hp.pos (grid n i n) (by norm_num [grid, coord_last hn])
    simp only [e, edge, test, h, sub_self, mul_zero]
  have hright (j : ℕ) (hj : j ∈ Finset.range n) :
      e (grid n n j) (grid n n (j+1)) = P (grid n n (j+1)) - P (grid n n j) := by
    have h := hq.pos (grid n n j) (by norm_num [grid, coord_last hn])
    simp only [e, edge, test, h, one_mul, P, hf n le_rfl j (Finset.mem_range.mp hj).le]
  simp only [flux, Pi.one_apply, one_mul]
  change tally (curl e) n = 1
  rw [stokes]
  simp only [hleft, hbot, htop, sub_zero, Finset.sum_const_zero, add_zero]
  calc
    _ = ∑ j ∈ Finset.range n, (P (grid n n (j+1)) - P (grid n n j)) :=
        Finset.sum_congr rfl hright
    _ = P (grid n n n) - P (grid n n 0) := Finset.sum_range_sub (fun j ↦ P (grid n n j)) n
    _ = 1 := by
      have h₁ := hp.pos (grid n n n) (by norm_num [grid, coord_last hn])
      have h₀ := hp.neg (grid n n 0) (by norm_num [grid])
      simp only [P, h₁, h₀, sub_zero]

/-- The total boundary integral of one can be detected by an interior cutoff. -/
theorem unit_flux (D : Lab)
    (small : ∀ i (K : Set ℂ), IsPreconnected K → K ⊆ D.S i → ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) :
    ∃ w : Weights, D.Valid w ∧ ∃ f, D.Cut f ∧ D.spot f ⊆ inside ∧
      ∀ᶠ n in atTop, D.flux w f n = 1 := by
  obtain ⟨p, hp⟩ := D.band_exists small Complex.im Complex.continuous_im
    (fun x y ↦ by simpa only [dist_eq_norm, Complex.sub_im] using Complex.abs_im_le_norm (x - y))
  obtain ⟨q, hq⟩ := D.band_exists small Complex.re Complex.continuous_re
    (fun x y ↦ by simpa only [dist_eq_norm, Complex.sub_re] using Complex.abs_re_le_norm (x - y))
  obtain ⟨f, hf, hf₁, hf₀⟩ := D.cut_between closed_central open_inside central_inside
  have hw := test_valid hp hq
  refine ⟨test p q, hw, f, hf, ?_, ?_⟩
  · intro x hx
    by_contra hn
    exact hx.2 (hf₀ x hn).self_of_nhds
  · have h₁ : D.Cut 1 := fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl
    have hv : D.Vanishes (test p q) (1 - f) := by
      apply hw.vanish_gradient (h₁.sub hf)
      intro x hx
      apply test_gradient hp hq
      intro hc
      exact hx.2 (by simp [hf₁ x hc])
    filter_upwards [boundary hp hq, hv] with n hn hz
    rw [flux_sub_cut, sub_eq_zero] at hz
    exact hz.symm.trans hn

end HN.Topo.Lab
