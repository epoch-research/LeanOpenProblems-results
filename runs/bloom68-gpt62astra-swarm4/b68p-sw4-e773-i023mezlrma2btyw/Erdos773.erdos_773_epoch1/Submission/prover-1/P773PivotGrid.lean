import Mathlib

/-!
# Native and free Gaussian-integer pivot grids

For fixed `b ≠ 0` let `q = b.norm.natAbs`. We match the free integer grid
bijectively with `q` copies of the grid `b * α`, moving each point by a multiple
of the period `d` of length at most `d * √q`. A point can change its square gate
only near a boundary line. All sums and boundary counts are discrete.

`native_free_bound` gives the uniform bound `280 (1+L) d √q / N`.
`double_prime_pivot` specializes to the two endpoint rotations of f64, and
`shell_power_bound` records a fixed power saving at `N = P^32`.
-/

namespace P773PivotGrid

open Finset
open scoped BigOperators NNReal
noncomputable section

local notation "G" => GaussianInt

private def coords : G ≃+ (Fin 2 → ℤ) where
  toFun z := ![z.re, z.im]
  invFun x := ⟨x 0, x 1⟩
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' z w := by funext i; fin_cases i <;> rfl

private def basis : Module.Basis (Fin 2) ℤ G :=
  Module.Basis.ofEquivFun coords.toIntLinearEquiv

/-- The index of the native grid is exactly its squared dilation. -/
theorem card_quotient (b : G) :
    Nat.card (G ⧸ Ideal.span {b}) = b.norm.natAbs := by
  let := Module.Free.of_basis basis
  let := Module.Finite.of_basis basis
  change Ideal.absNorm (Ideal.span {b}) = _
  rw [Ideal.absNorm_span_singleton, Algebra.norm_eq_matrix_det basis, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, basis, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun]
  have h₀ : (coords.toIntLinearEquiv : G ≃ₗ[ℤ] (Fin 2 → ℤ)).symm (Pi.single 0 1) = 1 := by
    apply Zsqrtd.ext <;> rfl
  have h₁ : (coords.toIntLinearEquiv : G ≃ₗ[ℤ] (Fin 2 → ℤ)).symm (Pi.single 1 1) = Zsqrtd.sqrtd := by
    apply Zsqrtd.ext <;> rfl
  rw [h₀, h₁, mul_one]
  congr 1
  change b.re * (b * Zsqrtd.sqrtd).im - (b * Zsqrtd.sqrtd).re * b.im = _
  simp [Zsqrtd.norm]

/-- In the real/complex plane the length of `b` is `√q`. -/
theorem length_eq_sqrt (b : G) : ‖(b : ℂ)‖ = Real.sqrt (b.norm.natAbs : ℝ) := by
  rw [GaussianInt.natCast_natAbs_norm, GaussianInt.intCast_real_norm,
    Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem small_rep {b : G} (hb : b ≠ 0) (c : G ⧸ Ideal.span {b}) :
    ∃ t : G, Ideal.Quotient.mk _ t = c ∧ ‖(t : ℂ)‖ ≤ ‖(b : ℂ)‖ := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨a % b, ?_, ?_⟩
  · simp [GaussianInt.mod_def, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton b))]
  · have h : (((a % b).norm : ℤ) : ℝ) < (b.norm : ℝ) := by
      exact_mod_cast GaussianInt.norm_mod_lt a hb
    simp only [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (b : ℂ)]

/-- Exact matching: the `q` images of each native point have the same residue
modulo `d` as that point, and displacement at most `d * ‖b‖`. -/
theorem exists_matching (b : G) (hb : b ≠ 0) (d : ℕ) (hc : d.Coprime b.norm.natAbs) :
    ∃ e : (G × Fin b.norm.natAbs) ≃ G, ∀ a i, ∃ t : G,
      e (a,i) = b*a + d*t ∧ ‖(t : ℂ)‖ ≤ ‖(b : ℂ)‖ := by
  classical
  let I : Ideal G := Ideal.span {b}
  let Q := G ⧸ I
  let mk := Ideal.Quotient.mk I
  have hb0 : mk b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hq0 : (b.norm.natAbs : Q) = 0 := by
    rw [GaussianInt.natCast_natAbs_norm, ← map_intCast mk, Zsqrtd.norm_eq_mul_conj,
      map_mul, hb0, zero_mul]
  have hdq := hc.isCoprime.map (Int.castRingHom Q)
  simp only [map_natCast, hq0] at hdq
  obtain ⟨k,l,hkl⟩ := hdq
  have hk : k * (d : Q) = 1 := by simpa using hkl
  have hn : Nat.card Q = b.norm.natAbs := card_quotient b
  let : Finite Q := Nat.finite_of_card_ne_zero (by rw [hn]; simpa using hb)
  let : Fintype Q := Fintype.ofFinite Q
  let ix : Fin b.norm.natAbs ≃ Q := (Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card])).symm
  choose rep hr hs using small_rep hb
  let t (i : Fin b.norm.natAbs) := rep (k * ix i)
  have ht i : mk ((d : G) * t i) = ix i := by
    rw [map_mul, map_natCast, show mk (t i) = k * ix i from hr _]
    rw [← mul_assoc, mul_comm (d : Q), hk, one_mul]
  let f (p : G × Fin b.norm.natAbs) := b * p.1 + d * t p.2
  have hf (a i) : mk (f (a,i)) = ix i := by simp only [f, map_add, map_mul mk b, hb0, zero_mul, zero_add, ht]
  have hinj : Function.Injective f := by
    rintro ⟨a,i⟩ ⟨a',j⟩ h
    have hij : i = j := ix.injective (by simpa only [hf] using congrArg mk h)
    subst j
    exact Prod.ext (mul_left_cancel₀ hb (add_right_cancel h)) rfl
  have hsur : Function.Surjective f := by
    intro y
    let i := ix.symm (mk y)
    have h : mk y = mk ((d : G) * t i) := by rw [ht, show ix i = mk y from ix.apply_symm_apply _]
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
    exact ⟨(a,i), by change b*a + d*t i = y; rw [← ha]; abel⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsur⟩, fun _ i => ⟨t i,rfl,hs _⟩⟩

private def ints (c h : ℝ) : Finset ℤ := Icc ⌈c-h⌉ ⌊c+h⌋

private lemma mem_ints {i : ℤ} {c h : ℝ} : i ∈ ints c h ↔ |(i : ℝ) - c| ≤ h := by
  rw [ints, mem_Icc, Int.ceil_le, Int.le_floor, abs_le]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

private lemma card_ints (c h : ℝ) (hh : 0 ≤ h) : ((ints c h).card : ℝ) ≤ 2*h+1 := by
  rw [ints, Int.card_Icc]
  by_cases ht : 0 ≤ ⌊c+h⌋ + 1 - ⌈c-h⌉
  · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg ht]
    push_cast; linarith [Int.floor_le (c+h), Int.le_ceil (c-h)]
  · rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero]; linarith

/-- The ordinary integer grid in the closed box `[-R,R]²`. -/
def box (R : ℝ) : Finset G :=
  ((ints 0 R) ×ˢ (ints 0 R)).image (fun p : ℤ × ℤ => (⟨p.1,p.2⟩ : G))

lemma mem_box {z : G} {R : ℝ} : z ∈ box R ↔ |(z.re : ℝ)| ≤ R ∧ |(z.im : ℝ)| ≤ R := by
  cases z; simp [box, mem_ints, Zsqrtd.ext_iff]

lemma mem_box_of_norm_le {z : G} {R : ℝ} (h : ‖(z : ℂ)‖ ≤ R) : z ∈ box R := by
  apply mem_box.mpr
  rw [GaussianInt.intCast_re, GaussianInt.intCast_im]
  exact ⟨(Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h⟩

lemma card_box {R : ℝ} (hR : 0 ≤ R) : ((box R).card : ℝ) ≤ (2*R+1)^2 := by
  have h : (box R).card ≤ (ints 0 R).card * (ints 0 R).card := card_image_le.trans_eq (card_product ..)
  calc
    _ ≤ ((ints 0 R).card : ℝ) * (ints 0 R).card := by exact_mod_cast h
    _ ≤ _ := by rw [sq]; gcongr <;> exact card_ints 0 R hR

/-- An integer strip, cut off by the counting box. `n` is the complex unit
multiplier: the line equation is `Re(n z) = c`. -/
def strip (R c D : ℝ) (n : ℂ) : Finset G :=
  (box R).filter fun z => |(n*(z : ℂ)).re - c| ≤ D

private lemma slice_bound (S : Finset G) (X Y : G → ℤ)
    (hinj : ∀ u v, X u = X v → Y u = Y v → u = v) (a b c R D : ℝ)
    (ha : 1/2 ≤ |a|) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hX : ∀ z ∈ S, |(X z : ℝ)| ≤ R)
    (hlin : ∀ z ∈ S, |a*(Y z : ℝ) + b*(X z : ℝ) - c| ≤ D) :
    (S.card : ℝ) ≤ (2*R+1)*(4*D+1) := by
  let B := ints 0 R
  let C (i : ℤ) := (c-b*i)/a
  have ha' : a ≠ 0 := by rintro rfl; norm_num at ha
  have hy z (hz : z ∈ S) : |(Y z : ℝ) - C (X z)| ≤ 2*D := by
    have he : a * ((Y z : ℝ) - C (X z)) = a*(Y z : ℝ) + b*(X z : ℝ) - c := by
      dsimp [C]; field_simp; ring
    have hh := hlin z hz
    rw [← he, abs_mul] at hh
    nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg ((Y z : ℝ) - C (X z)))]
  have hB : Set.MapsTo X (S : Set G) B := fun z hz => mem_ints.mpr (by simpa using hX z hz)
  rw [card_eq_sum_card_fiberwise hB, Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ B, (4*D+1) := by
      apply sum_le_sum
      intro i _
      have h : (S.filter fun z => X z = i).card ≤ (ints (C i) (2*D)).card := by
        apply card_le_card_of_injOn Y
        · intro z hz
          obtain ⟨hs, rfl⟩ := mem_filter.mp hz
          exact mem_ints.mpr (hy _ hs)
        · intro u hu v hv h
          exact hinj _ _ ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) h
      calc
        _ ≤ ((ints (C i) (2*D)).card : ℝ) := by exact_mod_cast h
        _ ≤ _ := by linarith [card_ints (C i) (2*D) (by positivity)]
    _ ≤ _ := by simp only [sum_const, nsmul_eq_mul]; gcongr; exact card_ints 0 R hR

/-- Uniform strip count, with no rationality or slope assumption on the edge. -/
theorem card_strip {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (c : ℝ) (n : ℂ) (hn : ‖n‖ = 1) :
    ((strip R c D n).card : ℝ) ≤ (2*R+1)*(4*D+1) := by
  let S := strip R c D n
  have hh z (hz : z ∈ S) := (mem_box.mp (mem_filter.mp hz).1)
  have hg z (hz : z ∈ S) : |n.re*(z.re : ℝ) - n.im*(z.im : ℝ) - c| ≤ D := by
    simpa only [GaussianInt.intCast_re, GaussianInt.intCast_im, ← Complex.mul_re] using (mem_filter.mp hz).2
  by_cases ha : 1/2 ≤ |n.re|
  · apply slice_bound S Zsqrtd.im Zsqrtd.re (fun _ _ h k => Zsqrtd.ext k h) n.re (-n.im) c R D ha hR hD
      (fun z hz => (hh z hz).2)
    intro z hz; simpa only [neg_mul, sub_eq_add_neg] using hg z hz
  · have hb : 1/2 ≤ |(-n.im)| := by rw [abs_neg]; linarith [Complex.norm_le_abs_re_add_abs_im n]
    apply slice_bound S Zsqrtd.re Zsqrtd.im (fun _ _ => Zsqrtd.ext) (-n.im) n.re c R D hb hR hD
      (fun z hz => (hh z hz).1)
    intro z hz; simpa only [neg_mul, sub_eq_add_neg, add_comm (-(n.im * _))] using hg z hz

/-- The gate `r*z ∈ [-N,N]²`. For a rotation one takes `‖r‖ = 1`. -/
def InSquare (r : ℂ) (N : ℝ) (z : ℂ) : Prop := |(r*z).re| ≤ N ∧ |(r*z).im| ≤ N

/-- Use `s = r` for a single square. -/
def Pass (r s : ℂ) (N : ℝ) (z : ℂ) : Prop := InSquare r N z ∧ InSquare s N z

lemma norm_le_of_pass {r s z : ℂ} {N : ℝ} (hr : ‖r‖ = 1) (h : Pass r s N z) : ‖z‖ ≤ 2*N := by
  have hh := Complex.norm_le_abs_re_add_abs_im (r*z)
  rw [norm_mul, hr, one_mul] at hh
  linarith [h.1.1, h.1.2]

private def edges (r : ℂ) : Finset ℂ := {r, -r, Complex.I*r, -(Complex.I*r)}

private lemma edges_unit {r n : ℂ} (hr : ‖r‖ = 1) (hn : n ∈ edges r) : ‖n‖ = 1 := by
  simp only [edges, mem_insert, mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl <;> simp [hr]

private lemma square_halfplanes (r z : ℂ) (N : ℝ) :
    InSquare r N z ↔ ∀ n ∈ edges r, (n*z).re ≤ N := by
  simp [edges, InSquare, abs_le, neg_le]
  grind

private lemma pass_halfplanes (r s z : ℂ) (N : ℝ) :
    Pass r s N z ↔ ∀ n ∈ edges r ∪ edges s, (n*z).re ≤ N := by
  simp only [Pass, square_halfplanes, mem_union]; aesop

/-- Discrete boundary cover for the intersection of two rotated squares. -/
def boundary (r s : ℂ) (R N D : ℝ) : Finset G := (edges r ∪ edges s).biUnion (strip R N D)

/-- Concrete uniform bound on all possibly unstable free sites in the box. -/
theorem card_boundary {r s : ℂ} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1)
    {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (N : ℝ) :
    ((boundary r s R N D).card : ℝ) ≤ 8*(2*R+1)*(4*D+1) := by
  have he (z : ℂ) : (edges z).card ≤ 4 := card_le_four
  have h8 : (edges r ∪ edges s).card ≤ 8 := (card_union_le ..).trans (Nat.add_le_add (he r) (he s))
  calc
    _ ≤ ∑ n ∈ edges r ∪ edges s, ((strip R N D n).card : ℝ) := by
      unfold boundary; exact_mod_cast card_biUnion_le
    _ ≤ ∑ _n ∈ edges r ∪ edges s, ((2*R+1)*(4*D+1)) := by
      apply sum_le_sum; intro n hn
      exact card_strip hR hD _ _ ((mem_union.mp hn).elim (edges_unit hr) (edges_unit hs))
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, mul_assoc]
      gcongr; exact_mod_cast h8

/-- Off the discrete boundary cover, moving by at most `D` cannot change a gate. -/
theorem pass_stable {r s x : ℂ} {y : G} {R N D : ℝ} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1)
    (hy : y ∈ box R) (hf : y ∉ boundary r s R N D) (hd : ‖x - (y : ℂ)‖ ≤ D) :
    Pass r s N x ↔ Pass r s N (y : ℂ) := by
  rw [pass_halfplanes, pass_halfplanes]
  have he n (hn : n ∈ edges r ∪ edges s) : (n*x).re ≤ N ↔ (n*(y : ℂ)).re ≤ N := by
    have hu := (mem_union.mp hn).elim (edges_unit hr) (edges_unit hs)
    have h := Complex.abs_re_le_norm (n*(x-(y : ℂ)))
    rw [norm_mul, hu, one_mul, mul_sub, Complex.sub_re] at h
    have hh := abs_le.mp (h.trans hd)
    have hf' : ¬ |(n*(y : ℂ)).re - N| ≤ D := fun h' =>
      hf (mem_biUnion.mpr ⟨n, hn, mem_filter.mpr ⟨hy,h'⟩⟩)
    rw [abs_le] at hf'; constructor <;> intro h' <;> by_contra! bad <;> apply hf' <;> constructor <;> linarith
  exact ⟨fun h n hn => (he n hn).mp (h n hn), fun h n hn => (he n hn).mpr (h n hn)⟩

/-- Explicit pair of coordinate residues, with no restriction on frequencies. -/
def residue (d : ℕ) (z : G) : ZMod d × ZMod d := (z.re, z.im)

lemma residue_shift (d : ℕ) (z t : G) : residue d (z + d*t) = residue d z := by
  simp [residue]

/-- The slow test evaluated at `z/N`, extended by zero off the two gates. -/
def masked (r s : ℂ) (N : ℝ) (w : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical exact if Pass r s N z then w (z / N) else 0

/-- Common observable at the integer pivot. -/
def test (d : ℕ) (r s : ℂ) (N : ℝ) (m : ZMod d × ZMod d → ℂ) (w : ℂ → ℂ) (y : G) :=
  m (residue d y) * masked r s N w (y : ℂ)

/-- The compensated native sum over all Gaussian integer parameters. -/
def native (b : G) (d : ℕ) (r s : ℂ) (N : ℝ) (m : ZMod d × ZMod d → ℂ) (w : ℂ → ℂ) : ℂ :=
  (b.norm.natAbs : ℂ) * (∑ᶠ a : G, test d r s N m w (b*a)) / (N : ℂ)^2

/-- The ordinary integer-grid sum over all Gaussian integer pivots. -/
def free (d : ℕ) (r s : ℂ) (N : ℝ) (m : ZMod d × ZMod d → ℂ) (w : ℂ → ℂ) : ℂ :=
  (∑ᶠ y : G, test d r s N m w y) / (N : ℂ)^2

private lemma scaled_mem {r s z : ℂ} {N : ℝ} (hr : ‖r‖ = 1) (hN : 0 < N)
    (hz : Pass r s N z) : z / N ∈ Metric.closedBall (0 : ℂ) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hN, div_le_iff₀ hN]
  exact norm_le_of_pass hr hz

private lemma masked_diff {r s x : ℂ} {y : G} {R D N : ℝ} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1)
    (hN : 0 < N) (hD : 0 ≤ D) (hy : y ∈ box R) (hxy : ‖x - (y : ℂ)‖ ≤ D)
    {w : ℂ → ℂ} {L : ℝ≥0} (hw : ∀ z ∈ Metric.closedBall (0 : ℂ) 2, ‖w z‖ ≤ 1)
    (hl : LipschitzOnWith L w (Metric.closedBall 0 2)) :
    ‖masked r s N w x - masked r s N w (y : ℂ)‖ ≤
      (L : ℝ)*(D/N) + if y ∈ boundary r s R N D then 1 else 0 := by
  classical
  have nn : 0 ≤ (L : ℝ)*(D/N) := by positivity
  by_cases hx : Pass r s N x <;> by_cases hp : Pass r s N (y : ℂ)
  · simp only [masked, if_pos hx, if_pos hp]
    have h := hl.norm_sub_le (scaled_mem hr hN hx) (scaled_mem hr hN hp)
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN] at h
    calc
      _ ≤ _ := h
      _ ≤ (L : ℝ)*(D/N) := by gcongr
      _ ≤ _ := le_add_of_nonneg_right (by split <;> norm_num)
  · have hb : y ∈ boundary r s R N D := by
      by_contra hf; exact hp ((pass_stable hr hs hy hf hxy).mp hx)
    simpa [masked, hx, hp, hb] using (hw _ (scaled_mem hr hN hx)).trans (le_add_of_nonneg_left nn)
  · have hb : y ∈ boundary r s R N D := by
      by_contra hf; exact hx ((pass_stable hr hs hy hf hxy).mpr hp)
    simpa [masked, hx, hp, hb] using (hw _ (scaled_mem hr hN hp)).trans (le_add_of_nonneg_left nn)
  · simp only [masked, if_neg hx, if_neg hp, sub_self, norm_zero]
    exact add_nonneg nn (by split <;> norm_num)

private lemma test_pass {d : ℕ} {r s : ℂ} {N : ℝ} {m : ZMod d × ZMod d → ℂ} {w : ℂ → ℂ}
    {z : G} (hz : test d r s N m w z ≠ 0) : Pass r s N (z : ℂ) := by
  by_contra h; exact hz (by simp [test, masked, h])

private lemma replicate_sum {q : ℕ} (e : (G × Fin q) ≃ G) (f : G → ℂ)
    (S : Finset G) (hS : Function.support f ⊆ S) :
    (q : ℂ) * (∑ᶠ a, f a) = ∑ᶠ y, f (e.symm y).1 := by
  classical
  calc
    _ = ∑ p ∈ S ×ˢ (univ : Finset (Fin q)), f p.1 := by
      rw [finsum_eq_sum_of_support_subset _ hS, sum_product]; simp [mul_sum, nsmul_eq_mul]
    _ = ∑ᶠ p : G × Fin q, f p.1 := by
      apply (finsum_eq_sum_of_support_subset ..).symm
      intro p hp; exact mem_product.mpr ⟨hS hp, mem_univ _⟩
    _ = _ := (finsum_comp_equiv e.symm (f := fun p => f p.1)).symm

private lemma one_le_length {b : G} (hb : b ≠ 0) : 1 ≤ ‖(b : ℂ)‖ := by
  rw [length_eq_sqrt, Real.one_le_sqrt, Nat.one_le_cast]
  exact Nat.one_le_iff_ne_zero.mpr (by simpa using hb)

/-- Both `finsum`s are genuine finite sums. The native parameter even lies in
`box (2*N/‖b‖)`, independently of `d`. -/
lemma native_support (b : G) (hb : b ≠ 0) (d : ℕ) (r s : ℂ) (hr : ‖r‖ = 1)
    (N : ℝ) (m : ZMod d × ZMod d → ℂ) (w : ℂ → ℂ) :
    Function.support (fun a => test d r s N m w (b*a)) ⊆ box (2*N/‖(b : ℂ)‖) := by
  intro a ha
  apply mem_box_of_norm_le
  have hb' := one_le_length hb
  rw [le_div_iff₀ (by linarith : 0 < ‖(b : ℂ)‖), mul_comm, ← norm_mul, ← GaussianInt.toComplex_mul]
  exact norm_le_of_pass hr (test_pass ha)

lemma free_support (d : ℕ) (r s : ℂ) (hr : ‖r‖ = 1) (N : ℝ)
    (m : ZMod d × ZMod d → ℂ) (w : ℂ → ℂ) :
    Function.support (test d r s N m w) ⊆ box (2*N) :=
  fun _ hy => mem_box_of_norm_le (norm_le_of_pass hr (test_pass hy))

/-- Sharp mesh comparison for the f64 major term. No regularity is assumed of
`m`; `w` only has to be bounded and Lipschitz on the normalized support disk. -/
theorem native_free_of_mesh (b : G) (hb : b ≠ 0) (d : ℕ) (hd : 0 < d) (hc : d.Coprime b.norm.natAbs)
    (N : ℝ) (hmesh : (d : ℝ)*Real.sqrt (b.norm.natAbs : ℝ) ≤ N)
    (r s : ℂ) (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (m : ZMod d × ZMod d → ℂ) (hm : ∀ i, ‖m i‖ ≤ 1)
    (w : ℂ → ℂ) (L : ℝ≥0) (hw : ∀ z ∈ Metric.closedBall (0 : ℂ) 2, ‖w z‖ ≤ 1)
    (hl : LipschitzOnWith L w (Metric.closedBall 0 2)) :
    ‖native b d r s N m w - free d r s N m w‖ ≤
      280 * (1 + (L : ℝ)) * ((d : ℝ)*Real.sqrt (b.norm.natAbs : ℝ)/N) := by
  classical
  let D := (d : ℝ)*‖(b : ℂ)‖
  rw [← length_eq_sqrt] at hmesh ⊢
  change D ≤ N at hmesh
  have h1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hd) (one_le_length hb)
  have hD : 0 ≤ D := by linarith
  have hN : 0 < N := by linarith
  let R := 2*N+D
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨e,he⟩ := exists_matching b hb d hc
  let p (y : G) := b*(e.symm y).1
  have matched (y : G) : ∃ t : G, y = p y + d*t ∧ ‖(t : ℂ)‖ ≤ ‖(b : ℂ)‖ := by
    simpa only [p, Prod.mk.eta, Equiv.apply_symm_apply] using he (e.symm y).1 (e.symm y).2
  have near (y : G) : ‖(p y : ℂ) - (y : ℂ)‖ ≤ D := by
    obtain ⟨t,ht,hh⟩ := matched y
    have h := congrArg GaussianInt.toComplex ht
    rw [map_add, map_mul GaussianInt.toComplex (d : G) t, map_natCast] at h
    have eq : (p y : ℂ) - (y : ℂ) = -((d : ℂ)*(t : ℂ)) := by linear_combination -h
    rw [eq, norm_neg, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
  have res (y : G) : residue d (p y) = residue d y := by
    obtain ⟨t,ht,_⟩ := matched y
    exact (residue_shift d (p y) t).symm.trans (congrArg (residue d) ht).symm
  let F := test d r s N m w
  have hps : Function.support (fun y => F (p y)) ⊆ box R := by
    intro y hy
    apply mem_box_of_norm_le
    exact (norm_le_norm_add_norm_sub (p y : ℂ) (y : ℂ)).trans
      (add_le_add (norm_le_of_pass hr (test_pass hy)) (near y))
  have hys : Function.support F ⊆ box R := by
    intro y hy; exact mem_box_of_norm_le ((norm_le_of_pass hr (test_pass hy)).trans (by dsimp [R]; linarith))
  have hn := replicate_sum e (fun a => F (b*a)) _ (native_support b hb d r s hr N m w)
  have eq : native b d r s N m w - free d r s N m w =
      (∑ y ∈ box R, (F (p y) - F y)) / (N : ℂ)^2 := by
    change ((b.norm.natAbs : ℂ)*(∑ᶠ a, F (b*a)))/(N : ℂ)^2 - (∑ᶠ y, F y)/(N : ℂ)^2 = _
    rw [← sub_div, hn, finsum_eq_sum_of_support_subset _ hps, finsum_eq_sum_of_support_subset _ hys,
      sum_sub_distrib]
  have diff y (hy : y ∈ box R) : ‖F (p y)-F y‖ ≤
      (L : ℝ)*(D/N) + if y ∈ boundary r s R N D then 1 else 0 := by
    dsimp only [F, test]; rw [res, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hm _)).trans (masked_diff hr hs hN hD hy (near y) hw hl)
  have h7 : 2*R+1 ≤ 7*N := by dsimp [R]; linarith
  have h5 : 4*D+1 ≤ 5*D := by linarith
  have hsum : ‖∑ y ∈ box R, (F (p y)-F y)‖ ≤ (7*N)^2*((L : ℝ)*(D/N)) + 8*(7*N)*(5*D) := calc
    _ ≤ ∑ y ∈ box R, ‖F (p y)-F y‖ := norm_sum_le ..
    _ ≤ ∑ y ∈ box R, ((L : ℝ)*(D/N) + if y ∈ boundary r s R N D then 1 else 0) := sum_le_sum diff
    _ ≤ (2*R+1)^2*((L : ℝ)*(D/N)) + 8*(2*R+1)*(4*D+1) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole, filter_mem_eq_inter]
      exact add_le_add (mul_le_mul_of_nonneg_right (card_box hR) (by positivity))
        ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (card_boundary hr hs hR hD N))
    _ ≤ _ := by gcongr
  rw [eq, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  calc
    _ ≤ ((7*N)^2*((L : ℝ)*(D/N)) + 8*(7*N)*(5*D))/N^2 := div_le_div_of_nonneg_right hsum (sq_nonneg _)
    _ = (49*(L : ℝ)+280)*(D/N) := by field_simp; ring
    _ ≤ 280*(1+(L : ℝ))*(D/N) := by gcongr; linarith [L.coe_nonneg]

private lemma sum_bound {f : G → ℂ} {R : ℝ} (hR : 0 ≤ R) (hs : Function.support f ⊆ box R)
    (hf : ∀ y, ‖f y‖ ≤ 1) : ‖∑ᶠ y, f y‖ ≤ (2*R+1)^2 := by
  rw [finsum_eq_sum_of_support_subset _ hs]
  calc
    _ ≤ ∑ y ∈ box R, ‖f y‖ := norm_sum_le ..
    _ ≤ ∑ _y ∈ box R, (1 : ℝ) := sum_le_sum (fun y _ => hf y)
    _ ≤ _ := by simpa using card_box hR

/-- Native/free pivot comparison. Only the *lattice spacing* must fit in the
window; the period is unrestricted. The constant is absolute, in particular
independent of the orientations and of the periodic multiplier. -/
theorem native_free_bound (b : G) (hb : b ≠ 0) (d : ℕ) (hd : 0 < d) (hc : d.Coprime b.norm.natAbs)
    (N : ℝ) (hsize : Real.sqrt (b.norm.natAbs : ℝ) ≤ N)
    (r s : ℂ) (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (m : ZMod d × ZMod d → ℂ) (hm : ∀ i, ‖m i‖ ≤ 1)
    (w : ℂ → ℂ) (L : ℝ≥0) (hw : ∀ z ∈ Metric.closedBall (0 : ℂ) 2, ‖w z‖ ≤ 1)
    (hl : LipschitzOnWith L w (Metric.closedBall 0 2)) :
    ‖native b d r s N m w - free d r s N m w‖ ≤
      280 * (1 + (L : ℝ)) * ((d : ℝ)*Real.sqrt (b.norm.natAbs : ℝ)/N) := by
  by_cases hmesh : (d : ℝ)*Real.sqrt (b.norm.natAbs : ℝ) ≤ N
  · exact native_free_of_mesh b hb d hd hc N hmesh r s hr hs m hm w L hw hl
  let B := ‖(b : ℂ)‖
  rw [← length_eq_sqrt] at hsize hmesh ⊢
  change B ≤ N at hsize
  have h1 : 1 ≤ B := one_le_length hb
  have hB : 0 < B := by linarith
  have hN : 0 < N := by linarith
  have hq : (b.norm.natAbs : ℝ) = B^2 := by
    rw [GaussianInt.natCast_natAbs_norm, GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]
  let F := test d r s N m w
  have hf (y : G) : ‖F y‖ ≤ 1 := by
    by_cases hy : Pass r s N (y : ℂ)
    · simp only [F, test, masked, if_pos hy, norm_mul]
      exact mul_le_one₀ (hm _) (norm_nonneg _) (hw _ (scaled_mem hr hN hy))
    · simp [F, test, masked, hy]
  have ha : 2*(2*N/B)+1 ≤ 5*N/B := by
    calc
      _ = (4*N+B)/B := by field_simp; ring
      _ ≤ _ := by gcongr; linarith
  have hns := sum_bound (R := 2*N/B) (by positivity) (native_support b hb d r s hr N m w) (fun a => hf (b*a))
  have hn : ‖native b d r s N m w‖ ≤ 25 := calc
    _ = B^2 * ‖∑ᶠ a, F (b*a)‖ / N^2 := by
      simp only [native, F, norm_div, norm_mul, norm_pow, Complex.norm_natCast, hq, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hN]
    _ ≤ B^2*(5*N/B)^2/N^2 := by gcongr; exact hns.trans (by gcongr)
    _ = 25 := by field_simp; ring
  have hfs := sum_bound (R := 2*N) (by positivity) (free_support d r s hr N m w) hf
  have hf' : ‖free d r s N m w‖ ≤ 25 := calc
    _ = ‖∑ᶠ y, F y‖ / N^2 := by simp only [free, F, norm_div, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hN]
    _ ≤ (5*N)^2/N^2 := by gcongr; exact hfs.trans (by gcongr; linarith)
    _ = 25 := by field_simp; ring
  have hdN : 1 ≤ (d : ℝ)*‖(b : ℂ)‖/N := (one_le_div hN).mpr (le_of_not_ge hmesh)
  calc
    _ ≤ ‖native b d r s N m w‖ + ‖free d r s N m w‖ := norm_sub_le ..
    _ ≤ 25 + 25 := add_le_add hn hf'
    _ ≤ 280*(1+(L : ℝ))*1 := by linarith [L.coe_nonneg]
    _ ≤ _ := by gcongr

/-- The endpoint rotation `π / barπ` in the complex plane. -/
def rotation (p : G) : ℂ := (p : ℂ) / (star p : G)

lemma norm_rotation {p : G} (hp : p ≠ 0) : ‖rotation p‖ = 1 := by
  rw [rotation, norm_div, GaussianInt.toComplex_star, Complex.norm_conj, div_self]
  exact norm_ne_zero_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hp)

/-- Rotating the common pivot recovers the native endpoints; exchange `π,τ`
for the other endpoint. -/
lemma rotation_pivot (π τ a : G) (hπ : π ≠ 0) :
    rotation π * (((star π * star τ) * a : G) : ℂ) = ((a * π * star τ : G) : ℂ) := by
  have h : ((star π : G) : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr (by simpa using hπ)
  simp only [rotation, GaussianInt.toComplex_mul]; field_simp

/-- The fixed-pair specialization `Y = α barπ barτ`, `q = norm π * norm τ`.
The comparison itself does not require primality or angular separation. -/
theorem double_prime_pivot (π τ : G) (hπ : π ≠ 0) (hτ : τ ≠ 0) (d : ℕ) (hd : 0 < d)
    (hc : d.Coprime (π.norm.natAbs * τ.norm.natAbs)) (N : ℝ)
    (hsize : Real.sqrt ((π.norm.natAbs : ℝ) * τ.norm.natAbs) ≤ N)
    (m : ZMod d × ZMod d → ℂ) (hm : ∀ i, ‖m i‖ ≤ 1) (w : ℂ → ℂ) (L : ℝ≥0)
    (hw : ∀ z ∈ Metric.closedBall (0 : ℂ) 2, ‖w z‖ ≤ 1)
    (hl : LipschitzOnWith L w (Metric.closedBall 0 2)) :
    ‖native (star π * star τ) d (rotation π) (rotation τ) N m w -
      free d (rotation π) (rotation τ) N m w‖ ≤
      280 * (1+(L : ℝ)) * ((d : ℝ)*Real.sqrt ((π.norm.natAbs : ℝ)*τ.norm.natAbs)/N) := by
  have hq : (star π * star τ).norm.natAbs = π.norm.natAbs * τ.norm.natAbs := by
    simp [Zsqrtd.norm_mul, Zsqrtd.norm_conj, Int.natAbs_mul]
  simpa only [hq, Nat.cast_mul] using native_free_bound (star π * star τ) (by simp [hπ,hτ])
    d hd (hq.symm ▸ hc) N (by simpa only [hq, Nat.cast_mul] using hsize) _ _
    (norm_rotation hπ) (norm_rotation hτ) m hm w L hw hl

/-- A convenient power-saving specialization. On `N = P^32`, the subpower
parameters `d` and `1+L` are eventually at most `P`; norms of two primes in
`[P,2P]` give `√q ≤ 2P`. No limiting notation is needed. -/
theorem shell_power_bound (b : G) (hb : b ≠ 0) (d : ℕ) (hd : 0 < d) (hc : d.Coprime b.norm.natAbs)
    (P : ℝ) (hP : 2 ≤ P) (hq : Real.sqrt (b.norm.natAbs : ℝ) ≤ 2*P) (hdP : (d : ℝ) ≤ P)
    (r s : ℂ) (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (m : ZMod d × ZMod d → ℂ) (hm : ∀ i, ‖m i‖ ≤ 1)
    (w : ℂ → ℂ) (L : ℝ≥0) (hL : 1+(L : ℝ) ≤ P) (hw : ∀ z ∈ Metric.closedBall (0 : ℂ) 2, ‖w z‖ ≤ 1)
    (hl : LipschitzOnWith L w (Metric.closedBall 0 2)) :
    ‖native b d r s (P^32) m w - free d r s (P^32) m w‖ ≤ 560 / P^29 := by
  have hp : 0 < P := by linarith
  have hsiz : 2*P ≤ P^32 := calc
    _ ≤ P^2 := by nlinarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  calc
    _ ≤ _ := native_free_bound b hb d hd hc (P^32) (hq.trans hsiz) r s hr hs m hm w L hw hl
    _ ≤ 280*P*(P*(2*P)/P^32) := by gcongr
    _ = _ := by field_simp; ring

end
end P773PivotGrid
