import Submission.Bright

/-! # Signed lines and the Gram formula for a hyperbolic block -/

noncomputable section
namespace Erdos1083.Pivot
open Module

variable {I K : Type} [Field K] {F : Subfield K} {B : LinearMap.BilinForm K (I → K)}
    {W : Plane I K} {a b e f : I → K}

structure UnitIn (F : Subfield K) (B : LinearMap.BilinForm K (I → K))
    (W : Plane I K) (e : I → K) : Prop where
  mem : e ∈ W
  ov : Over F e
  sq : B e e = 1 ∨ B e e = -1

structure PairIn (F : Subfield K) (B : LinearMap.BilinForm K (I → K))
    (W : Plane I K) (e f : I → K) : Prop where
  em : e ∈ W
  fm : f ∈ W
  eo : Over F e
  fo : Over F f
  ee : B e e = 1
  ff : B f f = -1
  ef : B e f = 0

/-- Negative of the two-by-two Gram determinant. -/
def disc (B : LinearMap.BilinForm K (I → K)) (a b : I → K) :=
  B a b ^ 2 - B a a * B b b

/-- Numerator of the contribution to the pairing, with denominator `disc`. -/
def numer (B : LinearMap.BilinForm K (I → K)) (a b x y : I → K) :=
  B a b * B x a * B y b + B a b * B x b * B y a -
    B b b * B x a * B y a - B a a * B x b * B y b

def Represents (F : Subfield K) (B : LinearMap.BilinForm K (I → K))
    (W : Plane I K) (a b : I → K) : Prop :=
  ∃ e f, PairIn F B W e f ∧ ∀ x y,
    (B x e * B y e - B x f * B y f) * disc B a b = numer B a b x y

/-- Exchange the vectors and add a multiple of the new first vector to the second.
Both polynomials are unchanged. -/
private lemma shear (hs : B.IsSymm) (a b : I → K) (t : K) :
    disc B b (a + t • b) = disc B a b ∧
    ∀ x y, numer B b (a + t • b) x y = numer B a b x y := by
  constructor
  · simp only [disc, B.add_left, B.add_right, B.smul_left, B.smul_right, hs.eq b a]
    ring
  · intro x y
    simp only [numer, B.add_left, B.add_right, B.smul_left, B.smul_right, hs.eq b a]
    ring

private lemma disc_smul (B : LinearMap.BilinForm K (I → K)) (a b : I → K) (r s : K) :
    disc B (r • a) (s • b) = (r*s)^2 * disc B a b := by
  simp only [disc, B.smul_left, B.smul_right]
  ring

private lemma numer_smul (B : LinearMap.BilinForm K (I → K)) (a b x y : I → K) (r s : K) :
    numer B (r • a) (s • b) x y = (r*s)^2 * numer B a b x y := by
  simp only [numer, B.smul_left, B.smul_right]
  ring

private lemma represents_smul {r s : K} (h : r * s ≠ 0) :
    Represents F B W (r • a) (s • b) ↔ Represents F B W a b := by
  have cancel (x y z : K) : x * ((r*s)^2 * y) = (r*s)^2 * z ↔ x * y = z := by
    rw [mul_left_comm]
    exact ⟨mul_left_cancel₀ (pow_ne_zero _ h), congrArg _⟩
  simp only [Represents, disc_smul, numer_smul, cancel]

variable [LinearOrder K] [IsStrictOrderedRing K]

lemma normalize (hF : Euclid F) (hb : BOver F B) (ha : a ∈ W) (hao : Over F a)
    (h : B a a ≠ 0) : ∃ r : K, r ≠ 0 ∧ UnitIn F B W (r • a) := by
  have hmem : |B a a| ∈ F := by
    rcases le_total 0 (B a a) with hp | hn
    · rw [abs_of_nonneg hp]; exact hb _ _ hao hao
    · rw [abs_of_nonpos hn]; exact F.neg_mem (hb _ _ hao hao)
  obtain ⟨r, hr, hr2⟩ := hF.rootF _ hmem (abs_nonneg _)
  have hn : |B a a| ≠ 0 := abs_ne_zero.mpr h
  have hr0 : r ≠ 0 := fun h0 => hn (by rw [← hr2, h0, sq, zero_mul])
  refine ⟨r⁻¹, inv_ne_zero hr0, W.smul_mem _ ha, fun i => F.mul_mem (F.inv_mem hr) (hao i),
    (abs_eq zero_le_one).mp ?_⟩
  rw [B.smul_left, B.smul_right, ← mul_assoc, ← sq, inv_pow, hr2, abs_mul, abs_inv,
    abs_abs, inv_mul_cancel₀ hn]

/-- Polarization gives an anisotropic vector using only scalars from `F`. -/
lemma shift (hs : B.IsSymm) (F : Subfield K) (h : B a a ≠ 0 ∨ B a b ≠ 0) :
    ∃ t ∈ F, B (a + t • b) (a + t • b) ≠ 0 := by
  rcases h with h | h
  · exact ⟨0, F.zero_mem, by simpa⟩
  by_cases hp : B (a + (1 : K) • b) (a + (1 : K) • b) = 0
  · refine ⟨-1, F.neg_mem F.one_mem, ?_⟩
    intro hn
    simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, hs.eq b a] at hp hn
    apply h
    linarith only [hp, hn]
  · exact ⟨1, F.one_mem, hp⟩

private lemma signed_pair (hs : B.IsSymm) (he : UnitIn F B W e) (hf : UnitIn F B W f)
    (hef : B e f = 0) (hd : 0 < disc B e f) : Represents F B W e f := by
  rcases he.sq with ee | ee <;> rcases hf.sq with ff | ff
  · norm_num [disc, ee, ff, hef] at hd
  · refine ⟨e, f, ⟨he.mem, hf.mem, he.ov, hf.ov, ee, ff, hef⟩, ?_⟩
    intro x y
    simp only [disc, numer, ee, ff, hef]
    ring
  · refine ⟨f, e, ⟨hf.mem, he.mem, hf.ov, he.ov, ff, ee, (hs.eq f e).trans hef⟩, ?_⟩
    intro x y
    simp only [disc, numer, ee, ff, hef]
    ring
  · norm_num [disc, ee, ff, hef] at hd

private lemma orthogonal_pair (hF : Euclid F) (hb : BOver F B) (hs : B.IsSymm)
    (ha : a ∈ W) (hb' : b ∈ W) (hao : Over F a) (hbo : Over F b)
    (hab : B a b = 0) (hd : 0 < disc B a b) : Represents F B W a b := by
  have ha0 : B a a ≠ 0 := fun h => by simp [disc, hab, h] at hd
  have hb0 : B b b ≠ 0 := fun h => by simp [disc, hab, h] at hd
  obtain ⟨r, hr, he⟩ := normalize hF hb ha hao ha0
  obtain ⟨s, hs', hf⟩ := normalize hF hb hb' hbo hb0
  have hn := mul_ne_zero hr hs'
  apply (represents_smul hn).mp
  apply signed_pair hs he hf
  · rw [B.smul_left, B.smul_right, hab, mul_zero, mul_zero]
  · rw [disc_smul]; exact mul_pos (sq_pos_of_ne_zero hn) hd

/-- Orthogonalize over the small field, but calculate the contribution in the
original scaled vectors. The two scaling factors need not belong to `F`. -/
lemma make_pair (hF : Euclid F) (hb : BOver F B) (hs : B.IsSymm)
    (ha : a ∈ W) (hb' : b ∈ W) (hao : Over F a) (hbo : Over F b)
    {r s : K} (hd : 0 < disc B (r • a) (s • b)) : Represents F B W (r • a) (s • b) := by
  rw [disc_smul] at hd
  have hn : r * s ≠ 0 := fun h => by simp [h] at hd
  apply (represents_smul hn).mpr
  have hpos : 0 < disc B a b := pos_of_mul_pos_right hd (sq_nonneg _)
  have hne : B a a ≠ 0 ∨ B a b ≠ 0 := by
    by_contra! h
    simp [disc, h.1, h.2] at hpos
  obtain ⟨t, ht, hp0⟩ := shift hs F hne
  let p := a + t • b
  have hp : p ∈ W := W.add_mem ha (W.smul_mem _ hb')
  have hpo : Over F p := fun i => F.add_mem (hao i) (F.mul_mem ht (hbo i))
  let u := -(B p b / B p p)
  have hu : u ∈ F := F.neg_mem (F.div_mem (hb _ _ hpo hbo) (hb _ _ hpo hpo))
  let q := b + u • p
  have hq : q ∈ W := W.add_mem hb' (W.smul_mem _ hp)
  have hqo : Over F q := fun i => F.add_mem (hbo i) (F.mul_mem hu (hpo i))
  have hpq : B p q = 0 := by
    change B p p ≠ 0 at hp0
    rw [show q = b + u • p from rfl, B.add_right, B.smul_right]
    dsimp only [u]
    rw [neg_mul, div_mul_cancel₀ _ hp0, add_neg_cancel]
  have h₁ := shear hs a b t
  have h₂ := shear hs b p u
  have hd' : disc B p q = disc B a b := h₂.1.trans h₁.1
  obtain ⟨e, f, h, hxy⟩ := orthogonal_pair hF hb hs hp hq hpo hqo hpq (hd'.symm ▸ hpos)
  refine ⟨e, f, h, fun x y => ?_⟩
  rw [← hd', hxy]
  exact (h₂.2 x y).trans (h₁.2 x y)

end Erdos1083.Pivot
