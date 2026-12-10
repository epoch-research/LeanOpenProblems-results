import Submission.NonFano.LatinBase

/-! # The finite group of rounded words -/

noncomputable section

namespace NonFano.Latin

open Finset

variable {q : ℕ} {D : RoundData q}

private abbrev Word (D : RoundData q) := ↥(words D)

private lemma pair_word {a b : Perm q} (ha : a ∈ D.A) (hb : b ∈ D.A) :
    a * b⁻¹ ∈ words D :=
  mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩

private def unitWord (hq : 0 < q) (D : RoundData q) : Word D := ⟨1, by
  have hlarge := D.large
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < D.A.card by omega)
  simpa using pair_word ha ha⟩

private def invWord (u : Word D) : Word D := ⟨u.val⁻¹, by
  obtain ⟨⟨a, b⟩, hab, he⟩ := mem_image.mp u.property
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  rw [← he]
  simpa using pair_word hb ha⟩

private lemma pd_inv_eq (a b : Perm q) : pd a⁻¹ b⁻¹ = pd a b := calc
  pd a⁻¹ b⁻¹ = pd (a * a⁻¹) (a * b⁻¹) := (pd_mul_left a _ _).symm
  _ = pd ((a * a⁻¹) * b) ((a * b⁻¹) * b) := (pd_mul_right b _ _).symm
  _ = pd a b := by simp [pd_symm b a]

private lemma pd_product (a b c d : Perm q) : pd (a * b) (c * d) ≤ pd a c + pd b d := by
  simpa only [pd_mul_left, pd_mul_right] using pd_triangle (a * b) (c * b) (c * d)

private lemma pd_path (a b c d : Perm q) : pd a d ≤ pd a b + pd b c + pd c d := by
  linarith only [pd_triangle a b d, pd_triangle b c d]

/-- The small-distance side of the gap gives a stronger bound than the class cutoff. -/
private lemma close_of_related (hW : WordFacts D) (u v : Word D)
    (h : pd u.val v.val < (1 : ℝ) / 3) : pd u.val v.val ≤ (1 : ℝ) / 10 := by
  rcases hW.gap _ u.property _ v.property with hnear | hfar
  · exact hnear
  · linarith

private def wordSetoid (hW : WordFacts D) : Setoid (Word D) where
  r u v := pd u.val v.val < (1 : ℝ) / 3
  iseqv := {
    refl := fun u => by simp
    symm := fun {u v} h => by simpa only [pd_symm v.val u.val] using h
    trans := fun {u v w} huv hvw => by
      have h₁ := close_of_related hW u v huv
      have h₂ := close_of_related hW v w hvw
      linarith only [h₁, h₂, pd_triangle u.val v.val w.val] }

private abbrev Classes (hW : WordFacts D) := Quotient (wordSetoid hW)

private def project (hW : WordFacts D) (u : Word D) : Classes hW := Quotient.mk _ u

private lemma project_eq (hW : WordFacts D) (u v : Word D) :
    project hW u = project hW v ↔ pd u.val v.val < (1 : ℝ) / 3 := Quotient.eq

private def roundWord (hW : WordFacts D) (u v : Word D) : Word D :=
  let h := hW.round _ u.property _ v.property
  ⟨h.choose, h.choose_spec.1⟩

private lemma round_spec (hW : WordFacts D) (u v : Word D) :
    pd (u.val * v.val) (roundWord hW u v).val ≤ (1 : ℝ) / 20 :=
  (hW.round _ u.property _ v.property).choose_spec.2

/-- Changing representatives costs at most `1/10` per factor and `1/20` per rounding. -/
private lemma round_compatible (hW : WordFacts D) (u u' v v' : Word D)
    (hu : pd u.val u'.val < (1 : ℝ) / 3) (hv : pd v.val v'.val < (1 : ℝ) / 3) :
    pd (roundWord hW u v).val (roundWord hW u' v').val < (1 : ℝ) / 3 := by
  have ht := pd_path (roundWord hW u v).val (u.val * v.val) (u'.val * v'.val)
    (roundWord hW u' v').val
  rw [pd_symm (roundWord hW u v).val (u.val * v.val)] at ht
  linarith only [ht, round_spec hW u v, round_spec hW u' v', pd_product u.val v.val u'.val v'.val,
    close_of_related hW u u' hu, close_of_related hW v v' hv]

private lemma round_bound (hW : WordFacts D) (u v : Word D) (a b : Perm q) :
    pd (a * b) (roundWord hW u v).val ≤ pd a u.val + pd b v.val + (1 : ℝ) / 20 :=
  (pd_triangle _ (u.val * v.val) _).trans
    (add_le_add (pd_product a b u.val v.val) (round_spec hW u v))

/-- Both bracketings round to within `1/10` of the same permutation product. -/
private lemma round_assoc (hW : WordFacts D) (u v w : Word D) :
    project hW (roundWord hW (roundWord hW u v) w) =
      project hW (roundWord hW u (roundWord hW v w)) := by
  apply (project_eq hW _ _).2
  have hl := round_bound hW (roundWord hW u v) w (u.val * v.val) w.val
  have hr := round_bound hW u (roundWord hW v w) u.val (v.val * w.val)
  simp only [pd_self, add_zero, zero_add, mul_assoc] at hl hr
  have ht := pd_triangle (roundWord hW (roundWord hW u v) w).val (u.val * (v.val * w.val))
    (roundWord hW u (roundWord hW v w)).val
  rw [pd_symm (roundWord hW (roundWord hW u v) w).val (u.val * (v.val * w.val))] at ht
  linarith only [hl, hr, ht, round_spec hW u v, round_spec hW v w]

private lemma round_exact (hW : WordFacts D) (u v w : Word D) (hp : u.val * v.val = w.val) :
    project hW (roundWord hW u v) = project hW w := by
  apply (project_eq hW _ _).2
  rw [pd_symm]
  have h := round_spec hW u v
  rw [hp] at h
  linarith

@[instance_reducible] private def roundGroup (hq : 0 < q) (hW : WordFacts D) : Group (Classes hW) where
  mul := Quotient.map₂ (roundWord hW) (fun u u' hu v v' hv => round_compatible hW u u' v v' hu hv)
  one := project hW (unitWord hq D)
  inv := Quotient.map invWord (by
    intro u v h
    change pd u.val⁻¹ v.val⁻¹ < (1 : ℝ) / 3
    rwa [pd_inv_eq])
  mul_assoc x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    exact round_assoc hW
  one_mul x := by
    refine Quotient.inductionOn x ?_
    exact fun u => round_exact hW (unitWord hq D) u u (one_mul u.val)
  mul_one x := by
    refine Quotient.inductionOn x ?_
    exact fun u => round_exact hW u (unitWord hq D) u (mul_one u.val)
  inv_mul_cancel x := by
    refine Quotient.inductionOn x ?_
    exact fun u => round_exact hW (invWord u) u (unitWord hq D) (inv_mul_cancel u.val)

private def letterWord (hW : WordFacts D) (a : D.A) : Word D :=
  let h := hW.embed _ a.property
  ⟨h.choose, h.choose_spec.1⟩

private lemma letter_spec (hW : WordFacts D) (a : D.A) :
    pd a.val (letterWord hW a).val ≤ (1 : ℝ) / 50 :=
  (hW.embed _ a.property).choose_spec.2

private lemma letter_injective (hW : WordFacts D) :
    Function.Injective (fun a : D.A => project hW (letterWord hW a)) := by
  intro a b hab
  apply Subtype.ext
  by_contra hne
  have hs := D.sep _ (D.sub a.property) _ (D.sub b.property) hne
  have he := (project_eq hW _ _).1 hab
  have ht := pd_path a.val (letterWord hW a).val (letterWord hW b).val b.val
  rw [pd_symm (letterWord hW b).val b.val] at ht
  linarith only [hs, he, ht, letter_spec hW a, letter_spec hW b]

private lemma letter_square (hW : WordFacts D) (a : D.A) :
    pd (roundWord hW (letterWord hW a) (letterWord hW a)).val 1 < (1 : ℝ) / 3 := by
  have hb := round_bound hW (letterWord hW a) (letterWord hW a) a.val a.val
  have ht := pd_triangle (roundWord hW (letterWord hW a) (letterWord hW a)).val (a.val * a.val) 1
  rw [pd_symm _ (a.val * a.val)] at ht
  linarith only [ht, hb, letter_spec hW a, D.invol _ a.property]

/-- Choose a representative of each class. Its nearby pairs cannot occur for another class:
otherwise the two representatives would be within `2/10` and hence equivalent. -/
private lemma upper_card (hq : 0 < q) (hW : WordFacts D) [Fintype (Classes hW)] :
    4 * Fintype.card (Classes hW) ≤ 5 * q := by
  let pairs (c : Classes hW) := (D.A ×ˢ D.A).filter fun p => pd c.out.val (p.1 * p.2⁻¹) ≤ 1 / 10
  have hsize (c : Classes hW) : 4 * q ≤ 5 * (pairs c).card := hW.repr _ c.out.property
  have hd : (↑(univ : Finset (Classes hW)) : Set (Classes hW)).PairwiseDisjoint pairs := by
    intro x _ y _ hxy
    apply disjoint_left.mpr
    intro p hx hy
    have ex := (mem_filter.mp hx).2
    have ey := (mem_filter.mp hy).2
    have ht := pd_triangle x.out.val (p.1 * p.2⁻¹) y.out.val
    rw [pd_symm (p.1 * p.2⁻¹) y.out.val] at ht
    apply hxy
    calc
      x = project hW x.out := x.out_eq.symm
      _ = project hW y.out := (project_eq hW _ _).2 (by linarith only [ex, ey, ht])
      _ = y := y.out_eq
  have hsub : univ.biUnion pairs ⊆ D.A ×ˢ D.A :=
    biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hA : D.A.card ≤ q := (card_le_card D.sub).trans D.cardP
  refine Nat.le_of_mul_le_mul_right ?_ hq
  calc
    (4 * Fintype.card (Classes hW)) * q = ∑ _c : Classes hW, 4 * q := by
      simp [mul_comm, mul_assoc]
    _ ≤ ∑ c : Classes hW, 5 * (pairs c).card := sum_le_sum fun c _ => hsize c
    _ = 5 * (univ.biUnion pairs).card := by rw [card_biUnion hd, mul_sum]
    _ ≤ 5 * (D.A ×ˢ D.A).card := Nat.mul_le_mul_left 5 (card_le_card hsub)
    _ ≤ (5 * q) * q := by
      rw [card_product, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 5 (Nat.mul_le_mul hA hA)

open scoped Classical in
/-- Rounding the short words produces a finite group in the stated size window,
with strictly more than three quarters of its elements squaring to the identity. -/
theorem round_to_finite_group {q : ℕ} (hq : 0 < q) (D : RoundData q) (hW : WordFacts D) :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ),
      4 * q ≤ 5 * Fintype.card Γ ∧ 4 * Fintype.card Γ ≤ 5 * q ∧
        3 * Fintype.card Γ < 4 * (Finset.univ.filter (fun x : Γ => x * x = 1)).card := by
  let grp : Group (Classes hW) := roundGroup hq hW
  let ft : Fintype (Classes hW) := Fintype.ofFinite (Classes hW)
  let invols := Finset.univ.filter (fun x : Classes hW => x * x = 1)
  have hmem (a : D.A) : project hW (letterWord hW a) ∈ invols := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact (project_eq hW _ (unitWord hq D)).2 (letter_square hW a)
  have hI : D.A.card ≤ invols.card := by
    apply card_le_card_of_injective (f := fun a => (⟨_, hmem a⟩ : ↥invols))
    intro a b h
    exact letter_injective hW (congrArg Subtype.val h)
  have htotal := invols.card_le_univ
  have hlarge := D.large
  have hupper := upper_card hq hW
  refine ⟨Classes hW, grp, ft, ?_, hupper, ?_⟩
  · omega
  · -- The two filters may use different decision procedures for equality in the quotient.
    convert (show 3 * Fintype.card (Classes hW) < 4 * invols.card by omega) using 1
    congr

end NonFano.Latin
