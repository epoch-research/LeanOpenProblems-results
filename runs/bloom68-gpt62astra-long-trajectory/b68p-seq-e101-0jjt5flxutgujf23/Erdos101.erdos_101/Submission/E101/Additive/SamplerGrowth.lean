import Mathlib

/-! # Simultaneous scalar colors

A short chain of Ruzsa triangles controls every fixed scalar power. The
number of colors may depend on the side length. The set in which a color
collision puts *each digit* does not. Distinguish the iterated sumset
`j • X` (natural `j`) from scalar dilation by a real number.
-/
noncomputable section
open Finset
open scoped Classical Pointwise
namespace E101.Terminal.Sampler

variable {V : Type*} [AddCommGroup V]

/-- Fixed-order growth, in natural-number form. -/
theorem growth {X : Finset V} {K : ℕ} (hX : X.Nonempty) (hd : (X-X).card ≤ K*X.card) (a b : ℕ) :
    (a • X - b • X).card ≤ K^(a+b)*X.card := by
  have q : ((X-X).card : ℚ≥0) / X.card ≤ K := (div_le_iff₀ (Nat.cast_pos.mpr hX.card_pos)).2
    (by exact_mod_cast hd)
  have h : ((a • X-b • X).card : ℚ≥0) ≤ (K : ℚ≥0)^(a+b)*X.card :=
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hX X a b).trans (by gcongr)
  exact_mod_cast h

variable [Module ℝ V]

private theorem scale_diff (z : ℝ) (A B : Finset V) : z • A - z • B = z • (A-B) := by
  ext v; constructor
  · rintro h
    obtain ⟨_,ha,_,hb,rfl⟩ := mem_sub.mp h
    obtain ⟨a,ha',rfl⟩ := mem_smul_finset.mp ha
    obtain ⟨b,hb',rfl⟩ := mem_smul_finset.mp hb
    exact mem_smul_finset.mpr ⟨a-b,sub_mem_sub ha' hb',smul_sub ..⟩
  · rintro h
    obtain ⟨_,h',rfl⟩ := mem_smul_finset.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp h'
    simpa only [smul_sub] using sub_mem_sub (smul_mem_smul_finset (a := z) ha) (smul_mem_smul_finset (a := z) hb)

private theorem power_diff {t : ℝ} (ht : t ≠ 0) {X : Finset V} {K : ℕ}
    (hX : X.Nonempty) (hd : (X-X).card ≤ K*X.card) (hm : (X-t • X).card ≤ K*X.card) (r : ℕ) :
    ((t^r) • X-X).card ≤ K^(r+1)*X.card := by
  induction r with
  | zero => simpa using hd
  | succ r ih =>
    have e := ruzsa_triangle_inequality_sub_sub_sub (t • ((t^r) • X)) (t • X) X
    rw [card_smul_finset₀ ht,scale_diff,card_smul_finset₀ ht] at e
    rw [pow_succ',mul_smul]
    apply Nat.le_of_mul_le_mul_right (c := X.card) _ hX.card_pos
    exact e.trans ((Nat.mul_le_mul ih hm).trans_eq (by rw [pow_succ K (r+1)]; ring))

private theorem centers {t : ℝ} (ht : t ≠ 0) {X : Finset V} {K : ℕ}
    (hX : X.Nonempty) (hd : (X-X).card ≤ K*X.card) (hm : (X-t • X).card ≤ K*X.card) (r j : ℕ) :
    ∃ F : Finset V, F.card ≤ K^(r+j+2) ∧
      ∀ x ∈ X, ∃ c : F, j • ((t^r) • x) - (c : V) ∈ X-X := by
  let Y := (t^r) • X
  have nz := pow_ne_zero r ht
  have yc : Y.card = X.card := card_smul_finset₀ nz X
  have hy : Y.Nonempty := card_pos.mp (yc ▸ hX.card_pos)
  have yd : (Y-Y).card ≤ K*Y.card := by
    dsimp only [Y]; rw [scale_diff,card_smul_finset₀ nz,card_smul_finset₀ nz]; exact hd
  have yy : (Y+j • Y).card ≤ K^(j+1)*X.card := by
    simpa only [zero_nsmul,sub_zero,Nat.add_zero,succ_nsmul',yc] using growth hy yd (j+1) 0
  have jj : (j • Y+X).card ≤ K^(r+j+2)*X.card := by
    apply Nat.le_of_mul_le_mul_left (c := X.card) _ hX.card_pos
    have e := ruzsa_triangle_inequality_add_sub_add X Y (j • Y)
    rw [yc,add_comm X] at e
    refine e.trans ((Nat.mul_le_mul (power_diff ht hX hd hm r) yy).trans_eq ?_)
    rw [show r+j+2=r+1+(j+1) by omega,pow_add K (r+1)]; ring
  obtain ⟨F,_,small,cover⟩ := ruzsa_covering_add (A := j • Y) hX (K := (K^(r+j+2) : ℕ)) (by exact_mod_cast jj)
  refine ⟨F,by exact_mod_cast small,?_⟩
  intro x hx
  obtain ⟨c,hc,z,hz,e⟩ := mem_add.mp (cover (nsmul_mem_nsmul (smul_mem_smul_finset hx)))
  exact ⟨⟨c,hc⟩,by simpa [←e] using hz⟩

/-- Threshold for a collision; this, unlike the density loss, grows with `L`. -/
def colors (K d L : ℕ) := ∏ p : Fin d × Fin L, K^(p.1.val+p.2.val+2)

/-- One nonzero physical vector works simultaneously for all digits and powers. -/
theorem scalar_collision {t : ℝ} (ht : t ≠ 0) {X : Finset V} {K : ℕ}
    (hX : X.Nonempty) (hd : (X-X).card ≤ K*X.card) (hm : (X-t • X).card ≤ K*X.card)
    (d L : ℕ) (many : colors K d L < X.card) :
    ∃ g : V, g ≠ 0 ∧ ∀ (r : Fin d) (j : Fin L), j.val • ((t^r.val) • g) ∈ (X-X)-(X-X) := by
  choose F hF hcover using fun p : Fin d × Fin L => centers ht hX hd hm p.1.val p.2.val
  choose color hc using fun (x : X) (p : Fin d × Fin L) => hcover p x.val x.property
  have few : Fintype.card ((p : Fin d × Fin L) → F p) ≤ colors K d L := by
    simp only [colors,Fintype.card_pi,Fintype.card_coe]; exact prod_le_prod' fun p _ => hF p
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt color
    (few.trans_lt (by simpa only [Fintype.card_coe] using many))
  refine ⟨a.val-b.val,sub_ne_zero.mpr fun h => ne (Subtype.ext h),fun r j => ?_⟩
  have e := congrArg Subtype.val (congrFun eq (r,j))
  simpa only [smul_sub,e,sub_sub_sub_cancel_right] using sub_mem_sub (hc a (r,j)) (hc b (r,j))

end E101.Terminal.Sampler
