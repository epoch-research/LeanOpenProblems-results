import Mathlib

/-! # The finite sampling law of prime-pair integer frames

Each ordered pair from the short pool is equally likely. The first long radius is
row-dependent, exactly `S / (m*n)`; both signed integer long intervals are closed.
The support uses one row per quadruple: there is no multiplicity hidden in its weight.
-/
namespace Erdos773.FlatLaw
open Finset

abbrev Row := (ℕ × ℕ) × (ℤ × ℤ)
noncomputable def box (R : ℕ) : Finset ℤ := Finset.Icc (-(R : ℤ)) R
noncomputable def support (P : Finset ℕ) (S V : ℕ) : Finset Row :=
  (P ×ˢ P).biUnion fun p => ({p} : Finset _) ×ˢ (box (S / (p.1*p.2)) ×ˢ box V)
noncomputable def weight (P : Finset ℕ) (S V : ℕ) (u : Row) : ℝ :=
  1 / ((P.card : ℝ)^2 * (2 * ((S / (u.1.1*u.1.2) : ℕ) : ℝ) + 1) * (2*(V:ℝ)+1))
def z (u : Row) : Fin 4 → ℤ := ![(u.1.1:ℤ)*u.2.1+(u.1.2:ℤ)*u.2.2,
  (u.1.2:ℤ)*u.2.1-(u.1.1:ℤ)*u.2.2,(u.1.1:ℤ)*u.2.1-(u.1.2:ℤ)*u.2.2,
  (u.1.2:ℤ)*u.2.1+(u.1.1:ℤ)*u.2.2]
theorem sum_support {A : Type*} [AddCommMonoid A] (P : Finset ℕ) (S V : ℕ) (f : Row → A) :
    ∑ u ∈ support P S V, f u =
      ∑ m ∈ P, ∑ n ∈ P, ∑ t ∈ box (S / (m*n)), ∑ h ∈ box V, f ((m,n),(t,h)) := by
  classical
  unfold support
  rw [Finset.sum_biUnion]
  · simp only [Finset.sum_product, Finset.sum_singleton]
  · intro x _ y _ hxy
    exact Finset.disjoint_left.mpr fun u hu hv => hxy ((Finset.mem_singleton.mp
      (Finset.mem_product.mp hu).1).symm.trans (Finset.mem_singleton.mp (Finset.mem_product.mp hv).1))
theorem card_box (R : ℕ) : (box R).card = 2*R+1 := by
  rw [box, Int.card_Icc]; omega

@[simp] theorem mem_box {R : ℕ} {t : ℤ} : t ∈ box R ↔ |t| ≤ (R : ℤ) :=
  mem_Icc.trans abs_le.symm

@[simp] theorem mem_support {P : Finset ℕ} {S V : ℕ} {u : Row} :
    u ∈ support P S V ↔ u.1.1 ∈ P ∧ u.1.2 ∈ P ∧
      u.2.1 ∈ box (S/(u.1.1*u.1.2)) ∧ u.2.2 ∈ box V := by
  rcases u with ⟨⟨m,n⟩,t,h⟩
  simp only [support, mem_biUnion, mem_product, Prod.exists, mem_singleton]
  constructor
  · rintro ⟨a,b,hab,he,ht,hh⟩
    cases he
    exact ⟨hab.1,hab.2,ht,hh⟩
  · rintro ⟨hm,hn,ht,hh⟩
    exact ⟨_,_,⟨hm,hn⟩,rfl,ht,hh⟩

theorem weight_nonneg (P : Finset ℕ) (S V : ℕ) (u : Row) : 0 ≤ weight P S V u := by
  unfold weight; positivity

theorem sum_weight {P : Finset ℕ} (hP : P.Nonempty) (S V : ℕ) :
    (∑ u ∈ support P S V, weight P S V u) = 1 := by
  have hJ : (P.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr hP.card_pos).ne'
  rw [sum_support]
  have hh (m n : ℕ) : (∑ t ∈ box (S/(m*n)), ∑ h ∈ box V,
      weight P S V ((m,n),(t,h))) = 1 / (P.card:ℝ)^2 := by
    simp only [weight, sum_const, nsmul_eq_mul, card_box, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, Nat.cast_ofNat]
    field_simp [hJ]
  simp only [hh, sum_const, nsmul_eq_mul]
  field_simp

theorem equal_norm (u : Row) : z u 0 ^ 2 + z u 1 ^ 2 = z u 2 ^ 2 + z u 3 ^ 2 := by
  dsimp [z]; ring

/-- On the matching scales `S=2M(ML), V=L`, each signed argument has size at
most `6ML`. This is deliberately uniform including all rounded boundary rows. -/
theorem z_bound {P : Finset ℕ} {M L : ℕ} (hM : 0 < M)
    (hp : ∀ p ∈ P, M ≤ p ∧ p ≤ 2*M) {u : Row}
    (hu : u ∈ support P (2*M*(M*L)) L) (i : Fin 4) :
    |z u i| ≤ (6*(M*L):ℕ) := by
  rcases u with ⟨⟨m,n⟩,t,h⟩
  obtain ⟨hm,hn,ht,hh⟩ := mem_support.mp hu
  obtain ⟨hm₁,hm₂⟩ := hp m hm
  obtain ⟨hn₁,hn₂⟩ := hp n hn
  have hlow : M*M ≤ m*n := Nat.mul_le_mul hm₁ hn₁
  have hM0 := Nat.mul_pos hM hM
  have hw : 2*M*(M*L)/(m*n) ≤ 2*L := calc
    _ ≤ 2*M*(M*L)/(M*M) := Nat.div_le_div_left hlow hM0
    _ = _ := by rw [show 2*M*(M*L) = 2*L*(M*M) by ring, Nat.mul_div_cancel _ hM0]
  have ht' : |t| ≤ ((2*L:ℕ) : ℤ) := (mem_box.mp ht).trans (by exact_mod_cast hw)
  have hh' : |h| ≤ (L:ℤ) := mem_box.mp hh
  have mul_bnd (a R : ℕ) (b : ℤ) (ha : a ≤ 2*M) (hb : |b| ≤ (R:ℤ)) :
      |(a:ℤ)*b| ≤ (2*M*R:ℕ) := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    push_cast
    gcongr
    exact_mod_cast ha
  have hmt := mul_bnd m (2*L) t hm₂ ht'
  have hnt := mul_bnd n (2*L) t hn₂ ht'
  have hmh := mul_bnd m L h hm₂ hh'
  have hnh := mul_bnd n L h hn₂ hh'
  have htot : (((2*M*(2*L):ℕ):ℤ) + ((2*M*L:ℕ):ℤ)) = ((6*(M*L):ℕ):ℤ) := by push_cast; ring
  fin_cases i <;> dsimp [z]
  · exact (abs_add_le ..).trans ((add_le_add hmt hnh).trans_eq htot)
  · exact (abs_sub ..).trans ((add_le_add hnt hmh).trans_eq htot)
  · exact (abs_sub ..).trans ((add_le_add hmt hnh).trans_eq htot)
  · exact (abs_add_le ..).trans ((add_le_add hnt hmh).trans_eq htot)

end Erdos773.FlatLaw
