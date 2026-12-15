import Submission.Cu.Base

/-! Independent coordinates of distinct centers and the two-valued coordinate of their vertex. -/

noncomputable section
namespace Erdos104.Cu.Splice

variable {K L : Type} [Field K] [Field L]

section
variable [CharZero L]

def Kills (F : Type) [Field F] [Algebra F L] (D : Derivation ℚ L L) : Prop :=
  ∀ c : F, D (algebraMap F L c) = 0

def Over (F : Type) [Field F] [Algebra F L] (x z : L) : Prop :=
  ∀ D : Derivation ℚ L L, Kills F D → D x = 0 → D z = 0

def Apart (F : Type) [Field F] [Algebra F L] (x y : L) : Prop :=
  ∃ D : Derivation ℚ L L, Kills F D ∧ D x = 0 ∧ D y = 1

theorem apart_of_ne {F : Type} [Field F] [Algebra F L] {x y : L}
    (D : Derivation ℚ L L) (h : Kills F D) (hx : D x = 0) (hy : D y ≠ 0) : Apart F x y := by
  refine ⟨(D y)⁻¹ • D, fun c ↦ ?_, ?_, ?_⟩
  · rw [Derivation.smul_apply, h, smul_zero]
  · rw [Derivation.smul_apply, hx, smul_zero]
  · rw [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy]

variable {k : Subfield K} [Algebra k L]

theorem map_over (f : K →ₐ[k] L) {x z : K} (hz : Alg (Adj k {x}) z) :
    Over k (f x) (f z) := by
  let A := Adj k {x}
  let B := A.map f.toRingHom
  let e : A →+* B := (f.toRingHom.comp A.subtype).codRestrict B
    (fun t ↦ Subfield.mem_map.mpr ⟨t, t.2, rfl⟩)
  have hz' : Alg B (f z) := hz.ringHom_of_comp_eq e f e.injective rfl
  intro D hD hx
  apply (alg_iff_der B _).mp hz' D
  rintro _ ⟨u, hu, rfl⟩
  change D (f u) = 0
  induction hu using Subfield.closure_induction with
  | mem u hu =>
    rcases hu with hu | hu
    · change D (f (algebraMap k K ⟨u, hu⟩)) = 0
      rw [f.commutes, hD]
    · rw [Set.mem_singleton_iff.mp hu, hx]
  | one => rw [map_one, D.map_one_eq_zero]
  | add _ _ _ _ h g => rw [map_add, map_add, h, g, add_zero]
  | neg _ _ h => rw [map_neg, map_neg, h, neg_zero]
  | inv _ _ h => rw [map_inv₀, D.leibniz_inv, h, smul_zero]
  | mul _ _ _ _ h g => rw [map_mul, D.leibniz, h, g, smul_zero, smul_zero, add_zero]

end

variable {a b p : Pt K}

/-- The sign to be chosen when gluing the two embeddings. -/
def branch (a b p : Pt K) : K := (2 * (p.1 - a.1) - (b.1 - a.1)) * (b.2 - a.2)

def delta (a b : Pt K) : K := (b.1 - a.1) * (b.2 - a.2)

theorem inc_eq (ha : onC a p) : p.2 = a.2 + (p.1 - a.1)⁻¹ := by
  rw [inv_eq_of_mul_eq_one_right ha]; ring

theorem ne_snd (ha : onC a p) (hb : onC b p) (hne : a ≠ b) : b.2 - a.2 ≠ 0 := by
  intro h
  have h' := sub_eq_zero.mp h
  unfold onC at ha hb
  rw [h'] at hb
  have h0 : p.2 - a.2 ≠ 0 := right_ne_zero_of_mul_eq_one ha
  exact hne (Prod.ext (sub_right_inj.mp (mul_right_cancel₀ h0 (ha.trans hb.symm))) h'.symm)

theorem branch_sq (ha : onC a p) (hb : onC b p) :
    branch a b p ^ 2 = delta a b ^ 2 - 4 * delta a b := by
  unfold onC at ha hb
  let u := p.1 - a.1
  let v := p.2 - a.2
  let m := b.1 - a.1
  let n := b.2 - a.2
  have e : u * n + m * v = m * n := by
    dsimp only [u, v, m, n]; linear_combination ha - hb
  change u * v = 1 at ha
  change ((2 * u - m) * n) ^ 2 = (m * n) ^ 2 - 4 * (m * n)
  linear_combination 4 * u * n * e - 4 * m * n * ha

variable [CharZero K] {k : Subfield K}

theorem witness {z : K} (hz : ¬ Alg k z) :
    ∃ D : Derivation ℚ K K, Kills k D ∧ D z ≠ 0 := by
  have h := mt (alg_iff_der k z).mpr hz
  push Not at h
  obtain ⟨D, hD, hn⟩ := h
  exact ⟨D, fun c ↦ hD c c.2, hn⟩

private theorem free (hp : plane k p) (x : K) :
    ∃ D : Derivation ℚ K K, Kills k D ∧ D x = 0 ∧ (D p.1 ≠ 0 ∨ D p.2 ≠ 0) := by
  obtain ⟨D, hD, hn⟩ := witness hp.2
  have h1 : D p.1 = 0 := hD ⟨_, Subfield.subset_closure (.inr rfl)⟩
  have hd : Kills k D := fun c ↦ hD ⟨_, Subfield.subset_closure (.inl c.2)⟩
  by_cases h : D x = 0
  · exact ⟨D, hd, h, Or.inr hn⟩
  obtain ⟨E, he, hm⟩ := witness hp.1
  let T := D x • E - E x • D
  have ht (z) : T z = D x * E z - E x * D z := rfl
  refine ⟨T, fun c ↦ ?_, ?_, Or.inl ?_⟩
  · rw [ht, hd, he]; ring
  · rw [ht]; ring
  · rw [ht, h1, mul_zero, sub_zero]; exact mul_ne_zero h hm

private theorem kill_branch (ha : onC a p) (hb : onC b p) (D : Derivation ℚ K K)
    (h : D (delta a b) = 0) : D (branch a b p) = 0 := by
  by_cases ht : branch a b p = 0
  · rw [ht, map_zero]
  have h4 : D 4 = 0 := by simpa using D.map_natCast 4
  have e := congrArg D (branch_sq ha hb)
  rw [sq, sq, D.leibniz, map_sub, D.leibniz, D.leibniz, h, h4] at e
  simp only [smul_eq_mul, mul_zero, sub_zero, ← two_mul, ← mul_assoc] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero two_ne_zero ht)

/-- A differential annihilating the two centers must annihilate the vertex, even at
branch points. Thus at a generic vertex the two first coordinates vary independently. -/
theorem independent (hp : plane k p) (ha : onC a p) (hb : onC b p) (hne : a ≠ b)
    (ea : Over k a.1 a.2) (eb : Over k b.1 b.2) : Apart k a.1 b.1 := by
  obtain ⟨D, hD, h1, hd⟩ := free hp a.1
  apply apart_of_ne D hD h1
  intro h2
  have h3 := ea D hD h1
  have h4 := eb D hD h2
  have h := kill_branch ha hb D (by
    rw [delta, D.leibniz, map_sub, map_sub, h1, h2, h3, h4]; simp)
  have ht : D 2 = 0 := by simpa using D.map_natCast 2
  rw [branch, D.leibniz, map_sub, h4, h3, map_sub, map_sub, h1, h2, D.leibniz,
    ht, map_sub, h1] at h
  simp only [smul_eq_mul, sub_zero, mul_zero, zero_add, add_zero] at h
  have hp1 := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (ne_snd ha hb hne))).resolve_left
    two_ne_zero
  have hp2 : D p.2 = 0 := by
    rw [inc_eq ha, map_add, h3, D.leibniz_inv, map_sub, hp1, h1, sub_zero, smul_zero, add_zero]
  exact hd.elim (· hp1) (· hp2)

end Erdos104.Cu.Splice
