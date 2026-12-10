import Mathlib

/-!
# Second signed packing for the projective Singer line

We use multiplicative notation in `Eˣ / kˣ`, so `A * A / A` means `2A - A`.
The homogeneous coordinate evaluated at `1` is suppressed: a projective binary
form of degree `d` has a unique monic dehomogenization of degree **at most**
`d`. Missing degrees are factors at infinity. In particular `1` represents a
point on the line, not a point to discard.

`Quartic.plane_div_line` is the pencil covering lemma. `Quartic.fraction_eq_iff_cancel`
classifies all collisions. `Quartic.second_signed_packing` gives the disjoint union
with its block counts; `Quartic.cyclic_second_signed_packing` gives the additive
`ZMod` version. `finiteQuartic` constructs the input over any finite field.

This is a theorem about the line constructed from a quartic power basis, not
an upper bound for arbitrary sets in the integer interval problem.
-/

namespace Erdos241.QuadraticCompletion

open Polynomial
open scoped Pointwise

noncomputable section

variable (k E : Type*) [Field k] [Field E] [Algebra k E]

/-- Projective binary forms in the monic dehomogenized chart. -/
abbrev Form (d : ℕ) := {p : k[X] // p.Monic ∧ p.natDegree ≤ d}

/-- Scalar units inside the multiplicative group of the extension. -/
abbrev scalars : Subgroup Eˣ := (Units.map (algebraMap k E).toMonoidHom).range

/-- The Singer group, in multiplicative notation. -/
abbrev Group := Eˣ ⧸ scalars k E

/-- Choose the evaluation point via a quartic power basis, not an arbitrary line
(e.g. one coming from the quadratic subfield). -/
structure Quartic where
  pb : PowerBasis k E
  dim_four : pb.dim = 4

variable {k E}

namespace Form

def mul {m n : ℕ} (P : Form k m) (Q : Form k n) : Form k (m + n) :=
  ⟨P.1 * Q.1, P.2.1.mul Q.2.1, natDegree_mul_le.trans (Nat.add_le_add P.2.2 Q.2.2)⟩

/-- On the projective line, `none` is the factor at infinity. -/
def linear : Option k → Form k 1
  | none => ⟨1, monic_one, by simp⟩
  | some a => ⟨X - C a, monic_X_sub_C a, (natDegree_X_sub_C a).le⟩

theorem linear_surjective : Function.Surjective (linear (k := k)) := by
  rintro ⟨p, hm, hd⟩
  rcases Nat.lt_or_eq_of_le hd with h | h
  · exact ⟨none, Subtype.ext (hm.natDegree_eq_zero.mp (by omega)).symm⟩
  · refine ⟨some (-p.coeff 0), Subtype.ext ?_⟩
    simpa [linear] using (hm.eq_X_add_C h).symm

theorem linear_injective : Function.Injective (linear (k := k)) := by
  intro a b h
  have he := congrArg (fun L : Form k 1 => L.1) h
  cases a <;> cases b <;> simp only [linear] at he ⊢
  · have := congrArg natDegree he
    simp at this
  · have := congrArg natDegree he
    simp at this
  · exact congrArg some (C_injective (sub_right_inj.mp he))

/-- After dividing by an affine linear factor, at most one degree remains. -/
theorem cofactor {P : Form k 2} {L : Form k 1} (hL : L.1.natDegree = 1) (h : L.1 ∣ P.1) :
    ∃ T : Form k 1, P = L.mul T := by
  obtain ⟨r, hr⟩ := h
  have hm : r.Monic := L.2.1.of_mul_monic_left (hr ▸ P.2.1)
  have hd := P.2.2
  rw [hr, L.2.1.natDegree_mul hm, hL] at hd
  exact ⟨⟨r, hm, by omega⟩, Subtype.ext hr⟩

private theorem cancel_of_degree_one {P Q : Form k 2} {L M : Form k 1}
    (hn : L ≠ M) (hd : L.1.natDegree = 1) (he : P.1 * M.1 = Q.1 * L.1) :
    ∃ T : Form k 1, P = L.mul T ∧ Q = M.mul T := by
  have hl : Irreducible L.1 := irreducible_of_degree_eq_one (by
    rw [degree_eq_natDegree L.2.1.ne_zero, hd]; rfl)
  have dvd : L.1 ∣ P.1 * M.1 := he ▸ dvd_mul_left _ _
  rcases hl.prime.dvd_mul.mp dvd with h | h
  · obtain ⟨T, rfl⟩ := cofactor hd h
    refine ⟨T, rfl, Subtype.ext (mul_right_cancel₀ L.2.1.ne_zero ?_)⟩
    exact he.symm.trans (by change (L.1 * T.1) * M.1 = (M.1 * T.1) * L.1; ac_rfl)
  · exact (hn (Subtype.ext (eq_of_monic_of_dvd_of_natDegree_le L.2.1 M.2.1 h
      (M.2.2.trans hd.ge)).symm)).elim

/-- Unequal denominators in a cross-product identity both cancel, including
when one of them is the factor at infinity. -/
theorem cross_eq_iff (P Q : Form k 2) (L M : Form k 1) :
    P.1 * M.1 = Q.1 * L.1 ↔
      (P = Q ∧ L = M) ∨ ∃ T : Form k 1, P = L.mul T ∧ Q = M.mul T := by
  constructor
  · intro he
    by_cases hn : L = M
    · subst M
      exact Or.inl ⟨Subtype.ext (mul_right_cancel₀ L.2.1.ne_zero he), rfl⟩
    right
    by_cases hl : L.1.natDegree = 1
    · exact cancel_of_degree_one hn hl he
    have hm : M.1.natDegree = 1 := by
      by_contra ha
      have := L.2.2
      have := M.2.2
      exact hn (Subtype.ext ((L.2.1.natDegree_eq_zero.mp (by omega)).trans
        (M.2.1.natDegree_eq_zero.mp (by omega)).symm))
    obtain ⟨T, hq, hp⟩ := cancel_of_degree_one (Ne.symm hn) hm he.symm
    exact ⟨T, hp, hq⟩
  · rintro (⟨rfl, rfl⟩ | ⟨T, rfl, rfl⟩)
    · rfl
    · change (L.1 * T.1) * M.1 = (M.1 * T.1) * L.1
      ac_rfl

end Form

/-- Irreducibility of a *binary quadratic*: a degree drop is a root at infinity. -/
def IsIrr (P : Form k 2) : Prop := P.1.natDegree = 2 ∧ Irreducible P.1

abbrev Irr (k : Type*) [Field k] := {P : Form k 2 // IsIrr P}

private theorem not_dvd_linear {P : Form k 2} (hP : IsIrr P) (L : Form k 1) : ¬P.1 ∣ L.1 := by
  intro h
  have := natDegree_le_of_dvd h L.2.1.ne_zero
  rw [hP.1] at this
  have := L.2.2
  omega

/-- Every non-irreducible binary quadratic splits into two rational linear
forms, allowing a repeated factor and allowing infinity. -/
theorem not_isIrr_iff (P : Form k 2) : ¬ IsIrr P ↔ ∃ L M : Form k 1, P = L.mul M := by
  constructor
  · intro h
    by_cases hd : P.1.natDegree = 2
    · have hn : ¬ Irreducible P.1 := fun hp => h ⟨hd, hp⟩
      have hr : P.1.roots ≠ 0 := fun he => hn
        ((irreducible_iff_roots_eq_zero_of_degree_le_three hd.ge (by omega)).mpr he)
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hr
      obtain ⟨M, hm⟩ := Form.cofactor (P := P) (L := Form.linear (some a))
        (natDegree_X_sub_C a) (dvd_iff_isRoot.mpr (isRoot_of_mem_roots ha))
      exact ⟨_, M, hm⟩
    · have := P.2.2
      exact ⟨Form.linear none, ⟨P.1, P.2.1, by omega⟩, Subtype.ext (one_mul _).symm⟩
  · rintro ⟨L, M, he⟩ hp
    have hv : P.1 = L.1 * M.1 := congrArg Subtype.val he
    have dvd : P.1 ∣ L.1 * M.1 := hv ▸ dvd_rfl
    exact (hp.2.prime.dvd_mul.mp dvd).elim (not_dvd_linear hp L) (not_dvd_linear hp M)

namespace Form

/-- Two linear factors are determined up to order by their homogeneous product. -/
theorem mul_eq_iff (A B C D : Form k 1) :
    A.mul B = C.mul D ↔ A = C ∧ B = D ∨ A = D ∧ B = C := by
  constructor
  · intro h
    have he : A.1 * B.1 = C.1 * D.1 := congrArg Subtype.val h
    have hmatch : A = C ∨ A = D := by
      by_cases hd : A.1.natDegree = 1
      · have ir : Irreducible A.1 := irreducible_of_degree_eq_one (by
          rw [degree_eq_natDegree A.2.1.ne_zero, hd]; rfl)
        have dvd : A.1 ∣ C.1 * D.1 := he ▸ dvd_mul_right _ _
        have claim (L : Form k 1) (hL : A.1 ∣ L.1) : A = L :=
          Subtype.ext (eq_of_monic_of_dvd_of_natDegree_le A.2.1 L.2.1 hL (L.2.2.trans hd.ge)).symm
        exact (ir.prime.dvd_mul.mp dvd).imp (claim C) (claim D)
      · have ha := A.2.2
        have ha₀ : A.1.natDegree = 0 := by omega
        have hb := B.2.2
        have hdeg := congrArg natDegree he
        rw [A.2.1.natDegree_mul B.2.1, C.2.1.natDegree_mul D.2.1, ha₀, zero_add] at hdeg
        have claim (L : Form k 1) (hL : L.1.natDegree = 0) : A = L :=
          Subtype.ext ((A.2.1.natDegree_eq_zero.mp ha₀).trans (L.2.1.natDegree_eq_zero.mp hL).symm)
        by_cases hc : C.1.natDegree = 0
        · exact Or.inl (claim C hc)
        · exact Or.inr (claim D (by omega))
    rcases hmatch with rfl | rfl
    · exact Or.inl ⟨rfl, Subtype.ext (mul_left_cancel₀ A.2.1.ne_zero he)⟩
    · exact Or.inr ⟨rfl, Subtype.ext (mul_left_cancel₀ A.2.1.ne_zero (he.trans (mul_comm ..)))⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Subtype.ext (mul_comm ..)

/-- The split locus is parametrized by unordered pairs **with repetition**. -/
def pairProduct : Sym2 (Form k 1) → Form k 2 :=
  Sym2.lift ⟨Form.mul, fun _ _ => Subtype.ext (mul_comm ..)⟩

theorem pairProduct_injective : Function.Injective (pairProduct (k := k)) := by
  intro x y
  induction x, y using Sym2.inductionOn₂ with
  | _ a b c d => exact fun h => Sym2.eq_iff.mpr ((mul_eq_iff a b c d).mp h)

theorem range_pairProduct : Set.range (pairProduct (k := k)) = {P : Form k 2 | IsIrr P}ᶜ := by
  ext P
  change (∃ z, pairProduct z = P) ↔ ¬ IsIrr P
  rw [not_isIrr_iff]
  constructor
  · rintro ⟨z, rfl⟩
    induction z using Sym2.inductionOn with
    | _ a b => exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨Sym2.mk a b, rfl⟩

/-- Projective plane chart: a form containing infinity, or a genuine monic affine quadratic. -/
def quadChart : Form k 1 ⊕ (k × k) → Form k 2
  | .inl L => ⟨L.1, L.2.1, L.2.2.trans (by decide)⟩
  | .inr (a,b) => ⟨X ^ 2 + Polynomial.C a * X + Polynomial.C b,
      (isMonicOfDegree_add_add_two a b).monic, (isMonicOfDegree_add_add_two a b).natDegree_eq.le⟩

theorem quadChart_surjective : Function.Surjective (quadChart (k := k)) := by
  intro P
  by_cases h : P.1.natDegree = 2
  · obtain ⟨a, b, he⟩ := isMonicOfDegree_two_iff.mp ⟨h, P.2.1⟩
    exact ⟨.inr (a,b), Subtype.ext he.symm⟩
  · have := P.2.2
    exact ⟨.inl ⟨P.1, P.2.1, by omega⟩, rfl⟩

theorem quadChart_injective : Function.Injective (quadChart (k := k)) := by
  rintro (L | ⟨a,b⟩) (M | ⟨c,d⟩) he
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun P : Form k 2 => P.1) he))
  · have hd := congrArg (fun P : Form k 2 => P.1.natDegree) he
    change L.1.natDegree = _ at hd
    rw [show (quadChart (.inr (c,d))).1.natDegree = 2 from
      (isMonicOfDegree_add_add_two c d).natDegree_eq] at hd
    have := L.2.2
    omega
  · have hd := congrArg (fun P : Form k 2 => P.1.natDegree) he
    change _ = M.1.natDegree at hd
    rw [show (quadChart (.inr (a,b))).1.natDegree = 2 from
      (isMonicOfDegree_add_add_two a b).natDegree_eq] at hd
    have := M.2.2
    omega
  · have h1 := congrArg (fun P : Form k 2 => P.1.coeff 1) he
    have h0 := congrArg (fun P : Form k 2 => P.1.coeff 0) he
    exact congrArg Sum.inr (Prod.ext (by simpa [quadChart] using h1) (by simpa [quadChart] using h0))

instance [Finite k] : Finite (Form k 1) := Finite.of_surjective _ linear_surjective
instance [Finite k] : Finite (Form k 2) := Finite.of_surjective _ quadChart_surjective

theorem card_linear [Finite k] : Nat.card (Form k 1) = Nat.card k + 1 :=
  (Nat.card_eq_of_bijective _ ⟨linear_injective, linear_surjective⟩).symm.trans Finite.card_option

theorem card_quadratic [Finite k] : Nat.card (Form k 2) = Nat.card k ^ 2 + Nat.card k + 1 := by
  rw [← Nat.card_eq_of_bijective _ ⟨quadChart_injective, quadChart_surjective⟩, Nat.card_sum,
    Nat.card_prod, card_linear]
  ring

end Form

private theorem count_irr_arith {q m : ℕ} (hq : 0 < q)
    (h : m + (q + 1 + 1).choose 2 = q ^ 2 + q + 1) : m = q * (q - 1) / 2 := by
  have h₂ := Nat.add_one_mul_choose_eq (q + 1) 1
  simp only [Nat.choose_one_right] at h₂
  have hq₂ : q * (q - 1) + q = q ^ 2 := by
    rw [← Nat.mul_succ, show (q - 1).succ = q by omega, pow_two]
  apply Nat.eq_div_of_mul_eq_left (by decide : 2 ≠ 0)
  nlinarith only [h, h₂, hq₂]

/-- Number of projective irreducible quadratics, in all characteristics. -/
theorem card_irr (k : Type*) [Field k] [Finite k] :
    Nat.card (Irr k) = Nat.card k * (Nat.card k - 1) / 2 := by
  have h := Set.ncard_add_ncard_compl {P : Form k 2 | IsIrr P}
  rw [← Form.range_pairProduct, Set.ncard_range_of_injective Form.pairProduct_injective,
    Sym2.natCard, Form.card_linear, Form.card_quadratic] at h
  exact count_irr_arith Nat.card_pos h

namespace Quartic

variable (t : Quartic k E)

/-- The projective class of a nonzero vector. -/
def ray (k : Type*) [Field k] {E : Type*} [Field E] [Algebra k E] (z : E) (hz : z ≠ 0) :
    Group k E := QuotientGroup.mk' (scalars k E) (Units.mk0 z hz)

theorem ray_eq_iff {x y : E} {hx : x ≠ 0} {hy : y ≠ 0} :
    ray k x hx = ray k y hy ↔ ∃ c : kˣ, x = algebraMap k E (c : k) * y := by
  change ((Units.mk0 x hx : Eˣ) : Group k E) = ↑(Units.mk0 y hy) ↔ _
  rw [QuotientGroup.eq_iff_div_mem, MonoidHom.mem_range]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, (div_eq_iff hy).mp (by simpa only [Units.val_div_eq_div_val, Units.val_mk0,
      Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe] using
        (congrArg Units.val hc).symm)⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, Units.ext (by simpa only [Units.val_div_eq_div_val, Units.val_mk0, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe] using ((div_eq_iff hy).mpr hc).symm)⟩

theorem eval_ne_zero {p : k[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ 3) :
    aeval t.pb.gen p ≠ 0 := by
  intro h
  have := t.pb.dim_le_natDegree_of_root hp h
  rw [t.dim_four] at this
  omega

/-- Evaluation of a normalized form at the chosen quartic generator, modulo scalars. -/
def label {d : ℕ} (hd : d ≤ 3) (P : Form k d) : Group k E :=
  ray k (aeval t.pb.gen P.1) (t.eval_ne_zero P.2.1.ne_zero (P.2.2.trans hd))

/-- Evaluation of all forms, not just monic ones: the label set is exactly the
projectivization of the span of `1, θ, …, θᵈ`. -/
theorem ray_mem_labels_iff {d : ℕ} (hd : d ≤ 3) (z : E) (hz : z ≠ 0) :
    ray k z hz ∈ Set.range (t.label hd) ↔
      z ∈ Submodule.span k (Set.range fun i : Fin (d + 1) => t.pb.gen ^ (i : ℕ)) := by
  rw [PowerBasis.mem_span_pow (Nat.succ_ne_zero d)]
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨c, hc⟩ := ray_eq_iff.mp hP.symm
    refine ⟨C (c : k) * P.1, Nat.lt_succ_of_le ((natDegree_C_mul_le ..).trans P.2.2), ?_⟩
    simpa only [map_mul, aeval_C] using hc
  · rintro ⟨p, hdeg, he⟩
    have hp : p ≠ 0 := fun h => hz (by simpa [h] using he)
    let P : Form k d := ⟨p * C p.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hp,
      (natDegree_mul_C_le ..).trans (Nat.lt_succ_iff.mp hdeg)⟩
    refine ⟨P, ray_eq_iff.mpr ⟨(Units.mk0 p.leadingCoeff (leadingCoeff_ne_zero.mpr hp))⁻¹, ?_⟩⟩
    change aeval t.pb.gen (p * C p.leadingCoeff⁻¹) = _
    rw [map_mul, aeval_C, ← he, mul_comm]
    rfl

/-- No scalar collisions between monic representatives of degree at most three. -/
theorem label_injective {d : ℕ} (hd : d ≤ 3) : Function.Injective (t.label hd) := by
  intro P Q h
  obtain ⟨c, hc⟩ := ray_eq_iff.mp h
  have hz : aeval t.pb.gen (P.1 - C (c : k) * Q.1) = 0 := by simp [hc]
  have he : P.1 = C (c : k) * Q.1 := by
    by_contra hn
    exact t.eval_ne_zero (sub_ne_zero.mpr hn) ((natDegree_sub_le ..).trans <| max_le
      (P.2.2.trans hd) ((natDegree_C_mul_le ..).trans (Q.2.2.trans hd))) hz
  have h1 : (1 : k) = c := by
    simpa only [P.2.1.leadingCoeff, Q.2.1.leadingCoeff_C_mul] using congrArg leadingCoeff he
  exact Subtype.ext (by simpa [← h1] using he)

theorem label_mul {m n : ℕ} (hm : m ≤ 3) (hn : n ≤ 3) (hmn : m + n ≤ 3)
    (P : Form k m) (Q : Form k n) :
    t.label hmn (P.mul Q) = t.label hm P * t.label hn Q := by
  unfold label ray
  rw [← map_mul]
  apply congrArg _ (Units.ext ?_)
  exact map_mul (aeval t.pb.gen) P.1 Q.1

abbrev lin (L : Form k 1) : Group k E := t.label (by decide : 1 ≤ 3) L
abbrev quad (P : Form k 2) : Group k E := t.label (by decide : 2 ≤ 3) P

def line : Set (Group k E) := Set.range t.lin
def plane : Set (Group k E) := Set.range t.quad

/-- Equality of projective quadratic/linear fractions is *equivalent* to exact
polynomial cross-multiplication, even when there is a factor at infinity. -/
theorem fraction_eq_iff (P Q : Form k 2) (L M : Form k 1) :
    t.quad P / t.lin L = t.quad Q / t.lin M ↔ P.1 * M.1 = Q.1 * L.1 := by
  rw [div_eq_div_iff_mul_eq_mul (a := t.quad P) (b := t.lin L) (c := t.quad Q) (d := t.lin M),
    ← t.label_mul (by decide) (by decide) (by decide) P M,
    ← t.label_mul (by decide) (by decide) (by decide) Q L,
    (t.label_injective (by decide)).eq_iff, Subtype.ext_iff]
  rfl

theorem fraction_eq_iff_cancel (P Q : Form k 2) (L M : Form k 1) :
    t.quad P / t.lin L = t.quad Q / t.lin M ↔
      (P = Q ∧ L = M) ∨ ∃ T : Form k 1, P = L.mul T ∧ Q = M.mul T :=
  (t.fraction_eq_iff P Q L M).trans (Form.cross_eq_iff P Q L M)

/-- The pencil, before projectivizing the numerator: multiply `z` by a nonzero
linear form to kill its cubic coordinate in the power basis. -/
theorem pencil (z : E) : ∃ (L : Form k 1) (f : k[X]), f.natDegree ≤ 2 ∧
    aeval t.pb.gen f = z * aeval t.pb.gen L.1 := by
  obtain ⟨p, hp, ep⟩ := t.pb.exists_eq_aeval z
  rw [t.dim_four] at hp
  by_cases h : p.natDegree ≤ 2
  · exact ⟨Form.linear none, p, h, by simpa [Form.linear] using ep.symm⟩
  obtain ⟨r, hr, er⟩ := t.pb.exists_eq_aeval (z * t.pb.gen)
  rw [t.dim_four] at hr
  have h₃ : p.natDegree = 3 := by omega
  have h₀ : p.coeff 3 ≠ 0 := by
    rw [← h₃, coeff_natDegree, leadingCoeff_ne_zero]
    rintro rfl
    simp at h₃
  let c := r.coeff 3 / p.coeff 3
  refine ⟨Form.linear (some c), r - C c * p, natDegree_le_iff_coeff_eq_zero.mpr ?_, ?_⟩
  · intro n hn
    rw [coeff_sub, coeff_C_mul]
    by_cases he : n = 3
    · subst n
      simp [c, h₀]
    · rw [coeff_eq_zero_of_natDegree_lt (p := r) (by omega),
        coeff_eq_zero_of_natDegree_lt (p := p) (by omega), mul_zero, sub_zero]
  · simp only [Form.linear, map_sub, map_mul, aeval_C, aeval_X, ← er, ← ep]
    ring

/-- All group elements, not just a large subset, have a quadratic/linear presentation. -/
theorem fraction_surjective (g : Group k E) : ∃ (P : Form k 2) (L : Form k 1),
    t.quad P / t.lin L = g := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (scalars k E) g
  obtain ⟨L, f, hd, hf⟩ := t.pencil (u : E)
  have hl := t.eval_ne_zero L.2.1.ne_zero (L.2.2.trans (by decide))
  have hz := mul_ne_zero u.ne_zero hl
  have hspan := (PowerBasis.mem_span_pow (by decide : 3 ≠ 0)).mpr
    ⟨f, Nat.lt_succ_of_le hd, hf.symm⟩
  obtain ⟨P, hp⟩ := (t.ray_mem_labels_iff (by decide : 2 ≤ 3) _ hz).mpr hspan
  refine ⟨P, L, (div_eq_iff_eq_mul).2 (hp.trans ?_)⟩
  unfold lin label ray
  rw [← map_mul]
  exact congrArg _ (Units.ext rfl)

theorem plane_div_line : t.plane / t.line = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  obtain ⟨P, L, he⟩ := t.fraction_surjective g
  exact Set.mem_div.mpr ⟨_, ⟨P, rfl⟩, _, ⟨L, rfl⟩, he⟩

/-- Incidence form of coverage: every multiplicative translate of the line meets the plane. -/
theorem plane_inter_translate (g : Group k E) : (t.plane ∩ ({g} * t.line)).Nonempty := by
  obtain ⟨P, L, he⟩ := t.fraction_surjective g
  exact ⟨_, ⟨P, rfl⟩, Set.mem_mul.mpr ⟨_, rfl, _, ⟨L, rfl⟩, (div_eq_iff_eq_mul.mp he).symm⟩⟩

/-- The first signed set, written multiplicatively. -/
def signed : Set (Group k E) := t.line * t.line / t.line

/-- One translate of the inverse line, with its actual quadratic evaluation as center. -/
def block (I : Irr k) : Set (Group k E) := {t.quad I.1} / t.line

theorem quad_mul (L M : Form k 1) : t.quad (L.mul M) = t.lin L * t.lin M :=
  t.label_mul (by decide) (by decide) (by decide) L M

private theorem pair_of_mul {A B C D : Form k 1} (h : A.mul B = C.mul D) :
    ({A, B} : Multiset _) = {C, D} := by
  rcases (Form.mul_eq_iff ..).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Multiset.pair_comm ..

/-- The same calculation verifies the `B₃` property (unordered triples with repetitions). -/
theorem line_B3 (u v : Multiset (Group k E)) (hu : u.card = 3) (hv : v.card = 3)
    (su : ∀ x ∈ u, x ∈ t.line) (sv : ∀ x ∈ v, x ∈ t.line) (he : u.prod = v.prod) : u = v := by
  obtain ⟨c, a, b, rfl⟩ := Multiset.card_eq_three.mp hu
  obtain ⟨f, d, e, rfl⟩ := Multiset.card_eq_three.mp hv
  obtain ⟨A, rfl⟩ := su a (by simp)
  obtain ⟨B, rfl⟩ := su b (by simp)
  obtain ⟨C, rfl⟩ := su c (by simp)
  obtain ⟨D, rfl⟩ := sv d (by simp)
  obtain ⟨F, rfl⟩ := sv e (by simp)
  obtain ⟨H, rfl⟩ := sv f (by simp)
  have hf : t.quad (A.mul B) / t.lin H = t.quad (D.mul F) / t.lin C := by
    apply (div_eq_div_iff_mul_eq_mul (a := t.quad (A.mul B)) (b := t.lin H)
      (c := t.quad (D.mul F)) (d := t.lin C)).mpr
    change (t.lin C ::ₘ t.lin A ::ₘ {t.lin B}).prod = (t.lin H ::ₘ t.lin D ::ₘ {t.lin F}).prod at he
    rw [t.quad_mul, t.quad_mul, mul_comm _ (t.lin C), mul_comm _ (t.lin H)]
    simpa only [Multiset.prod_cons, Multiset.prod_singleton] using he
  have hm : ({C, A, B} : Multiset _) = {H, D, F} := by
    rcases (t.fraction_eq_iff_cancel ..).mp hf with ⟨hp, rfl⟩ | ⟨T, hp, hq⟩
    · exact congrArg (Multiset.cons _) (pair_of_mul hp)
    · change C ::ₘ {A, B} = H ::ₘ {D, F}
      rw [pair_of_mul hp, pair_of_mul hq]
      exact Multiset.cons_swap ..
  exact congrArg (Multiset.map t.lin) hm

theorem mem_signed_iff (g : Group k E) : g ∈ t.signed ↔
    ∃ L M D : Form k 1, t.quad (L.mul M) / t.lin D = g := by
  constructor
  · rintro ⟨_, ⟨_, ⟨L, rfl⟩, _, ⟨M, rfl⟩, rfl⟩, _, ⟨D, rfl⟩, rfl⟩
    exact ⟨L, M, D, by rw [t.quad_mul]⟩
  · rintro ⟨L, M, D, rfl⟩
    rw [t.quad_mul]
    exact Set.mem_div.mpr ⟨_, Set.mem_mul.mpr ⟨_, ⟨L, rfl⟩, _, ⟨M, rfl⟩, rfl⟩, _, ⟨D, rfl⟩, rfl⟩

theorem mem_block_iff (I : Irr k) (g : Group k E) : g ∈ t.block I ↔
    ∃ L : Form k 1, t.quad I.1 / t.lin L = g := by
  constructor
  · rintro ⟨_, rfl, _, ⟨L, rfl⟩, rfl⟩
    exact ⟨L, rfl⟩
  · rintro ⟨L, rfl⟩
    exact Set.mem_div.mpr ⟨_, rfl, _, ⟨L, rfl⟩, rfl⟩

theorem irr_fraction_eq_iff (I : Irr k) (Q : Form k 2) (L M : Form k 1) :
    t.quad I.1 / t.lin L = t.quad Q / t.lin M ↔ I.1 = Q ∧ L = M := by
  rw [t.fraction_eq_iff_cancel]
  exact or_iff_left (fun ⟨T, ht, _⟩ => (not_isIrr_iff I.1).mpr ⟨L, T, ht⟩ I.2)

theorem block_disjoint_signed (I : Irr k) : Disjoint (t.block I) t.signed := by
  apply Set.disjoint_left.mpr
  intro g hg hs
  obtain ⟨L, hl⟩ := (t.mem_block_iff I g).mp hg
  obtain ⟨D, F, M, hm⟩ := (t.mem_signed_iff g).mp hs
  have he := ((t.irr_fraction_eq_iff I _ L M).mp (hl.trans hm.symm)).1
  exact (not_isIrr_iff I.1).mpr ⟨D, F, he⟩ I.2

theorem pairwise_disjoint_blocks : Pairwise (fun I J : Irr k => Disjoint (t.block I) (t.block J)) := by
  intro I J hn
  apply Set.disjoint_left.mpr
  intro g hi hj
  obtain ⟨L, hl⟩ := (t.mem_block_iff I g).mp hi
  obtain ⟨M, hm⟩ := (t.mem_block_iff J g).mp hj
  exact hn (Subtype.ext (((t.irr_fraction_eq_iff I _ L M).mp (hl.trans hm.symm)).1))

/-- Exact second signed packing: there are no leftover sites in the quartic
projective model. See `pairwise_disjoint_blocks` for disjointness. -/
theorem complement_eq_blocks : t.signedᶜ = ⋃ I : Irr k, t.block I := by
  ext g
  rw [Set.mem_compl_iff, Set.mem_iUnion]
  constructor
  · intro hn
    obtain ⟨P, L, he⟩ := t.fraction_surjective g
    by_cases hi : IsIrr P
    · exact ⟨⟨P, hi⟩, (t.mem_block_iff _ g).mpr ⟨L, he⟩⟩
    · obtain ⟨M, D, rfl⟩ := (not_isIrr_iff P).mp hi
      exact (hn ((t.mem_signed_iff g).mpr ⟨M, D, L, he⟩)).elim
  · rintro ⟨I, hi⟩
    exact Set.disjoint_left.mp (t.block_disjoint_signed I) hi

/-- The disjoint packing is a parametrization of the complement, not just a count. -/
def secondMap (x : Irr k × Form k 1) : Group k E := t.quad x.1.1 / t.lin x.2

theorem secondMap_injective : Function.Injective t.secondMap := by
  rintro ⟨I, L⟩ ⟨J, M⟩ h
  obtain ⟨h₁, h₂⟩ := (t.irr_fraction_eq_iff I J.1 L M).mp h
  exact Prod.ext (Subtype.ext h₁) h₂

theorem range_secondMap : Set.range t.secondMap = t.signedᶜ := by
  rw [t.complement_eq_blocks]
  ext g
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨I, L⟩, rfl⟩
    exact ⟨I, (t.mem_block_iff I _).mpr ⟨L, rfl⟩⟩
  · rintro ⟨I, hi⟩
    obtain ⟨L, hl⟩ := (t.mem_block_iff I g).mp hi
    exact ⟨(I, L), hl⟩

theorem block_injective : Function.Injective t.block := by
  intro I J h
  let L : Form k 1 := Form.linear none
  have hi := (t.mem_block_iff I _).mpr ⟨L, rfl⟩
  rw [h, t.mem_block_iff] at hi
  obtain ⟨M, hm⟩ := hi
  exact Subtype.ext (((t.irr_fraction_eq_iff I J.1 L M).mp hm.symm).1)

section FiniteField

variable [Finite k]

theorem line_ncard : t.line.ncard = Nat.card k + 1 :=
  (Set.ncard_range_of_injective (t.label_injective (by decide : 1 ≤ 3))).trans Form.card_linear

theorem plane_ncard : t.plane.ncard = Nat.card k ^ 2 + Nat.card k + 1 :=
  (Set.ncard_range_of_injective (t.label_injective (by decide : 2 ≤ 3))).trans Form.card_quadratic

theorem block_ncard (I : Irr k) : (t.block I).ncard = Nat.card k + 1 := by
  have he : t.block I = Set.range (fun L => t.quad I.1 / t.lin L) := Set.ext (t.mem_block_iff I)
  rw [he]
  exact (Set.ncard_range_of_injective (f := fun L => t.quad I.1 / t.lin L)
    (fun _ _ h => t.label_injective _ (div_right_inj.mp h))).trans Form.card_linear

/-- Number of *distinct sets* used in the completion. -/
theorem blocks_ncard : (Set.range t.block).ncard = Nat.card k * (Nat.card k - 1) / 2 :=
  (Set.ncard_range_of_injective t.block_injective).trans (card_irr k)

theorem complement_ncard : t.signedᶜ.ncard = (Nat.card k * (Nat.card k - 1) / 2) * (Nat.card k + 1) := by
  rw [← t.range_secondMap, Set.ncard_range_of_injective t.secondMap_injective, Nat.card_prod,
    card_irr, Form.card_linear]

include t

/-- Computation of the order of the Singer group via the order of its scalar subgroup. -/
theorem group_order : Nat.card (Group k E) = Nat.card k ^ 3 + Nat.card k ^ 2 + Nat.card k + 1 := by
  let : Module.Finite k E := t.pb.finite
  have he : Nat.card E = Nat.card k ^ 4 := by
    rw [Module.natCard_eq_pow_finrank (K := k), t.pb.finrank, t.dim_four]
  have hinj := Units.map_injective (f := (algebraMap k E).toMonoidHom) (algebraMap k E).injective
  have hs : Nat.card ↥(scalars k E) = Nat.card kˣ :=
    (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm
  have h := (scalars k E).card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_units E, he, hs, Nat.card_units k] at h
  apply Nat.mul_right_cancel (Nat.sub_pos_of_lt (Finite.one_lt_card (α := k)))
  refine h.symm.trans ?_
  generalize Nat.card k = q
  rw [Nat.mul_sub, mul_one, show (q ^ 3 + q ^ 2 + q + 1) * q = q ^ 3 + q ^ 2 + q + q ^ 4 by ring]
  omega

theorem group_isCyclic : IsCyclic (Group k E) := by
  let : Module.Finite k E := t.pb.finite
  let : Finite E := Module.finite_of_finite k
  exact isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

/-- Size of the first signed set itself, with no asymptotic notation. -/
theorem signed_ncard :
    t.signed.ncard = (Nat.card k + 1) * (Nat.card k ^ 2 + Nat.card k + 2) / 2 := by
  let : Module.Finite k E := t.pb.finite
  let : Finite E := Module.finite_of_finite k
  have h := Set.ncard_add_ncard_compl t.signed
  rw [t.complement_ncard, t.group_order] at h
  generalize Nat.card k = q at h ⊢
  cases q with
  | zero => simpa using h
  | succ n =>
    simp only [Nat.add_sub_cancel] at h ⊢
    have hd : 2 ∣ (n + 1) * n := by simpa only [mul_comm n] using Nat.two_dvd_mul_add_one n
    have h₂ := congrArg (fun x : ℕ => x * (n + 1 + 1)) (Nat.div_mul_cancel hd)
    apply Nat.eq_div_of_mul_eq_left (by decide : 2 ≠ 0)
    nlinarith only [h, h₂]

/-- A discrete logarithm coordinate exists with the stated, exact modulus. -/
def exponentEquiv : Group k E ≃* Multiplicative
    (ZMod (Nat.card k ^ 3 + Nat.card k ^ 2 + Nat.card k + 1)) := by
  rw [← t.group_order]
  exact (zmodCyclicMulEquiv t.group_isCyclic).symm

/-- The set-level benchmark, bundled with the two counts that describe the packing. -/
theorem second_signed_packing :
    (t.line * t.line / t.line)ᶜ = ⋃ I : Irr k, ({t.quad I.1} / t.line) ∧
    Pairwise (fun I J : Irr k => Disjoint (t.block I) (t.block J)) ∧
    (Set.range t.block).ncard = Nat.card k * (Nat.card k - 1) / 2 ∧
    ∀ I : Irr k, (t.block I).ncard = Nat.card k + 1 :=
  ⟨t.complement_eq_blocks, t.pairwise_disjoint_blocks, t.blocks_ncard, t.block_ncard⟩

/-- The same benchmark in literal additive cyclic coordinates, after a choice of logarithm. -/
theorem cyclic_second_signed_packing :
    let log := t.exponentEquiv.toEquiv.trans Multiplicative.toAdd
    let A := log '' t.line
    let c := fun I : Irr k => log (t.quad I.1)
    A.ncard = Nat.card k + 1 ∧ Function.Injective c ∧
    (A + A - A)ᶜ = ⋃ I : Irr k, ({c I} - A) ∧
    Pairwise (fun I J : Irr k => Disjoint ({c I} - A) ({c J} - A)) := by
  let e := t.exponentEquiv
  refine ⟨(Set.ncard_image_of_injective _ (e.toEquiv.trans Multiplicative.toAdd).injective).trans
    t.line_ncard, (e.toEquiv.trans Multiplicative.toAdd).injective.comp
      ((t.label_injective _).comp Subtype.val_injective), ?_, ?_⟩
  · have h := congrArg (Set.image (⇑e)) t.complement_eq_blocks
    simp only [signed, block, Set.image_compl_eq e.bijective, Set.image_mul, Set.image_div,
      Set.image_iUnion, Set.image_singleton] at h
    exact h
  · intro I J h
    have hd := Set.disjoint_image_of_injective e.injective (t.pairwise_disjoint_blocks h)
    simp only [block, Set.image_div, Set.image_singleton] at hd
    exact hd

end FiniteField

end Quartic

/-- Construct the evaluation data in a given separable quartic extension. -/
def ofFinrankFour (k E : Type*) [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] [Algebra.IsSeparable k E] (hd : Module.finrank k E = 4) : Quartic k E :=
  let pb := Field.powerBasisOfFiniteOfSeparable k E
  ⟨pb, pb.finrank.symm.trans hd⟩

/-- An actual instance over every finite field of characteristic `p`. No hypothesis
about finding a power basis, a packing, or an irreducible quadratic is needed. -/
def finiteQuartic (k : Type*) [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Quartic k (FiniteField.Extension k p 4) :=
  ofFinrankFour _ _ (FiniteField.finrank_extension k p 4)

/-- Direct prime-base specialization with the usual `ZMod p` algebra on the Galois field. -/
def primeQuartic (p : ℕ) [Fact p.Prime] : Quartic (ZMod p) (GaloisField p 4) :=
  ofFinrankFour _ _ (GaloisField.finrank p (by decide))

end
end Erdos241.QuadraticCompletion
