import Submission.Lift

/-! # Interpolation on quadratic charts of lifted pairs -/
noncomputable section
namespace Erdos1083.Dist
open Inc Module Finset
open scoped EuclideanGeometry
variable {d : ℕ}

namespace Interp
open MvPolynomial
variable {j : ℕ}

/-- The equation of one sphere, homogenized by the scale coordinate `h`. -/
private def sphereFactor (h : MvPolynomial (Fin j) ℝ) (x : Fin d → MvPolynomial (Fin j) ℝ)
    (a : ℝ^d) (r : ℝ) : MvPolynomial (Fin j) ℝ :=
  (∑ i, (x i - h * C (a i)) ^ 2) - h ^ 2 * C (r ^ 2)

private lemma degree_sphereFactor {h : MvPolynomial (Fin j) ℝ}
    {x : Fin d → MvPolynomial (Fin j) ℝ} (hh : h.totalDegree ≤ 2)
    (hx : ∀ i, (x i).totalDegree ≤ 2) (a : ℝ^d) (r : ℝ) :
    (sphereFactor h x a r).totalDegree ≤ 4 := by
  unfold sphereFactor
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine totalDegree_finsetSum_le fun i _ => (totalDegree_pow _ _).trans ?_
    refine Nat.mul_le_mul_left 2 ((totalDegree_sub _ _).trans (max_le (hx i) ?_))
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, add_zero] using hh)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 hh)

private lemma eval_spheres_ne_zero_iff {s : Finset (ℝ^d)} {a b : ℝ^d}
    (ha : a ∈ s) (hb : b ∈ s) {u : Fin j → ℝ} {c : ℝ} (hc : 0 < c)
    {h : MvPolynomial (Fin j) ℝ} {x : Fin d → MvPolynomial (Fin j) ℝ}
    (hh : eval u h = c) (hx : ∀ i, eval u (x i) = c * b i) :
    eval u (∏ r ∈ distanceSet s, sphereFactor h x a r) ≠ 0 ↔ a = b := by
  have heval (r : ℝ) : eval u (sphereFactor h x a r) = c ^ 2 * (dist b a ^ 2 - r ^ 2) := by
    simp only [sphereFactor, map_sub, map_sum, map_pow, map_mul, eval_C, hx, hh,
      EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs, ← mul_sub, mul_pow, ← Finset.mul_sum]
  rw [map_prod, prod_ne_zero_iff]
  simp_rw [heval]
  constructor
  · intro hne
    by_contra hab
    have hr : dist b a ∈ distanceSet s :=
      mem_image.mpr ⟨(b, a), mem_offDiag.mpr ⟨hb, ha, Ne.symm hab⟩, rfl⟩
    exact hne _ hr (by simp)
  · rintro rfl r hr
    obtain ⟨⟨v, w⟩, hvw, rfl⟩ := mem_image.mp hr
    have hd : 0 < dist v w := dist_pos.mpr (mem_offDiag.mp hvw).2.2
    simp [hc.ne', hd.ne']

/-- Each distance contributes one sphere factor for each member of the pair. -/
private def separator (s : Finset (ℝ^d)) (P : IX d → MvPolynomial (Fin j) ℝ) (p : Pt d) :
    MvPolynomial (Fin j) ℝ :=
  ∏ r ∈ distanceSet s,
    sphereFactor (P (.inl none)) (fun i => P (.inl (some i))) p.1 r *
    sphereFactor (P (.inl none)) (fun i => P (.inr (some i))) p.2 r

private lemma degree_separator (s : Finset (ℝ^d)) {P : IX d → MvPolynomial (Fin j) ℝ}
    (hP : ∀ i, (P i).totalDegree ≤ 2) (p : Pt d) :
    (separator s P p).totalDegree ≤ 8 * distinctDistances s := by
  unfold separator
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ distanceSet s, 8 := by
      refine sum_le_sum fun r _ => (totalDegree_mul _ _).trans ?_
      exact Nat.add_le_add
        (degree_sphereFactor (hP _) (fun i => hP (.inl (some i))) p.1 r)
        (degree_sphereFactor (hP _) (fun i => hP (.inr (some i))) p.2 r)
    _ = 8 * distinctDistances s := by simp [distinctDistances, mul_comm]

private lemma eval_separator_ne_zero_iff {s : Finset (ℝ^d)} {p q : Pt d}
    (hp : p ∈ s ×ˢ s) (hq : q ∈ s ×ˢ s) {u : Fin j → ℝ} {c : ℝ} (hc : 0 < c)
    {P : IX d → MvPolynomial (Fin j) ℝ} (hP : ∀ i, eval u (P i) = c * lift q i) :
    eval u (separator s P p) ≠ 0 ↔ p = q := by
  obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
  obtain ⟨hq₁, hq₂⟩ := mem_product.mp hq
  have hh : eval u (P (.inl none)) = c := (hP _).trans (mul_one c)
  rw [separator, prod_mul_distrib, map_mul, mul_ne_zero_iff, Prod.ext_iff]
  exact and_congr
    (eval_spheres_ne_zero_iff hp₁ hq₁ hc hh (fun i => hP (.inl (some i))))
    (eval_spheres_ne_zero_iff hp₂ hq₂ hc hh (fun i => hP (.inr (some i))))

/-- Bound the number of allowed monomials by recording each individual exponent. -/
private lemma finrank_bound (j n : ℕ) :
    finrank ℝ (restrictDegree (Fin j) ℝ n) ≤ (n + 1) ^ j := by
  let S : Set (Fin j →₀ ℕ) := {m | ∀ i, m i ≤ n}
  let e : S → Fin j → Fin (n + 1) := fun m i => ⟨m.1 i, Nat.lt_succ_of_le (m.2 i)⟩
  have he : Function.Injective e := by
    intro m k h
    apply Subtype.ext
    exact Finsupp.ext fun i => congrArg Fin.val (congrFun h i)
  calc
    _ = Nat.card S := finrank_eq_nat_card_basis (basisRestrictSupport ℝ S)
    _ ≤ Nat.card (Fin j → Fin (n + 1)) := Nat.card_le_card_of_injective e he
    _ = (n + 1) ^ j := by simp

private lemma card_bound {ι : Type} [Fintype ι] {n : ℕ}
    (G : ι → MvPolynomial (Fin j) ℝ) (hdeg : ∀ i, (G i).totalDegree ≤ n)
    (hsep : ∀ i, ∃ u : Fin j → ℝ, ∀ k, eval u (G k) ≠ 0 ↔ k = i) :
    Fintype.card ι ≤ (n + 1) ^ j := by
  have hli : LinearIndependent ℝ G := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    obtain ⟨u, hu⟩ := hsep i
    have h := congrArg (eval u) ha
    simp only [map_sum, smul_eval, map_zero] at h
    rw [sum_eq_single_of_mem i (mem_univ i)] at h
    · exact (mul_eq_zero.mp h).resolve_right ((hu i).mpr rfl)
    · intro k _ hki
      have hk : eval u (G k) = 0 := not_ne_iff.mp (mt (hu k).mp hki)
      rw [hk, mul_zero]
  let V := restrictDegree (Fin j) ℝ n
  let v : ι → V := fun i => ⟨G i, restrictTotalDegree_le_restrictDegree _ _ n
    ((mem_restrictTotalDegree _ _ _).mpr (hdeg i))⟩
  have hv : LinearIndependent ℝ v := LinearIndependent.of_comp V.subtype hli
  exact hv.fintype_card_le_finrank.trans (finrank_bound j n)

end Interp

open scoped Classical in
lemma chart_count (s : Finset (ℝ^d)) {j : ℕ} {f : (Fin j → ℝ) → IX d → ℝ} (hf : Chart2 j f) :
    ((s ×ˢ s).filter (fun p => ∃ (u : Fin j → ℝ) (r : ℝ), 0 < r ∧ f u = r • lift p)).card ≤
      (8 * distinctDistances s + 1)^j := by
  choose P hP hEval using hf
  rw [← Fintype.card_coe]
  refine Interp.card_bound (fun p => Interp.separator s P p.1)
    (fun p => Interp.degree_separator s hP p.1) ?_
  intro q
  obtain ⟨hq, u, c, hc, hu⟩ := mem_filter.mp q.2
  refine ⟨u, fun p => ?_⟩
  rw [Subtype.ext_iff]
  exact Interp.eval_separator_ne_zero_iff (mem_filter.mp p.2).1 hq hc
    (fun i => (hEval i u).trans (congrFun hu i))

end Erdos1083.Dist
