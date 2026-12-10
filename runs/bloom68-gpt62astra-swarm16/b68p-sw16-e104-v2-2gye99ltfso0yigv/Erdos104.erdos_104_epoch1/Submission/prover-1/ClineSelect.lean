import Submission.ClineTypes
namespace Erdos104.ClineFold
noncomputable section
open scoped ComplexConjugate
def GapTwo (A B : Cline) : Prop :=
  ∃ (o : ℂ) (R : ℝ), 0 < R ∧ A = .circle o R ∧ B = .circle o (R + 2)
private def level : Cline → ℝ
  | .line _ d => d
  | .circle _ r => r
private theorem separate_extreme {A B : Cline} {sg : ℝ} (hA : Good A) (hB : Good B)
    (hne : B ≠ A) (hsg : (sg = 1 ∧ level B ≤ level A) ∨ (sg = -1 ∧ level A ≤ level B))
    (hgap : ¬GapTwo A B) : Separate A sg B := by
  cases A with
  | line n d =>
    cases B with
    | circle => trivial
    | line m t =>
      change n ≠ m ∨ _
      by_cases h : n = m
      · subst m
        have htd : t ≠ d := fun h => hne (h ▸ rfl)
        right
        rcases hsg with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ <;> dsimp [level] at hle <;>
          constructor <;> intro he <;> apply htd <;> linarith
      · exact Or.inl h
  | circle o r =>
    cases B with
    | line => trivial
    | circle p s =>
      change o ≠ p ∨ _
      by_cases h : o = p
      · subst p
        have hsr : s ≠ r := fun h => hne (h ▸ rfl)
        have hgap' : s ≠ r + 2 := fun h => hgap ⟨o, r, hA, rfl, h ▸ rfl⟩
        change 0 < r at hA
        change 0 < s at hB
        right
        constructor <;> intro he <;> rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h <;> grind
      · exact Or.inl h
theorem select_exterior (C : Fin 3 → Cline) (good : ∀ i, Good (C i)) :
    (∃ (i : Fin 3) (sg : ℝ), (sg = 1 ∨ sg = -1) ∧
      ∀ j, j ≠ i → C j ≠ C i ∧ Separate (C i) sg (C j)) ∨
    (∀ i, C i = C 0) ∨
    (∃ i j, i ≠ j ∧ GapTwo (C i) (C j) ∧ ∀ k, k ≠ i → C k = C j) := by
  classical
  obtain ⟨k, hmax⟩ := Finite.exists_max (fun i => level (C i))
  by_cases huk : ∀ j, j ≠ k → C j ≠ C k
  · left
    refine ⟨k, 1, Or.inl rfl, fun j hj => ⟨huk j hj, ?_⟩⟩
    apply separate_extreme (good k) (good j) (huk j hj) (Or.inl ⟨rfl, hmax j⟩)
    rintro ⟨o, r, _, hk, hj'⟩
    have h := hmax j
    rw [hk, hj'] at h
    change r + 2 ≤ r at h
    linarith
  push Not at huk
  obtain ⟨l, hlk, hl⟩ := huk
  by_cases hall : ∀ i, C i = C k
  · exact Or.inr (Or.inl fun i => (hall i).trans (hall 0).symm)
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  have hik : i ≠ k := fun h => hi (congrArg C h)
  have hil : i ≠ l := fun h => hi ((congrArg C h).trans hl)
  have others (j : Fin 3) (hj : j ≠ i) : C j = C k := by
    have : j = l ∨ j = k := by omega
    rcases this with rfl | rfl
    · exact hl
    · rfl
  by_cases hg : GapTwo (C i) (C k)
  · exact Or.inr (Or.inr ⟨i, k, hik, hg, others⟩)
  left
  refine ⟨i, -1, Or.inr rfl, fun j hj => ?_⟩
  rw [others j hj]
  exact ⟨hi.symm, separate_extreme (good i) (good k) hi.symm (Or.inr ⟨rfl, hmax i⟩) hg⟩
private theorem centers_eq_of_three {p : Fin 3 → ℂ} (hp : Function.Injective p) {q o : ℂ}
    {r s : ℝ} (hq : ∀ i, ‖p i - q‖ = r) (ho : ∀ i, ‖p i - o‖ = s) : q = o := by
  by_contra h
  simp only [← dist_eq_norm] at hq ho
  obtain h | h := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    Complex.finrank_real_complex h (hp.ne (by decide : (0 : Fin 3) ≠ 1))
    (hq 0) (hq 1) (hq 2) (ho 0) (ho 1) (ho 2)
  · exact (by decide : (2 : Fin 3) ≠ 0) (hp h)
  · exact (by decide : (2 : Fin 3) ≠ 1) (hp h)
theorem eq_unit_circle_of_three {A : Cline} (hA : Good A) {p : Fin 3 → ℂ}
    (hp : Function.Injective p) {q : ℂ} (hon : ∀ i, On A (p i)) (bar : ∀ i, ‖p i - q‖ = 1) :
    A = .circle q 1 := by
  cases A with
  | circle o r =>
    have h : q = o := centers_eq_of_three hp bar hon
    subst o
    rw [show r = 1 from (hon 0).symm.trans (bar 0)]
  | line n d =>
    have hs (i : Fin 3) : Complex.normSq (p i - (q + n)) =
        1 + Complex.normSq n - 2 * (d - (q * conj n).re) := by
      rw [← sub_sub, Complex.normSq_sub, Complex.normSq_eq_norm_sq (p i - q), bar i, one_pow,
        sub_mul, Complex.sub_re, hon i]
    have he := centers_eq_of_three hp bar (o := q + n) (s := ‖p 0 - (q + n)‖)
      (fun i => by simp only [Complex.norm_def, hs])
    have hn : n = 0 := by simpa using he.symm
    have hnorm := hA.1
    simp [hn] at hnorm
def PhysicalTripleCenter (C : Fin 3 → Cline) (q : ℂ) : Prop :=
  ∃ p : Fin 3 → ℂ, Function.Injective p ∧ (∀ i, On (C i) (p i)) ∧ ∀ i, ‖p i - q‖ = 1
theorem identical_centers_subsingleton {C : Fin 3 → Cline} (good : Good (C 0))
    (h : ∀ i, C i = C 0) : {q | PhysicalTripleCenter C q}.Subsingleton := by
  have hc (q : ℂ) : PhysicalTripleCenter C q → C 0 = .circle q 1 := by
    rintro ⟨p, hp, hon, bar⟩
    exact eq_unit_circle_of_three good hp (fun i => h i ▸ hon i) bar
  intro q hq s hs
  exact (Cline.circle.inj ((hc q hq).symm.trans (hc s hs))).1
theorem gap_center_eq {o x y q : ℂ} {R : ℝ} (hR : 0 < R) (hx : On (.circle o R) x)
    (hy : On (.circle o (R + 2)) y) (hxq : ‖x - q‖ = 1) (hyq : ‖y - q‖ = 1) :
    q = x + R⁻¹ • (x - o) := by
  have hqx : ‖q - x‖ = 1 := (norm_sub_rev _ _).trans hxq
  have h₁ := norm_add_le (y - q) (q - o)
  rw [sub_add_sub_cancel, hy, hyq] at h₁
  have h₂ := norm_add_le (q - x) (x - o)
  rw [sub_add_sub_cancel, hx, hqx] at h₂
  have he : ‖(q - x) + (x - o)‖ = ‖q - x‖ + ‖x - o‖ := by
    rw [sub_add_sub_cancel, hqx, hx]
    linarith
  have hv := norm_add_eq_iff_real.mp he
  rw [hx, hqx, one_smul] at hv
  rw [← hv, inv_smul_smul₀ hR.ne']
  abel
theorem GapTwo.centers_subsingleton {A B : Cline} (hg : GapTwo A B) (x : ℂ) :
    {q : ℂ | On A x ∧ ‖x - q‖ = 1 ∧ ∃ y, On B y ∧ ‖y - q‖ = 1}.Subsingleton := by
  obtain ⟨o, R, hR, rfl, rfl⟩ := hg
  rintro q ⟨hx, hxq, y, hy, hyq⟩ s ⟨hx', hxs, z, hz, hzs⟩
  exact (gap_center_eq hR hx hy hxq hyq).trans (gap_center_eq hR hx' hz hxs hzs).symm
section RealSupport
open Polynomial
def RealStable11 (P : ℂ[X][X]) : Prop :=
  ∃ u : ℂ, u ≠ 0 ∧ ∀ i j : Fin 2,
    conj ((P.coeff i).coeff j) = u * ((P.coeff j).coeff i)
end RealSupport
end
end Erdos104.ClineFold
