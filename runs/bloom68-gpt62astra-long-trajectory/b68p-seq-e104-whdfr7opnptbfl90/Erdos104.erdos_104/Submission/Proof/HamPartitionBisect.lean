import Submission.Proof.HamTuckerAxes
import Submission.Proof.HamTuckerOrder

/-! # Discrete linear ham sandwich, with arbitrary nonnegative real weights

`linear_bisection` concerns finitely many evaluations on the coefficient
space. Each row of the weight table is a separate measure: rows can overlap,
be empty, and have different total masses. Strict signs exclude the wall.
-/
namespace HamPartition
open Chain
noncomputable section
variable {I : Type*} [Fintype I] {d m : ℕ}

def posMass (L : I → Form d) (w : I → ℝ) (x : V d) : ℝ :=
  ∑ i, if 0 < L i x then w i else 0

private theorem disjoint_mass (L : I → Form d) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (x y : V d)
    (h : ∀ i, ¬ (0 < L i x ∧ L i y < 0)) :
    posMass L w x + posMass L w (-y) ≤ ∑ i, w i := by
  unfold posMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [map_neg, Left.neg_pos_iff]
  by_cases hp : 0 < L i x
  · simp [hp, show ¬ L i y < 0 from fun hn => h i ⟨hp,hn⟩]
  · split_ifs <;> simp_all

/-- Nonzero coefficients simultaneously bisect `m` finite discrete measures
when the coefficient dimension exceeds `m`. -/
theorem linear_bisection (L : I → Form d) (w : Fin m → I → ℝ) (hw : ∀ j i, 0 ≤ w j i)
    (hd : m < d) : ∃ x : V d, x ≠ 0 ∧ ∀ j,
      2 * posMass L (w j) x ≤ ∑ i, w j i ∧ 2 * posMass L (w j) (-x) ≤ ∑ i, w j i := by
  classical
  by_contra! hn
  let heavy (j : Fin m) (x : V d) := (∑ i, w j i) < 2 * posMass L (w j) x
  let bad (x : V d) : Set (Fin m) := {j | heavy j x ∨ heavy j (-x)}
  have hb (x : V d) (hx : x ≠ 0) : (bad x).Nonempty := by
    obtain ⟨j,h⟩ := hn x hx
    by_cases h' : heavy j x
    · exact ⟨j, Or.inl h'⟩
    · exact ⟨j, Or.inr (h (le_of_not_gt h'))⟩
  have hone : (1 : V d) ≠ 0 := fun e => one_ne_zero (congrFun e ⟨0,by omega⟩ : (1:ℝ) = 0)
  let pick (s : Set (Fin m)) := if h : s.Nonempty then h.choose else (hb 1 hone).choose
  let col (x : V d) := pick (bad x)
  have hcol (x : V d) : col (-x) = col x := by
    apply congrArg pick
    ext j
    simp only [bad, Set.mem_ofPred_eq, neg_neg, or_comm]
  have hchosen (x : V d) (hx : x ≠ 0) : heavy (col x) x ∨ heavy (col x) (-x) := by
    have : pick (bad x) ∈ bad x := by simp [pick, hb x hx, (hb x hx).choose_spec]
    exact this
  have hdis (j : Fin m) (x y : V d) (h : ∀ i, ¬ (0 < L i x ∧ L i y < 0)) :
      ¬ (heavy j x ∧ heavy j (-y)) := by
    rintro ⟨hx,hy⟩
    have hh := disjoint_mass L (w j) (hw j) x y h
    dsimp only [heavy] at hx hy
    linarith
  let sign (x : V d) := decide (heavy (col x) x)
  have hsign (x : V d) (hx : x ≠ 0) : sign (-x) = !sign x := by
    simp only [sign, hcol]
    have h := hchosen x hx
    have hn' := hdis (col x) x x (fun _ h => h.1.not_gt h.2)
    by_cases e : heavy (col x) x
    · simp [e, show ¬heavy (col x) (-x) from fun he => hn' ⟨e,he⟩]
    · simp [e, h.resolve_left e]
  let ls := Finset.univ.toList.map L
  let F := cutFlag (axesFlag d) ls
  refine flag_obstruction F col sign hcol ?_ ?_
  · intro j hj
    refine (cutFlag_sep _ ls (axesFlag_sep (n := j+1) (by omega))).mono ?_
    intro s hs i
    obtain ⟨g,hg⟩ := hs
    apply hsign
    intro hz
    simpa [hz] using hg i
  · intro s hs i j he
    have side (p : I) := cutFlag_side (axesFlag d) ls (L p)
      (List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩) s hs
    have hh (i j : Fin (m+1)) (p : I) : ¬ (0 < L p (s i) ∧ L p (s j) < 0) := by
      rcases side p with hp | hn'
      · exact fun h => (hp j).not_gt h.2
      · exact fun h => (hn' i).not_gt h.1
    have good (k : Fin (m+1)) : heavy (col (s k)) (s k) ∨ heavy (col (s k)) (-(s k)) := by
      apply hchosen
      obtain ⟨g,hg⟩ := cutFlag_sep _ ls (axesFlag_sep (n := m+1) (by omega)) s hs
      intro hz; simpa [hz] using hg k
    have h1 := good i
    have h2 := good j
    have hd1 := hdis (col (s i)) (s i) (s j) (hh i j)
    have hd2 := hdis (col (s i)) (s j) (s i) (hh j i)
    rw [← he] at h2
    simp only [sign, ← he]
    by_cases hp : heavy (col (s i)) (s i)
    · have hp' := h2.resolve_right (fun h => hd1 ⟨hp,h⟩)
      simp [hp,hp']
    · have hp' : ¬heavy (col (s i)) (s j) := fun h => hd2 ⟨h,h1.resolve_left hp⟩
      simp [hp,hp']

/-- Coordinate-free finite-dimensional version. -/
theorem vector_bisection {E G : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [Fintype G] (L : I → E →ₗ[ℝ] ℝ) (w : G → I → ℝ) (hw : ∀ j i, 0 ≤ w j i)
    (hd : Fintype.card G < Module.finrank ℝ E) : ∃ x : E, x ≠ 0 ∧ ∀ j,
      2 * (∑ i, if 0 < L i x then w j i else 0) ≤ ∑ i, w j i ∧
      2 * (∑ i, if L i x < 0 then w j i else 0) ≤ ∑ i, w j i := by
  classical
  let e := (Module.finBasis ℝ E).equivFun.symm
  let f := Fintype.equivFin G
  obtain ⟨v,hv,h⟩ := linear_bisection (fun i => (L i).comp e.toLinearMap)
    (fun b => w (f.symm b)) (fun b => hw (f.symm b)) hd
  refine ⟨e v, (map_ne_zero_iff e e.injective).mpr hv, fun j => ?_⟩
  simpa [posMass, f] using h (f j)

end
end HamPartition
