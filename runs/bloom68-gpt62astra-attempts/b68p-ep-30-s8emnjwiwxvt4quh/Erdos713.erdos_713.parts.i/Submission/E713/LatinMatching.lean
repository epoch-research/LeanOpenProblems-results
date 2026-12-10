import Submission.E713.LatinMetric

/-! Normalization at a row, and a coupling for matching near translations to row pairs. -/
namespace E713.LatinRound
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [Nonempty X]

/-- `u` are the normalized rows; `τ` are column permutations agreeing with them
outside the erroneous cells. -/
structure Rows (X : Type*) where
  u : X → P X
  τ : X → P X

namespace Rows
variable (R : Rows X)

def entry (i x : X) : ℝ := miss (R.u i x) (R.τ x i)
def cell (i : X) := avg (R.entry i)
def invErr (i : X) := d (R.u i) (R.u i)⁻¹
def central (g : P X) := avg fun i => cd g (R.u i)
def totalComm := avg fun i => R.central (R.u i)

omit [Nonempty X] in
lemma cell_nn (i : X) : 0 ≤ R.cell i := avg_nonneg fun _ => miss_nonneg ..
omit [Nonempty X] in
lemma invErr_nn (i : X) : 0 ≤ R.invErr i := d_nonneg ..
omit [Nonempty X] in
lemma central_nn (g : P X) : 0 ≤ R.central g := avg_nonneg fun _ => cd_nonneg ..
@[simp] lemma central_one : R.central 1 = 0 := by simp [central]
omit [Nonempty X] in
@[simp] lemma central_inv (g : P X) : R.central g⁻¹ = R.central g := by simp [central]
omit [Nonempty X] in
lemma central_mul (g h : P X) : R.central (g*h) ≤ R.central g + R.central h := by
  unfold central
  rw [← avg_add]
  exact avg_mono fun i => cd_mul ..

lemma separation {i j : X} (h : i ≠ j) : 1 ≤ R.cell i + d (R.u i) (R.u j) + R.cell j := by
  unfold cell d
  rw [← avg_add, ← avg_add, ← avg_const (X := X) 1]
  apply avg_mono
  intro x
  have h₁ := miss_triangle (R.τ x i) (R.u i x) (R.u j x)
  have h₂ := miss_triangle (R.τ x i) (R.u j x) (R.τ x j)
  rw [miss_perm, miss, bit, if_pos h] at h₂
  rw [miss_symm (R.τ x i) (R.u i x)] at h₁
  unfold entry
  linarith

end Rows

lemma normalize {n : ℕ} [Nonempty (Fin n)] (L : LatinInput n) :
    ∃ R : Rows (Fin n), avg R.cell = L.cellErr ∧ avg R.invErr ≤ L.swapErr ∧
      R.totalComm ≤ 3 * L.swapErr := by
  let f (i j : Fin n) := (L.row j)⁻¹ * L.row i
  have hs : (avg fun i => avg fun j => d (f i j) (f i j)⁻¹) = L.swapErr := by
    let F (p : Fin n × Fin n × Fin n) := miss ((f p.1 p.2.1 * f p.1 p.2.1) p.2.2) p.2.2
    calc
      _ = avg F := by
        rw [avg_prod F]
        apply avg_congr
        intro i
        rw [avg_prod]
        exact avg_congr fun j => (d_square (f i j)).symm
      _ = _ := by
        dsimp only [F, miss]
        rw [avg_bit]
        simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, LatinInput.swapErr]
        congr 1
        ring
  obtain ⟨b, hb⟩ := exists_le_avg (fun j => avg fun i => d (f i j) (f i j)⁻¹)
  rw [← avg_swap (fun i j => d (f i j) (f i j)⁻¹), hs] at hb
  let R : Rows (Fin n) := ⟨fun i => f i b, fun x => (L.row b)⁻¹ * L.col x⟩
  refine ⟨R, ?_, hb, ?_⟩
  · have he (i x : Fin n) : R.entry i x = miss (L.row i x) (L.col x i) :=
      miss_perm (L.row b)⁻¹ _ _
    change (avg fun i => avg fun x => R.entry i x) = _
    simp_rw [he]
    rw [← avg_prod (fun p : Fin n × Fin n => miss (L.row p.1 p.2) (L.col p.2 p.1))]
    simp [miss, avg_bit, LatinInput.cellErr, pow_two]
  · have hf (i j : Fin n) : (R.u i)⁻¹ * R.u j = f j i := by simp [R, f, mul_assoc]
    have h := avg_mono fun i => avg_mono fun j => cd_bound (R.u i) (R.u j)
    simp only [hf, avg_add, avg_const] at h
    have hr : (avg fun i => d (R.u i) (R.u i)⁻¹) ≤ L.swapErr := hb
    rw [avg_swap (fun i j => d (f j i) (f j i)⁻¹), hs] at h
    change (avg fun i => avg fun j => cd (R.u i) (R.u j)) ≤ _
    linarith

namespace Rows
variable (R : Rows X)

private def w (a b : P X) (x : X) : ℝ := miss ((a*b) x) ((b*a) x)

omit [Fintype X] [Nonempty X] in
private lemma chain (g : P X) (x i k t : X) (ht : R.τ x t = g (R.τ x i)) :
    miss ((g*R.u i) (R.τ x k)) (R.u t (R.τ x k)) ≤
    R.entry k x + w (R.u i) (R.u k) x + w g (R.u k) (R.u i x) + R.entry i x +
      R.entry t x + w (R.u k) (R.u t) x + R.entry k x := by
  let uk := R.u k
  let ui := R.u i
  let ut := R.u t
  -- Switch `uk` past `ui` and `g`, replace the paired column entries, then
  -- switch `uk` back past the matched row `ut`.
  let A := g (ui (R.τ x k))
  let B := g (ui (uk x))
  let C := g (uk (ui x))
  let D := uk (g (ui x))
  let E := uk (g (R.τ x i))
  let F := uk (ut x)
  let G := ut (uk x)
  let H := ut (R.τ x k)
  have hab : miss A B = R.entry k x := by simp [A, B, entry, uk, miss_symm (R.τ x k)]
  have hbc : miss B C = w ui uk x := miss_perm g _ _
  have hcd : miss C D = w g uk (ui x) := rfl
  have hde : miss D E = R.entry i x := by simp [D, E, ui, entry]
  have hef : miss E F = R.entry t x := by simp [E, F, ← ht, ut, entry, miss_symm (R.τ x t)]
  have hfg : miss F G = w uk ut x := rfl
  have hgh : miss G H = R.entry k x := miss_perm ut _ _
  change miss A H ≤ _
  rw [← hab, ← hbc, ← hcd, ← hde, ← hef, ← hfg]
  rw [← hab] at hgh
  linarith [miss_triangle A B C, miss_triangle A C D, miss_triangle A D E,
    miss_triangle A E F, miss_triangle A F G, miss_triangle A G H]

omit [Nonempty X] in
private lemma rotate (f : X → X → X → ℝ) :
    (avg fun x => avg fun i => avg fun k => f x i k) = avg fun i => avg fun k => avg fun x => f x i k := by
  rw [avg_swap]
  exact avg_congr fun _ => avg_swap _

/-- For every `g` one can bijectively pair the inputs and outputs of its action
on row indices, with mean matching error controlled by its commutation defect. -/
theorem matching (g : P X) : ∃ σ : P X,
    (avg fun i => d (g*R.u i) (R.u (σ i))) ≤ 4 * avg R.cell + 2 * R.totalComm + R.central g := by
  let s (x : X) := (R.τ x)⁻¹ * g * R.τ x
  have hs (x i : X) : R.τ x (s x i) = g (R.τ x i) := by simp [s, Equiv.Perm.mul_apply]
  have h := avg_mono fun x => avg_mono fun i => avg_mono fun k => R.chain g x i k (s x i) (hs x i)
  have hL (x i : X) : (avg fun k => miss ((g*R.u i) (R.τ x k)) (R.u (s x i) (R.τ x k))) =
      d (g*R.u i) (R.u (s x i)) := avg_perm (R.τ x) (fun y => miss ((g*R.u i) y) (R.u (s x i) y))
  have he : (avg fun x => avg fun i => R.entry i x) = avg R.cell := avg_swap _
  have he' (x : X) : (avg fun i => R.entry (s x i) x) = avg fun i => R.entry i x :=
    avg_perm (s x) (fun i => R.entry i x)
  have hw : (avg fun x => avg fun i => avg fun k => w (R.u i) (R.u k) x) = R.totalComm := rotate _
  have hw' (x : X) : (avg fun i => avg fun k => w (R.u k) (R.u (s x i)) x) =
      avg fun i => avg fun k => w (R.u i) (R.u k) x :=
    (avg_perm (s x) (fun j => avg fun k => w (R.u k) (R.u j) x)).trans (avg_swap _)
  have hg : (avg fun x => avg fun i => avg fun k => w g (R.u k) (R.u i x)) = R.central g := by
    rw [rotate]
    simp only [avg_perm, avg_const]
    rfl
  simp only [hL, avg_add, avg_const, he', he, hw', hw, hg] at h
  obtain ⟨x, hx⟩ := exists_le_avg fun x => avg fun i => d (g*R.u i) (R.u (s x i))
  exact ⟨s x, by linarith⟩

end Rows
end
end E713.LatinRound
