import Submission.CoarseLayout
noncomputable section
namespace Erdos104.Coarse.Layout
open CircleRadChart TransverseCharts Function
private structure Selection (a : RP) (q b c : CP) where
  kb : Branch
  kc : Branch
  witness : Paired a q b c
  eqB : witness.B = G b kb
  eqC : witness.C = G c kc
private def select {a : RP} {q b c : CP} (h : Regular a q b c) : Selection a q b c :=
  Classical.choice <| by
    obtain ⟨kb, kc, p, hb, hc⟩ := h.branches
    exact ⟨⟨kb, kc, p, hb, hc⟩⟩
private def Selection.charts {a : RP} {q b c : CP} (s : Selection a q b c) : Paired a q b c :=
  { s.witness with
    B := G b s.kb, C := G c s.kc
    anaB := s.eqB ▸ s.witness.anaB, anaC := s.eqC ▸ s.witness.anaC
    atB := s.eqB ▸ s.witness.atB, atC := s.eqC ▸ s.witness.atC
    uB := s.eqB ▸ s.witness.uB, uC := s.eqC ▸ s.witness.uC }
private theorem analytic_project {a : RP} {f g : RP → CP} (P Q : CP →L[ℝ] ℝ)
    (hf : AnalyticAt ℝ f a) (hg : AnalyticAt ℝ g a) :
    AnalyticAt ℝ (fun x ↦ (P (f x), Q (g x))) a :=
  ((P.analyticAt _).comp hf).prod ((Q.analyticAt _).comp hg)
private def siteAtom {I : Type*} (x₀ x₁ : I → CP) (i : I × Branch × Branch) : Atom :=
  ⟨x₀ i.1, x₁ i.1, i.2.1, i.2.2⟩
variable {E U V : Type*} [Finite E]
variable (a q : E → RP) (q' : E → CP) (b₀ b₁ : U → CP) (c₀ c₁ : V → CP)
variable (u : E → U) (v : E → V)
variable (regularOld : ∀ e, Regular (a e) (inc (q e)) (b₀ (u e)) (c₀ (v e)))
variable (regularNew : ∀ e, Regular (a e) (q' e) (b₁ (u e)) (c₁ (v e)))
variable (moved : ∀ e, q' e ≠ inc (q e)) (nonanti : ∀ e, q' e ≠ inc (a e) + (inc (a e) - inc (q e)))
include regularOld regularNew moved nonanti in
def ofRegular : Layout E (U × Branch × Branch) (V × Branch × Branch) := by
  let old (e : E) := select (regularOld e)
  let new (e : E) := select (regularNew e)
  let F (e : E) : Frame := {
    a := a e, q := q e, q' := q' e
    b := b₀ (u e), c := c₀ (v e), b' := b₁ (u e), c' := c₁ (v e)
    first := (old e).charts, other := (new e).charts
    moved := moved e, nonanti := nonanti e }
  have h := Frame.common_transverse F
  let P := h.choose
  let Q := h.choose_spec.choose
  exact {
    anchor := a
    row := fun e ↦ (u e, (old e).kb, (new e).kb)
    col := fun e ↦ (v e, (old e).kc, (new e).kc)
    ucode := siteAtom b₀ b₁
    vcode := siteAtom c₀ c₁
    P := P.toLinearMap, Q := Q.toLinearMap
    du := fun e ↦ (analytic_project P Q (F e).first.anaB (F e).other.anaB).contDiffAt
    dv := fun e ↦ (analytic_project P Q (F e).first.anaC (F e).other.anaC).contDiffAt
    root := fun e ↦ Prod.ext (congrArg P ((F e).first.atB.trans (F e).first.atC.symm))
      (congrArg Q ((F e).other.atB.trans (F e).other.atC.symm))
    transverse := fun e ↦ by
      obtain ⟨A, hA⟩ := h.choose_spec.choose_spec e
      change Bijective (fderiv ℝ ((F e).gap P Q) (F e).a)
      rw [hA.hasFDerivAt.fderiv]
      exact A.bijective }
local notation "D" => ofRegular a q q' b₀ b₁ c₀ c₁ u v regularOld regularNew moved nonanti
theorem ofRegular_fibers [DecidableEq U] [DecidableEq V] (S : Finset E) {K : ℕ}
    (h : ∀ i j, (S.filter fun e ↦ u e = i ∧ v e = j).card ≤ K) : (D).Fibers S K := by
  intro i j
  refine (Finset.card_le_card ?_).trans (h i.1 j.1)
  intro e he
  obtain ⟨heS, hr, hc⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨heS, congrArg Prod.fst hr, congrArg Prod.fst hc⟩
theorem ofRegular_fibers_of_pair [DecidableEq U] [DecidableEq V] (S : Finset E) {K : ℕ}
    (h : ∀ p : U × V, (S.filter fun e ↦ (u e, v e) = p).card ≤ K) : (D).Fibers S K :=
  ofRegular_fibers a q q' b₀ b₁ c₀ c₁ u v regularOld regularNew moved nonanti S
    fun i j ↦ by simpa only [Prod.mk.injEq] using h (i, j)
theorem tagged_card_bounds {I : Type*} [DecidableEq I] (T : Finset (I × Branch × Branch)) :
    (T.image Prod.fst).card ≤ T.card ∧ T.card ≤ 16 * (T.image Prod.fst).card := by
  refine ⟨Finset.card_image_le, ?_⟩
  have sub : T ⊆ T.image Prod.fst ×ˢ (Finset.univ : Finset (Branch × Branch)) := by
    intro i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hi, Finset.mem_univ _⟩
  have h16 : (Finset.univ : Finset (Branch × Branch)).card = 16 := by
    rw [Finset.card_univ, Fintype.card_prod, card_branch]
  exact (Finset.card_le_card sub).trans_eq (by rw [Finset.card_product, h16, Nat.mul_comm])
@[simp] theorem ofRegular_project_rows [DecidableEq U] (S : Finset E) :
    (S.image (D).row).image Prod.fst = S.image u := Finset.image_image
@[simp] theorem ofRegular_project_cols [DecidableEq V] (S : Finset E) :
    (S.image (D).col).image Prod.fst = S.image v := Finset.image_image
theorem ofRegular_row_bounds [DecidableEq U] (S : Finset E) :
    (S.image u).card ≤ (S.image (D).row).card ∧
    (S.image (D).row).card ≤ 16 * (S.image u).card := by
  simpa only [ofRegular_project_rows] using tagged_card_bounds (S.image (D).row)
theorem ofRegular_col_bounds [DecidableEq V] (S : Finset E) :
    (S.image v).card ≤ (S.image (D).col).card ∧
    (S.image (D).col).card ≤ 16 * (S.image v).card := by
  simpa only [ofRegular_project_cols] using tagged_card_bounds (S.image (D).col)
end Erdos104.Coarse.Layout
