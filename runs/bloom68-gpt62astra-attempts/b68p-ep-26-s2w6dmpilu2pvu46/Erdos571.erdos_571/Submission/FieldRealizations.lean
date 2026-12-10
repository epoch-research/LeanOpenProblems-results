import Submission.FieldHost

/-! Every embedding into the host has distinct interpolation inputs for its edges.
Consequently whole labelled embeddings certify the cover required by the uniform
finite-chart theorem. -/

namespace E571.FieldConstruction
open Function Finset MvPolynomial Erdos571FiniteCharts
noncomputable section
attribute [local instance] Classical.propDecidable

private def ordered {A : Type} (flip : Bool) (a b : A) : A × A := if flip then (b,a) else (a,b)

private theorem ordered_injective (P : Pattern) (hinj : Injective fun e ↦ (P.l e, P.r e))
    {E : Type} (idx : E ↪ P.E) (flip : E → Bool) :
    Injective (fun e ↦ ordered (flip e) (P.l (idx e)) (P.r (idx e))) := by
  intro i j hij
  apply idx.injective
  cases hi : flip i <;> cases hj : flip j <;> simp [ordered, hi, hj] at hij
  · exact hinj (Prod.ext hij.1 hij.2)
  · have h := congrArg P.col hij.1
    simp [P.cl, P.cr] at h
  · have h := congrArg P.col hij.1
    simp [P.cl, P.cr] at h
  · exact hinj (Prod.ext hij.2 hij.1)

private theorem orient_edge {A X U Y : Type} (f : X → U → Y) (g : A → X ⊕ (U × Y)) (a b : A)
    (h : (evalGraph f).Adj (g a) (g b)) : ∃ (d : Bool) (x : X) (u : U),
    g (ordered d a b).1 = .inl x ∧ g (ordered d a b).2 = .inr (u, f x u) := by
  cases ha : g a with
  | inl x =>
    cases hb : g b with
    | inl y => simp [ha, hb, evalGraph] at h
    | inr uv =>
      obtain ⟨u,v⟩ := uv
      have hv : f x u = v := by simpa [ha, hb, evalGraph] using h
      exact ⟨false, x, u, ha, hv ▸ hb⟩
  | inr uv =>
    cases hb : g b with
    | inr uv' => simp [ha, hb, evalGraph] at h
    | inl x =>
      obtain ⟨u,v⟩ := uv
      have hv : f x u = v := by simpa [ha, hb, evalGraph] using h
      exact ⟨true, x, u, hb, hv ▸ ha⟩

variable {N L k H K : Type} [Field k] [Fintype k] [Fintype N] [Fintype L]

/-- Interpolation is only on actual edges: the left vertex and free right coordinates
uniquely determine the entire right vertex.  Reversals do not identify edge labels
because of the cell's proper coloring. -/
theorem describe_embedding [Field K] [Algebra k K] {m : ℕ} (P : Pattern)
    (hinj : Injective fun e ↦ (P.l e, P.r e)) (idx : Fin m ↪ P.E) (hk : m ^ 2 < Fintype.card k)
    (c : L × Col N L k m → K) (mk : H → P.V) (g : P.V ↪ Host N L K)
    (hg : ∀ e, (evalGraph (dictValue c)).Adj (g (P.l e)) (g (P.r e))) (i : Option (W N L)) :
    ∃ (j : Chart P.V H N L k m) (z : P.V × W N L → K),
      (∀ h, tagged (g (mk h)) i = aeval z (mark mk j h)) ∧
      (Matrix.of fun e d : Fin m ↦ aeval z (mat j e (splitCols j.form m (.inl d)))).det ≠ 0 ∧
      (∀ l e, ∑ s, aeval z (mat j e s) * c (l,s) = aeval z (rhs j l e)) := by
  choose flip x u hx hu using fun e : Fin m ↦
    orient_edge (dictValue c) g (P.l (idx e)) (P.r (idx e)) (hg (idx e))
  let ends (e : Fin m) := ordered (flip e) (P.l (idx e)) (P.r (idx e))
  have hw : Injective fun e ↦ Sum.elim (x e) (u e) := by
    intro e d hed
    have hxx : x e = x d := funext fun n ↦ congrFun hed (.inl n)
    have huu : u e = u d := funext fun n ↦ congrFun hed (.inr n)
    apply ordered_injective P hinj idx flip
    apply Prod.ext <;> apply g.injective
    · rw [hx, hx, hxx]
    · rw [hu, hu, hxx, huu]
  exact describe_tuple hk c mk g ends x u hw hx hu i

/-- For a fixed marked pattern, choose the host before seeing the copies. Any family
in which every injective tuple of marked vertices extends to the pattern is bounded. -/
theorem pattern_host [Fintype H] (P : Pattern) (hinj : Injective fun e ↦ (P.l e, P.r e))
    (mk : H → P.V) (hk : Fintype.card P.E ^ 2 < Fintype.card k)
    (hdim : Fintype.card P.V * Fintype.card (W N L) + 1 < Fintype.card H + Fintype.card L * Fintype.card P.E) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], B < Fintype.card K →
      ∃ f : (W N L → K) → (N → K) → (L → K),
        ∀ (T : Type) [Fintype T] (z : T → Host N L K), Injective z →
          (∀ t : H → T, Injective t → ∃ g : P.V ↪ Host N L K,
            (∀ e, (evalGraph f).Adj (g (P.l e)) (g (P.r e))) ∧ ∀ h, z (t h) = g (mk h)) →
          Fintype.card T ≤ B ^ Fintype.card (Option (W N L)) := by
  let m := Fintype.card P.E
  let J := Chart P.V H N L k m
  let U (j : J) := {w : D N L → k // w ≠ j.form} × Fin m
  have hsize (j : J) : Fintype.card (P.V × W N L) + Fintype.card L * Fintype.card (U j) + 1 <
      Fintype.card H + Fintype.card L * Fintype.card (Col N L k m) := by
    have hsplit : Fintype.card (Col N L k m) = m + Fintype.card (U j) := by
      simpa only [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_congr (splitCols j.form m)).symm
    rw [hsplit, Nat.mul_add, Fintype.card_prod]
    dsimp only [m]
    omega
  obtain ⟨B,hB⟩ := uniform_linear_incidence_bound (fun _ : J ↦ P.V × W N L) (fun _ ↦ Fin m) U
    mat rhs (mark mk) (fun j ↦ splitCols j.form m) hsize
  refine ⟨B, fun K _ _ _ hK ↦ ?_⟩
  obtain ⟨c,hc⟩ := hB K hK
  refine ⟨dictValue c, fun T _ z hz hcov ↦ ?_⟩
  apply hc T (Option (W N L)) (tagged ∘ z) (tagged_injective.comp hz)
  intro i t ht
  obtain ⟨g,hg,hz'⟩ := hcov t ht
  simpa only [comp_apply, hz'] using describe_embedding P hinj (Fintype.equivFin P.E).symm.toEmbedding
    hk c mk g hg i

end
end E571.FieldConstruction
