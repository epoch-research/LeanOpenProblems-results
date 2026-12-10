import Submission.LowerChart
import Submission.LowerGraph

/-! From a copy of a clean power to chart incidences on a selection of distinct petals. -/

namespace Ex571.Lower
open SimpleGraph Function
open scoped Classical
noncomputable section

@[simp] lemma pc_inc (T : Tpl) {t : ℕ} (j : Fin t) (x : T.R ⊕ T.I) :
    T.pc (T.inc j x) = T.col x := by cases x <;> rfl

lemma power_edge_adj (T : Tpl) {t : ℕ} (j : Fin t) (e : T.E) :
    (T.power t).Adj (T.inc j (T.lo e)) (T.inc j (T.hi e)) := by
  refine ⟨?_, Or.inl ⟨j,e,rfl,rfl⟩⟩
  intro he
  simpa only [pc_inc, T.clo, T.chi, Bool.false_eq_true] using congrArg T.pc he

private def erase (T : Tpl) {t : ℕ} : T.PV t → T.R ⊕ T.I := Sum.map id Prod.snd
@[simp] private lemma erase_inc (T : Tpl) {t : ℕ} (j : Fin t) (x : T.R ⊕ T.I) :
    erase T (T.inc j x) = x := by cases x <;> rfl

private lemma index_eq (T : Tpl) {t : ℕ} {i j : Fin t} {x : T.R ⊕ T.I}
    (hx : x.isRight = true) (he : T.inc i x = T.inc j x) : i = j := by
  cases x with
  | inl r => cases hx
  | inr u => exact (Prod.mk.inj (Sum.inr.inj he)).1

/-- Distinct edges of the selected petals are distinct even as unordered pairs. For the same
labelled edge, its private endpoint determines the petal; reversing an edge violates `col`. -/
lemma row_injective (T : Tpl) : Injective (fun r : Row T ↦ s(loV T r, hiV T r)) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  rcases Sym2.eq_iff.mp h with ⟨hl, hh⟩ | ⟨hl, _⟩
  · have he : e = f := T.uniq (Prod.ext
      (by simpa only [loV, erase_inc] using congrArg (erase T) hl)
      (by simpa only [hiV, erase_inc] using congrArg (erase T) hh))
    subst f
    have hij : i = j := (T.touched e).elim (fun hx ↦ index_eq T hx hl) (fun hx ↦ index_eq T hx hh)
    exact Prod.ext hij rfl
  · have hbad := congrArg T.pc hl
    simp only [loV, hiV, pc_inc, T.clo, T.chi, Bool.false_eq_true] at hbad

def selectPetals (T : Tpl) {s t : ℕ} (p : Fin s ↪ Fin t) : T.PV s ↪ T.PV t :=
  (Function.Embedding.refl T.R).sumMap (p.prodMap (Function.Embedding.refl T.I))

@[simp] lemma select_inc (T : Tpl) {s t : ℕ} (p : Fin s ↪ Fin t) (i : Fin s) (x : T.R ⊕ T.I) :
    selectPetals T p (T.inc i x) = T.inc (p i) x := by cases x <;> rfl

private lemma orient_rows (T : Tpl) {K : Type} (F : (Fin T.b → K) × (Fin T.b → K) → Fin T.a → K)
    (l : Fin T.a → K) (g : T.PV (slots T) → Host T.b K)
    (hadj : ∀ r, (levelGraph F l).Adj (g (loV T r)) (g (hiV T r))) :
    ∃ o : Row T → Bool, ∀ r, (g (leftV T o r)).1 = false ∧ (g (rightV T o r)).1 = true ∧
      F ((g (leftV T o r)).2, (g (rightV T o r)).2) = l := by
  use fun r ↦ (g (loV T r)).1
  intro r
  rcases (hadj r).2 with ⟨ha,hb,hF⟩ | ⟨hb,ha,hF⟩ <;> simp [leftV, rightV, ha, hb, hF]

private lemma unoriented_row (T : Tpl) (o : Row T → Bool) (r : Row T) :
    s(leftV T o r, rightV T o r) = s(loV T r, hiV T r) := by
  cases he : o r <;> simp only [leftV, rightV, he, Bool.false_eq_true, if_false, if_true]
  exact Sym2.eq_swap

lemma edgePoint_injective (T : Tpl) {K : Type} (g : T.PV (slots T) ↪ Host T.b K) (o : Row T → Bool)
    (hl : ∀ r, (g (leftV T o r)).1 = false) (hr : ∀ r, (g (rightV T o r)).1 = true) :
    Injective (edgePoint T o (fun v ↦ (g v).2)) := by
  intro r r' h
  have hL : leftV T o r = leftV T o r' := g.injective (Prod.ext ((hl r).trans (hl r').symm)
    (funext fun k ↦ congrFun h (.inl k)))
  have hR : rightV T o r = rightV T o r' := g.injective (Prod.ext ((hr r).trans (hr r').symm)
    (funext fun k ↦ congrFun h (.inr k)))
  apply row_injective T
  change s(loV T r, hiV T r) = s(loV T r', hiV T r')
  rw [← unoriented_row T o r, ← unoriented_row T o r', hL, hR]

/-- Select `slots T` distinct petals, then read from them with arbitrary multiplicities. -/
lemma copy_charts (T : Tpl) {K : Type} [Field K] [Algebra (ZMod 2) K] (c : Coeff T → K) (l : Fin T.a → K)
    {t : ℕ} (f : (T.power t).Copy (levelGraph (system T c) l)) (p : Fin (slots T) ↪ Fin t)
    (μ : Fin (slots T) → Fin (slots T)) (u : T.I) (k : Fin T.b) :
    ∃ (i : Chart T) (x : Input i → K), (fun j ↦ MvPolynomial.aeval x (chartPoly T u i j)) =
      Sum.elim (fun j ↦ (f (.inr (p (μ j),u))).2 k) c := by
  let g := (selectPetals T p).trans f.toEmbedding
  have hadj (r : Row T) : (levelGraph (system T c) l).Adj (g (loV T r)) (g (hiV T r)) := by
    change (levelGraph _ _).Adj (f (selectPetals T p (T.inc r.1 (T.lo r.2))))
      (f (selectPetals T p (T.inc r.1 (T.hi r.2))))
    rw [select_inc, select_inc]
    exact f.toHom.map_adj (power_edge_adj T _ _)
  obtain ⟨o, ho⟩ := orient_rows T _ l g hadj
  exact charts_cover T u k μ o (fun v ↦ (g v).2) c l
    (edgePoint_injective T g o (fun r ↦ (ho r).1) (fun r ↦ (ho r).2.1)) (fun r ↦ (ho r).2.2)

end
end Ex571.Lower
