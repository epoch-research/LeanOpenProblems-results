import Submission.Common
import Submission.LowerField

/-! Clean-petal charts. The petal selector may repeat indices; the left/right choice is
made for each ordered edge, without assuming that the template is connected. -/

namespace Ex571.Lower
open MvPolynomial SimpleGraph
open scoped Classical Matrix
noncomputable section

/-- Number of readouts. The surplus pays for all root coordinates, the level, and an inverse. -/
def slots (T : Tpl) : ℕ := T.b * Fintype.card T.R + T.a + 2
abbrev Row (T : Tpl) := Fin (slots T) × T.E
abbrev Vars (T : Tpl) := Fin T.b ⊕ Fin T.b
abbrev Col (T : Tpl) := Mon (Vars T) (slots T * T.b)
abbrev Coeff (T : Tpl) := Fin T.a × Col T

def system (T : Tpl) {A : Type} [CommRing A] (c : Coeff T → A)
    (xy : (Fin T.b → A) × (Fin T.b → A)) (i : Fin T.a) : A :=
  ∑ n, monVal (Sum.elim xy.1 xy.2) n * c (i, n)

def loV (T : Tpl) (r : Row T) := T.inc r.1 (T.lo r.2)
def hiV (T : Tpl) (r : Row T) := T.inc r.1 (T.hi r.2)

def leftV (T : Tpl) (o : Row T → Bool) (r : Row T) := if o r then hiV T r else loV T r
def rightV (T : Tpl) (o : Row T → Bool) (r : Row T) := if o r then loV T r else hiV T r

def edgePoint (T : Tpl) {A : Type} (o : Row T → Bool) (v : T.PV (slots T) → Fin T.b → A)
    (r : Row T) : Vars T → A := Sum.elim (v (leftV T o r)) (v (rightV T o r))

def incidence (T : Tpl) {A : Type} [CommRing A] (o : Row T → Bool)
    (v : T.PV (slots T) → Fin T.b → A) : Matrix (Row T) (Col T) A :=
  fun r n ↦ monVal (edgePoint T o v r) n

lemma map_incidence {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (T : Tpl)
    (o : Row T → Bool) (v : T.PV (slots T) → Fin T.b → A) :
    (incidence T o v).map ρ = incidence T o (fun j k ↦ ρ (v j k)) := by
  ext r n
  change ρ (monVal _ n) = monVal _ n
  rw [map_monVal]
  congr 1
  funext k; cases k <;> rfl

structure Chart (T : Tpl) where
  pick : Fin (slots T) → Fin (slots T)
  slot : Fin T.b
  swap : Row T → Bool
  piv : Row T ↪ Col T

instance (T : Tpl) : Fintype (Chart T) :=
  Fintype.ofInjective (fun i : Chart T ↦ (i.pick, i.slot, i.swap, i.piv)) (by
    rintro ⟨w,x,y,z⟩ ⟨a,b,c,d⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩; rfl)

abbrev Input {T : Tpl} (i : Chart T) :=
  (T.PV (slots T) × Fin T.b) ⊕ (Fin T.a × Off i.piv) ⊕ Fin T.a ⊕ Unit

lemma input_lt (T : Tpl) (i : Chart T) : Fintype.card (Input i) < slots T + Fintype.card (Coeff T) := by
  have h : Fintype.card (Row T) + Fintype.card (Off i.piv) = Fintype.card (Col T) :=
    (Fintype.card_sum ..).symm.trans (Fintype.card_congr (pivotEquiv i.piv))
  have hr : Fintype.card (Row T) = slots T * T.b := by simp [Row]
  rw [hr] at h
  simp only [Input, Coeff, Tpl.PV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, ← h]
  calc
    _ = (T.b * Fintype.card T.R + T.a + 1) + T.a * (slots T * T.b + Fintype.card (Off i.piv)) := by ring
    _ < _ := Nat.add_lt_add_right (by simp [slots]) _

def chartValue (T : Tpl) {A : Type} [CommRing A] (u : T.I) (i : Chart T) (x : Input i → A) :
    Fin (slots T) ⊕ Coeff T → A :=
  let v := fun j k ↦ x (.inl (j,k))
  Sum.elim (fun j ↦ v (.inr (i.pick j, u)) i.slot)
    (fun ij ↦ solveCols i.piv (incidence T i.swap v)
      (fun n ↦ x (.inr (.inl (ij.1, n)))) (x (.inr (.inr (.inl ij.1))))
      (x (.inr (.inr (.inr ())))) ij.2)

lemma map_chartValue {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (T : Tpl)
    (u : T.I) (i : Chart T) (x : Input i → A) (j : Fin (slots T) ⊕ Coeff T) :
    ρ (chartValue T u i x j) = chartValue T u i (ρ ∘ x) j := by
  cases j with
  | inl j => rfl
  | inr j => simp only [chartValue, Sum.elim_inr, map_solveCols, map_incidence]; rfl

def chartPoly (T : Tpl) (u : T.I) (i : Chart T) :
    Fin (slots T) ⊕ Coeff T → MvPolynomial (Input i) (ZMod 2) := chartValue T u i X

lemma chartPoly_eval (T : Tpl) {K : Type} [Field K] [Algebra (ZMod 2) K] (u : T.I) (i : Chart T)
    (x : Input i → K) (j : Fin (slots T) ⊕ Coeff T) :
    aeval x (chartPoly T u i j) = chartValue T u i x j := by
  let ρ := (aeval x : MvPolynomial (Input i) (ZMod 2) →ₐ[ZMod 2] K).toRingHom
  have h : ρ ∘ X = x := funext fun k ↦ by simp [ρ]
  exact (map_chartValue ρ T u i X j).trans (congrArg (fun z ↦ chartValue T u i z j) h)

/-- Every actual incidence with distinct ordered edge points, at any level, lies on a chart. -/
lemma charts_cover (T : Tpl) {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : T.I) (k : Fin T.b) (μ : Fin (slots T) → Fin (slots T)) (o : Row T → Bool)
    (v : T.PV (slots T) → Fin T.b → K) (c : Coeff T → K) (l : Fin T.a → K)
    (hd : Function.Injective (edgePoint T o v))
    (hl : ∀ r, system T c (v (leftV T o r), v (rightV T o r)) = l) :
    ∃ (i : Chart T) (x : Input i → K), (fun j ↦ aeval x (chartPoly T u i j)) =
      Sum.elim (fun j ↦ v (.inr (μ j,u)) k) c := by
  let M := incidence T o v
  have hdeg : Fintype.card (Row T) - 1 ≤ slots T * T.b := by simp [Row]
  obtain ⟨p, hp⟩ := exists_pivot M (monMatrix_surjective (edgePoint T o v) hd hdeg)
  let i : Chart T := ⟨μ, k, o, p⟩
  let x : Input i → K := Sum.elim (fun jk ↦ v jk.1 jk.2) (Sum.elim
    (fun ij ↦ c (ij.1, ij.2.val)) (Sum.elim l (fun _ ↦ (M.submatrix id p).det⁻¹)))
  refine ⟨i, x, funext fun j ↦ ?_⟩
  rw [chartPoly_eval]
  cases j with
  | inl j => rfl
  | inr ij =>
    have hm : M *ᵥ (fun n ↦ c (ij.1, n)) = fun _ ↦ l ij.1 :=
      funext fun r ↦ congrFun (hl r) ij.1
    exact congrFun (solveCols_correct p M (fun n ↦ c (ij.1, n)) (l ij.1) hm hp) ij.2

end
end Ex571.Lower
