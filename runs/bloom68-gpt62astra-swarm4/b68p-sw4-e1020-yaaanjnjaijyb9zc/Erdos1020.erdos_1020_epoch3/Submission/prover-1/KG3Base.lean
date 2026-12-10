import Submission.KG3Scalar

/-! # Functions on a uniform slice for the Kneser hole certificate -/
namespace K3Flags
open Finset
noncomputable section

abbrev Slice (n r : ℕ) := ↥((univ : Finset (Fin n)).powersetCard r)

variable {n r : ℕ}

@[simp] lemma slice_card (A : Slice n r) : A.val.card = r := (mem_powersetCard.mp A.property).2
@[simp] lemma card_slice (n r : ℕ) : Fintype.card (Slice n r) = n.choose r := by
  simp [Slice]

def mean (f : Slice n r → ℝ) : ℝ := (∑ A, f A)/(n.choose r : ℝ)
def dot (f g : Slice n r → ℝ) : ℝ := mean fun A ↦ f A * g A

def K (f : Slice n r → ℝ) (A : Slice n r) : ℝ :=
  (∑ B, if Disjoint A.val B.val then f B else 0) / ((n-r).choose r : ℝ)

def ind (F : Finset (Finset (Fin n))) (A : Slice n r) : ℝ := if A.val ∈ F then 1 else 0

def inc (i : Fin n) (A : Slice n r) : ℝ := if i ∈ A.val then 1 else 0

def rho (n r : ℕ) : ℝ := r * ((n:ℝ)-r) / (n * ((n:ℝ)-1))
def coef (f : Slice n r → ℝ) (i : Fin n) : ℝ := (dot f (inc i) - (r:ℝ)/n * mean f) / rho n r

def levelSq (f : Slice n r → ℝ) : ℝ := rho n r * ∑ i, (coef f i)^2
def levelNorm (f : Slice n r → ℝ) : ℝ := Real.sqrt (levelSq f)

def Left (F : Finset (Finset (Fin n))) : Prop := ∀ e ∈ F, ∀ j ∈ e, ∀ i : Fin n, i < j → i ∉ e → insert i (e.erase j) ∈ F

def NoThree (F : Finset (Finset (Fin n))) : Prop := ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F,
    Disjoint A B → Disjoint A C → ¬ Disjoint B C

def massPair (x : Slice n r → ℝ) (A : Slice n r) : ℝ := x A * K x A

def gap (x : Slice n r → ℝ) (A : Slice n r) : ℝ := x A * (1-K x A/p r)

end
end K3Flags
