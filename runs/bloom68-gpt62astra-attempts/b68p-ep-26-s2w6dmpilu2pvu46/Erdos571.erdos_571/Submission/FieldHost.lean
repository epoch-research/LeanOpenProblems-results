import Submission.Model
import Submission.FiniteCharts

/-! The linear-form dictionary for a bipartite evaluation graph, and the charts of
its actual labelled subgraphs.  A chart chooses both endpoints in host-side order
for every edge.  No common orientation of different components is required. -/

namespace E571.FieldConstruction
open Function Finset MvPolynomial Erdos571FiniteCharts
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Both sides use this many scalar coordinates; on the right we split them into
free coordinates `N` and values `L`. -/
abbrev W (N L : Type) := N ⊕ L
abbrev D (N L : Type) := W N L ⊕ N
abbrev Host (N L K : Type) := (W N L → K) ⊕ ((N → K) × (L → K))
abbrev Col (N L k : Type) (m : ℕ) := (D N L → k) × Fin m

variable {N L k K : Type}

def coords : Host N L K → W N L → K := Sum.elim id (fun uv ↦ Sum.elim uv.1 uv.2)

def rightSide : Host N L K → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

/-- Adding a constant side tag makes the marked vectors injective even across sides.
In the charts the tag is a choice of constants, not an extra variable per vertex. -/
def tagged [Zero K] [One K] (v : Host N L K) : Option (W N L) → K
  | none => if rightSide v then 1 else 0
  | some i => coords v i

theorem tagged_injective [Field K] : Injective (tagged (N := N) (L := L) (K := K)) := by
  rintro (x | ⟨u,v⟩) (x' | ⟨u',v'⟩) h
  · exact congrArg Sum.inl (funext fun i ↦ congrFun h (some i))
  · simpa [tagged, rightSide] using congrFun h none
  · simpa [tagged, rightSide] using congrFun h none
  · exact congrArg Sum.inr (Prod.ext (funext fun i ↦ congrFun h (some (.inl i)))
      (funext fun i ↦ congrFun h (some (.inr i))))

section Dictionary
variable [Field k] [Fintype k] [Fintype N] [Fintype L] [Field K] [Algebra k K]

def hashValue (w : D N L → K) (s : D N L → k) : K := ∑ i, w i * algebraMap k K (s i)

/-- A coefficient for each occurrence of a power of a form, including repeated functions. -/
def dictValue {m : ℕ} (c : L × Col N L k m → K) (x : W N L → K) (u : N → K) (l : L) : K :=
  ∑ s : Col N L k m, hashValue (Sum.elim x u) s.1 ^ s.2.val * c (l,s)

theorem separating_hash {m : ℕ} (w : Fin m → D N L → K) (hw : Injective w)
    (hk : m ^ 2 < Fintype.card k) : ∃ s : D N L → k, Injective (fun e ↦ hashValue (w e) s) := by
  classical
  let S := univ.image (algebraMap k K)
  have hS : Fintype.card (Fin m) ^ 2 < S.card := by
    simpa [S, card_image_of_injective _ (algebraMap k K).injective] using hk
  obtain ⟨v,hv,hi⟩ := exists_separating_form w hw S hS
  have hv' (i) : ∃ a : k, algebraMap k K a = v i := by simpa [S] using hv i
  choose s hs using hv'
  exact ⟨s, by simpa only [hashValue, hs] using hi⟩
end Dictionary

variable {m : ℕ} {P H : Type}

/-- The pivot columns comprise all powers of the selected form. -/
def splitCols {A : Type} (s : A) (m : ℕ) : Fin m ⊕ ({s' : A // s' ≠ s} × Fin m) ≃ A × Fin m := by
  classical
  exact {
    toFun := Sum.elim (fun e ↦ (s,e)) (fun u ↦ (u.1.val,u.2))
    invFun := fun (a,e) ↦ if h : a = s then .inl e else .inr (⟨a,h⟩,e)
    left_inv := by rintro (e | ⟨⟨a,ha⟩,e⟩) <;> simp [*]
    right_inv := by rintro ⟨a,e⟩; by_cases h : a = s <;> simp [h] }

/-- Overcount the charts: arbitrary choices of two vertex labels for each row are fine.
Only the coverage assertion will require that they really are the incident vertices. -/
structure Chart (P H N L k : Type) (m : ℕ) where
  ends : Fin m → P × P
  pos : Option (W N L)
  side : H → Bool
  form : D N L → k

instance [Fintype P] [Fintype H] [Fintype N] [Fintype L] [Fintype k] : Fintype (Chart P H N L k m) :=
  Fintype.ofEquiv ((Fin m → P × P) × Option (W N L) × (H → Bool) × (D N L → k))
    { toFun := fun (a,b,c,d) ↦ ⟨a,b,c,d⟩
      invFun := fun j ↦ (j.ends,j.pos,j.side,j.form)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

section Polys
variable [Field k] [Fintype N] [Fintype L]

def inputPol (j : Chart P H N L k m) (e : Fin m) : D N L → MvPolynomial (P × W N L) k :=
  Sum.elim (fun i ↦ X ((j.ends e).1,i)) (fun n ↦ X ((j.ends e).2,Sum.inl n))

def mat (j : Chart P H N L k m) : Matrix (Fin m) (Col N L k m) (MvPolynomial (P × W N L) k) :=
  fun e s ↦ (∑ i, inputPol j e i * C (s.1 i)) ^ s.2.val

def rhs (j : Chart P H N L k m) (l : L) (e : Fin m) : MvPolynomial (P × W N L) k :=
  X ((j.ends e).2,Sum.inr l)

def mark (mk : H → P) (j : Chart P H N L k m) (h : H) : MvPolynomial (P × W N L) k :=
  match j.pos with
  | some i => X (mk h,i)
  | none => if j.side h then 1 else 0
end Polys

/-- A list of distinct actual interpolation inputs, with known incident vertices and
a specified coordinate of the markers, gives a covering nonsingular chart. -/
theorem describe_tuple [Field k] [Fintype k] [Fintype N] [Fintype L] [Field K] [Algebra k K]
    (hk : m ^ 2 < Fintype.card k) (c : L × Col N L k m → K)
    (mk : H → P) (g : P → Host N L K) (ends : Fin m → P × P)
    (x : Fin m → W N L → K) (u : Fin m → N → K)
    (hw : Injective fun e ↦ Sum.elim (x e) (u e))
    (hx : ∀ e, g (ends e).1 = .inl (x e))
    (hu : ∀ e, g (ends e).2 = .inr (u e, dictValue c (x e) (u e))) (i : Option (W N L)) :
    ∃ (j : Chart P H N L k m) (z : P × W N L → K),
      (∀ h, tagged (g (mk h)) i = aeval z (mark mk j h)) ∧
      (Matrix.of fun e d : Fin m ↦ aeval z (mat j e (splitCols j.form m (.inl d)))).det ≠ 0 ∧
      (∀ l e, ∑ s, aeval z (mat j e s) * c (l,s) = aeval z (rhs j l e)) := by
  classical
  obtain ⟨v,hv⟩ := separating_hash _ hw hk
  let j : Chart P H N L k m := ⟨ends, i, fun h ↦ rightSide (g (mk h)), v⟩
  let z (p : P × W N L) := coords (g p.1) p.2
  have hi (e : Fin m) (d : D N L) : aeval z (inputPol j e d) = Sum.elim (x e) (u e) d := by
    cases d <;> simp [inputPol, j, z, hx, hu, coords]
  have hA (e : Fin m) (s : Col N L k m) :
      aeval z (mat j e s) = hashValue (Sum.elim (x e) (u e)) s.1 ^ s.2.val := by
    simp [mat, hashValue, hi]
  refine ⟨j,z,?_,?_,?_⟩
  · intro h
    cases i with
    | none => cases hs : rightSide (g (mk h)) <;> simp [mark, tagged, j, hs]
    | some i => simp [mark, tagged, j, z]
  · have hd : (Matrix.of fun e d : Fin m ↦ aeval z (mat j e (splitCols j.form m (.inl d)))) =
        Matrix.vandermonde (fun e ↦ hashValue (Sum.elim (x e) (u e)) v) := by
      ext e d
      exact hA e (v,d)
    rw [hd]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv
  · intro l e
    simp only [hA, rhs, aeval_X]
    change _ = coords (g (ends e).2) (.inr l)
    rw [hu]
    rfl

end
end E571.FieldConstruction
