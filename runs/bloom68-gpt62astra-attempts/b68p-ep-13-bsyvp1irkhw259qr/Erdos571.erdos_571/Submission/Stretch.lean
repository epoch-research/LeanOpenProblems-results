import Submission.Base
namespace T571

abbrev SV (D : Diagram) (m : ℕ) := (D.V ⊕ (D.E × Fin m)) ⊕ Bool
abbrev SE (D : Diagram) (m : ℕ) := (D.E × Fin (m+1)) ⊕ D.V

def old (D : Diagram) (m : ℕ) (v : D.V) : SV D m := .inl (.inl v)
def mid (D : Diagram) (m : ℕ) (e : D.E) (j : Fin m) : SV D m := .inl (.inr (e,j))
def anc (D : Diagram) (m : ℕ) (c : Bool) : SV D m := .inr c

def pos (D : Diagram) (m : ℕ) (e : D.E) : ℕ → SV D m
  | 0 => old D m (D.src e)
  | j+1 => if h : j < m then mid D m e ⟨j,h⟩ else old D m (D.dst e)

def stretchSrc (D : Diagram) (m : ℕ) : SE D m → SV D m
  | .inl (e,j) => pos D m e j.val
  | .inr v => old D m v

def stretchDst (D : Diagram) (m : ℕ) : SE D m → SV D m
  | .inl (e,j) => pos D m e (j.val+1)
  | .inr v => anc D m (D.col v)

def poleCol (m : ℕ) (c : Bool) := if m % 2 = 0 then c else false

def stretchCol (D : Diagram) (m : ℕ) : SV D m → Bool
  | .inl (.inl v) => poleCol m (D.col v)
  | .inl (.inr (e,j)) => poleCol m (D.col (D.src e)) ^^ decide (j.val % 2 = 0)
  | .inr c => !(poleCol m c)

private theorem proper_stretch (D : Diagram) (m : ℕ) (e : SE D m) :
    stretchCol D m (stretchSrc D m e) ≠ stretchCol D m (stretchDst D m e) := by
  cases e with
  | inr v => simp [stretchSrc, stretchDst, old, anc, stretchCol]
  | inl e =>
    rcases e with ⟨e,⟨j,hj⟩⟩
    change stretchCol D m (pos D m e j) ≠ stretchCol D m (pos D m e (j+1))
    have hc := D.proper e
    cases j with
    | zero =>
      by_cases h : 0 < m
      · simp [pos,h,mid,old,stretchCol]
      · have hm : m = 0 := by omega
        simpa [hm,pos,old,stretchCol,poleCol] using hc
    | succ j =>
      have h : j < m := by omega
      by_cases h' : j+1 < m
      · simp only [pos, dif_pos h, dif_pos h', mid, stretchCol]
        cases poleCol m (D.col (D.src e)) <;> simp <;> omega
      · have hm : m = j+1 := by omega
        simp only [pos, dif_pos h, dif_neg h', mid, old, stretchCol]
        simp only [poleCol, hm]
        by_cases he : j % 2 = 0
        · have ho : (j+1)%2 ≠ 0 := by omega
          simp [ho,he]
        · have ho : (j+1)%2 = 0 := by omega
          simpa [ho,he] using hc

def stretch (D : Diagram) (m : ℕ) : Diagram where
  V := SV D m
  E := SE D m
  src := stretchSrc D m
  dst := stretchDst D m
  col := stretchCol D m
  proper := proper_stretch D m

end T571
