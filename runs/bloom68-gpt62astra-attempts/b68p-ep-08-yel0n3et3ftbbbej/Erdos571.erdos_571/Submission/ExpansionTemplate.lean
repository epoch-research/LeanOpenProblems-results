import Submission.Template

/-! The labelled template for an anchored subdivision. A path with `k` private
interiors has vertex positions `Fin (k+2)` and edge positions `Fin (k+1)`. -/

namespace Erdos571.Expansion

variable (P : Template) (k : ℕ)

abbrev Roots := P.R ⊕ Bool
abbrev Nonroots := P.U ⊕ (P.E × Fin k)
abbrev Vertex := Roots P ⊕ Nonroots P k
abbrev Label := (P.E × Fin (k+1)) ⊕ P.U

def old : P.R ⊕ P.U → Vertex P k := Sum.map Sum.inl Sum.inl
abbrev pole (b : Bool) : Vertex P k := .inl (.inr b)
abbrev mid (e : P.E) (j : Fin k) : Vertex P k := .inr (.inr (e,j))

@[simp] private theorem old_eq {x y} : old P k x = old P k y ↔ x = y := by
  cases x <;> cases y <;> simp [old]

@[simp] private theorem old_ne_mid (x e j) : old P k x ≠ mid P k e j := by
  cases x <;> simp [old]

@[simp] private theorem mid_ne_old (e j x) : mid P k e j ≠ old P k x := (old_ne_mid P k x e j).symm

@[simp] private theorem old_ne_pole (x b) : old P k x ≠ pole P k b := by
  cases x <;> simp [old]

/-- Read a path at any position, including its two (possibly shared) ends. -/
def point (e : P.E) : Fin (k+2) → Vertex P k :=
  Fin.cons (old P k (P.src e)) (Fin.snoc (mid P k e) (old P k (P.dst e)))

@[simp] theorem point_zero (e) : point P k e 0 = old P k (P.src e) := by simp [point]
@[simp] theorem point_last (e) : point P k e (Fin.last (k+1)) = old P k (P.dst e) := by
  simp [point]
@[simp] theorem point_mid (e) (j : Fin k) : point P k e j.castSucc.succ = mid P k e j := by
  simp [point]

@[elab_as_elim] private theorem positionCases {k : ℕ} {M : Fin (k+2) → Prop}
    (first : M 0) (middle : ∀ j : Fin k, M j.castSucc.succ) (last : M (Fin.last (k+1)))
    (j : Fin (k+2)) : M j := Fin.cases first (Fin.lastCases last middle) j

private theorem point_injective (e) : Function.Injective (point P k e) := by
  have hsd : P.src e ≠ P.dst e := fun h => P.proper e (congrArg P.col h)
  intro a b h
  cases a using positionCases <;> cases b using positionCases <;>
    simp_all [Ne.symm hsd]

private theorem label_of_point_eq_mid {e d j q} (h : point P k e j = mid P k d q) : e = d := by
  cases j using positionCases <;> simp_all

private theorem point_ne_pole (e b j) : point P k e j ≠ pole P k b := by
  cases j using positionCases <;> simp

/-- Colors of old vertices are unchanged for even `k` and coincide for odd `k`. -/
def base (k : ℕ) (b : Bool) : Bool := if k % 2 = 0 then b else false

private def alternate (b : Bool) (n : ℕ) : Bool := if n % 2 = 0 then b else !b

private theorem alternate_succ (b n) : alternate b (n+1) = !(alternate b n) := by
  by_cases hn : n % 2 = 0
  · simp [alternate, hn, show (n+1) % 2 ≠ 0 by omega]
  · simp [alternate, hn, show (n+1) % 2 = 0 by omega]

private theorem alternate_end {x y : Bool} (h : x ≠ y) :
    alternate (base k x) (k+1) = base k y := by
  by_cases hk : k % 2 = 0
  · cases x <;> cases y <;> simp_all [base, alternate, show (k+1) % 2 ≠ 0 by omega]
  · simp [base, alternate, hk, show (k+1) % 2 = 0 by omega]

def color : Vertex P k → Bool
  | .inl (.inl r) => base k (P.col (.inl r))
  | .inl (.inr b) => !(base k b)
  | .inr (.inl u) => base k (P.col (.inr u))
  | .inr (.inr (e,j)) => alternate (base k (P.col (P.src e))) (j.val+1)

@[simp] theorem color_old (x) : color P k (old P k x) = base k (P.col x) := by cases x <;> rfl

theorem attachment_colors (x) : color P k (pole P k (P.col x)) ≠ color P k (old P k x) := by
  rw [color_old]; change (!(base k (P.col x))) ≠ base k (P.col x); cases base k (P.col x) <;> decide

private theorem color_point (e j) :
    color P k (point P k e j) = alternate (base k (P.col (P.src e))) j.val := by
  cases j using positionCases with
  | first => simp [alternate]
  | middle j => rw [point_mid]; rfl
  | last => simp only [point_last, color_old, Fin.val_last, alternate_end k (P.proper e)]

theorem segment_colors (e) (j : Fin (k+1)) :
    color P k (point P k e j.castSucc) ≠ color P k (point P k e j.succ) := by
  rw [color_point, color_point, Fin.val_succ, Fin.val_castSucc, alternate_succ]
  cases alternate (base k (P.col (P.src e))) j.val <;> decide

def src : Label P k → Vertex P k
  | .inl (e,j) => point P k e j.castSucc
  | .inr u => pole P k (P.col (.inr u))

def dst : Label P k → Vertex P k
  | .inl (e,j) => point P k e j.succ
  | .inr u => old P k (.inr u)

/-- With at least one interior, every segment contains a private vertex. -/
private theorem touches_mid (hk : 0 < k) (j : Fin (k+1)) :
    (∃ q : Fin k, j.castSucc = q.castSucc.succ) ∨ (∃ q : Fin k, j.succ = q.castSucc.succ) := by
  cases j using Fin.cases with
  | zero => exact Or.inr ⟨⟨0,hk⟩,rfl⟩
  | succ q => exact Or.inl ⟨q,rfl⟩

private theorem independent (a : Label P k) :
    (∃ u, src P k a = Sum.inr u) ∨ (∃ u, dst P k a = Sum.inr u) := by
  rcases a with ⟨e,j⟩ | u
  · cases k with
    | zero =>
      have hj : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      subst j
      change (∃ u, point P 0 e 0 = Sum.inr u) ∨ (∃ u, point P 0 e (Fin.last 1) = Sum.inr u)
      rw [point_zero, point_last]
      rcases P.independent e with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact Or.inl ⟨.inl u, by rw [hu]; rfl⟩
      · exact Or.inr ⟨.inl u, by rw [hu]; rfl⟩
    | succ k =>
      rcases touches_mid _ (Nat.succ_pos _) j with ⟨q, h⟩ | ⟨q,h⟩
      · exact Or.inl ⟨.inr (e,q), by simpa only [src,h] using point_mid P _ e q⟩
      · exact Or.inr ⟨.inr (e,q), by simpa only [dst,h] using point_mid P _ e q⟩
  · exact Or.inr ⟨.inl u,rfl⟩

private theorem segment_label {e d : P.E} {j l : Fin (k+1)}
    (h : s(point P k e j.castSucc, point P k e j.succ) =
      s(point P k d l.castSucc, point P k d l.succ)) : e = d := by
  cases k with
  | zero =>
    have hj : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    have hl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst j; subst l
    change s(point P 0 e 0, point P 0 e (Fin.last 1)) =
      s(point P 0 d 0, point P 0 d (Fin.last 1)) at h
    apply P.uniq
    simpa only [Sym2.eq_iff, point_zero, point_last, old_eq] using h
  | succ k =>
    rcases touches_mid _ (Nat.succ_pos _) l with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
      rw [hq, point_mid] at h <;> rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      first | exact label_of_point_eq_mid P _ h₁ | exact label_of_point_eq_mid P _ h₂

private theorem uniq : Function.Injective (fun a : Label P k => s(src P k a, dst P k a)) := by
  rintro (⟨e,j⟩ | u) (⟨d,l⟩ | v) h
  · have he := segment_label P k h
    subst d
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have h' : j.castSucc = l.castSucc := point_injective P k e h₁
      rw [Fin.castSucc_inj.mp h']
    · have h' : j.castSucc = l.succ := point_injective P k e h₁
      have h'' : j.succ = l.castSucc := point_injective P k e h₂
      have := congrArg Fin.val h'; have := congrArg Fin.val h''
      simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
  · rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact (point_ne_pole P k _ _ _ h₁).elim
    · exact (point_ne_pole P k _ _ _ h₂).elim
  · rcases Sym2.eq_iff.mp h.symm with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact (point_ne_pole P k _ _ _ h₁).elim
    · exact (point_ne_pole P k _ _ _ h₂).elim
  · rcases Sym2.eq_iff.mp h with ⟨_,h₂⟩ | ⟨h₁,_⟩
    · simpa [dst,old] using h₂
    · exact (old_ne_pole P k _ _ h₁.symm).elim

/-- Keep both poles as roots, even when no nonroot uses one of them. -/
def template : Template where
  R := Roots P
  U := Nonroots P k
  E := Label P k
  src := src P k
  dst := dst P k
  col := color P k
  proper := by rintro (⟨e,j⟩ | u); exact segment_colors P k e j; exact attachment_colors P k (.inr u)
  uniq := uniq P k
  independent := independent P k

theorem card_nonroots : Fintype.card (template P k).U = Fintype.card P.U + k * Fintype.card P.E := by
  change Fintype.card (P.U ⊕ (P.E × Fin k)) = _
  simp [Nat.mul_comm]

theorem card_labels : Fintype.card (template P k).E = (k+1) * Fintype.card P.E + Fintype.card P.U := by
  change Fintype.card ((P.E × Fin (k+1)) ⊕ P.U) = _
  simp [Nat.mul_comm]

end Erdos571.Expansion
