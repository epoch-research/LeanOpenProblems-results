import Submission.ExtensionTemplate

/-! Realizing the extension from globally disjoint paths and two caps. -/
namespace Ex571.Extension
noncomputable section

variable {T : Tpl} {n t : ℕ} {V : Type} {G : SimpleGraph V}

@[simp] theorem pc_inc (i : Fin t) (v : T.R ⊕ T.I) : T.pc (T.inc i v) = T.col v := by
  cases v <;> rfl

/-- All lists here are oriented from the *template's* low end to its high end.
The cap adjacency hypothesis includes old roots; we use it for coloring, but
do not include those edges in the new template. -/
structure Model (T : Tpl) (n t : ℕ) {V : Type} (G : SimpleGraph V) where
  oldV : T.PV t ↪ V
  capV : Bool ↪ V
  mid : Fin t × T.E → List V
  len : ∀ p, (mid p).length = n
  nodup : ∀ p, (mid p).Nodup
  disj : ∀ p q, p ≠ q → (mid p).Disjoint (mid q)
  old_cap : ∀ v b, oldV v ≠ capV b
  old_mid : ∀ p x, x ∈ mid p → ∀ v, oldV v ≠ x
  cap_mid : ∀ p x, x ∈ mid p → ∀ b, capV b ≠ x
  chain : ∀ i e, (oldV (T.inc i (T.lo e)) :: mid (i,e) ++ [oldV (T.inc i (T.hi e))]).IsChain G.Adj
  capAdj : ∀ v, G.Adj (capV (T.pc v)) (oldV v)

namespace Model
variable (m : Model T n t G)

def inner (p : Fin t × T.E) (j : Fin n) : V := (m.mid p)[j.val]'(by rw [m.len]; exact j.isLt)

theorem inner_mem (p : Fin t × T.E) (j : Fin n) : m.inner p j ∈ m.mid p := List.getElem_mem ..

private def innerEmb : ((Fin t × T.E) × Fin n) ↪ V where
  toFun q := m.inner q.1 q.2
  inj' := by
    rintro ⟨p,j⟩ ⟨q,l⟩ h
    change m.inner p j = m.inner q l at h
    by_cases hp : p = q
    · subst q; have hj := (m.nodup p).getElem_inj_iff.mp h
      rw [Fin.ext hj]
    · exact (m.disj p q hp (m.inner_mem p j) (h ▸ m.inner_mem q l)).elim

private def join {A B : Type} (f : A ↪ V) (g : B ↪ V) (sep : ∀ a b, f a ≠ g b) : A ⊕ B ↪ V where
  toFun := Sum.elim f g
  inj' := by
    rintro (a|b) (a'|b') h
    · exact congrArg Sum.inl (f.injective h)
    · exact (sep _ _ h).elim
    · exact (sep _ _ h.symm).elim
    · exact congrArg Sum.inr (g.injective h)

private abbrev Nodes (T : Tpl) (n t : ℕ) := T.PV t ⊕ (Bool ⊕ ((Fin t × T.E) × Fin n))
private def node : (template T n).PV t → Nodes T n t
  | .inl (.inl r) => .inl (.inl r)
  | .inl (.inr b) => .inr (.inl b)
  | .inr (i,.inl x) => .inl (.inr (i,x))
  | .inr (i,.inr (e,j)) => .inr (.inr ((i,e),j))
private def unnode : Nodes T n t → (template T n).PV t
  | .inl (.inl r) => .inl (.inl r)
  | .inr (.inl b) => .inl (.inr b)
  | .inl (.inr (i,x)) => .inr (i,.inl x)
  | .inr (.inr ((i,e),j)) => .inr (i,.inr (e,j))
private def nodeEmb : (template T n).PV t ↪ Nodes T n t where
  toFun := node
  inj' := (show Function.LeftInverse unnode (node (T := T) (n := n) (t := t)) by
    rintro ((r|b)|⟨i,x|⟨e,j⟩⟩) <;> rfl).injective

/-- The power shares old roots and caps, but gives each copy its own interiors. -/
def embed : (template T n).PV t ↪ V :=
  nodeEmb.trans (join m.oldV (join m.capV m.innerEmb (fun b q => m.cap_mid _ _ (m.inner_mem q.1 q.2) b))
    (by rintro v (b|q); exact m.old_cap v b; exact m.old_mid _ _ (m.inner_mem q.1 q.2) v))

@[simp] theorem embed_old (i : Fin t) (v : T.R ⊕ T.I) :
    m.embed ((template T n).inc i (old v)) = m.oldV (T.inc i v) := by cases v <;> rfl
@[simp] theorem embed_cap (i : Fin t) (b : Bool) : m.embed ((template T n).inc i (cap b)) = m.capV b := rfl
@[simp] theorem embed_inside (i : Fin t) (e : T.E) (j : Fin n) :
    m.embed ((template T n).inc i (inside e j)) = m.inner (i,e) j := rfl

private def path (i : Fin t) (e : T.E) : List V :=
  m.oldV (T.inc i (T.lo e)) :: m.mid (i,e) ++ [m.oldV (T.inc i (T.hi e))]
private theorem path_len (i : Fin t) (e : T.E) : (m.path i e).length = n+2 := by simp [path, m.len]

private theorem embed_pt (i : Fin t) (e : T.E) (j : ℕ) (hj : j ≤ n+1) :
    m.embed ((template T n).inc i (pt n e j)) = (m.path i e)[j]'(by rw [m.path_len]; omega) := by
  cases j with
  | zero => simp [path]
  | succ l =>
    by_cases hl : l < n
    · rw [pt_mid e (⟨l,hl⟩ : Fin n), m.embed_inside]
      simp [inner, path, List.getElem_append_left (show l < (m.mid (i,e)).length by simpa [m.len] using hl)]
    · have heq : l = n := by omega
      subst l
      simp [path, List.getElem_append_right (show (m.mid (i,e)).length ≤ n by rw [m.len]), m.len]

private theorem step_adj (i : Fin t) (e : T.E) (j : ℕ) (hj : j < n+1) :
    G.Adj (m.embed ((template T n).inc i (pt n e j)))
      (m.embed ((template T n).inc i (pt n e (j+1)))) := by
  rw [m.embed_pt i e j (by omega), m.embed_pt i e (j+1) (by omega)]
  exact List.isChain_iff_getElem.mp (show (m.path i e).IsChain G.Adj from m.chain i e) j (by rw [m.path_len]; omega)

private theorem other_color {c : V → Bool} (hp : Proper G c) {x y : V} (h : G.Adj x y) : c y = !(c x) := by
  have hne := hp h; cases hx : c x <;> cases hy : c y <;> simp_all
private theorem xor_flip (a b : Bool) : (!(xor a b)) = xor (!a) b := by cases a <;> cases b <;> rfl

include m in
/-- A single used edge fixes the relative colors of both caps. This works even
when a cap is isolated *in the template*, and when the subdivision length is even. -/
theorem seen {c : V → Bool} (hp : Proper G c) (ht : 0 < t) (hb : 0 < T.b) : (template T n).Seen t G c := by
  let base := !(c (m.capV false))
  have oldCol (v : T.PV t) : c (m.oldV v) = !(c (m.capV (T.pc v))) := other_color hp (m.capAdj v)
  have along (i : Fin t) (e : T.E) (j : ℕ) (hj : j ≤ n+1) :
      c (m.embed ((template T n).inc i (pt n e j))) = xor (parity j) base := by
    induction j with
    | zero => simp [oldCol, T.clo, parity, base]
    | succ j ih => rw [other_color hp (m.step_adj i e j (by omega)), ih (by omega), xor_flip]; rfl
  have capLaw (b : Bool) : (!(c (m.capV b))) = xor (side n b) base := by
    cases b with
    | false => simp [side, base]
    | true =>
      obtain ⟨e⟩ := Fintype.card_pos_iff.mp hb
      simpa [oldCol, T.chi, side] using along ⟨0,ht⟩ e (n+1) (by rfl)
  refine ⟨m.embed, base, ?_, ?_⟩
  · rintro ((r|b)|⟨i,x|⟨e,j⟩⟩)
    · exact (oldCol (.inl r)).trans (capLaw _)
    · change c (m.capV b) = xor (!(side n b)) base
      rw [← xor_flip, ← capLaw, Bool.not_not]
    · exact (oldCol (.inr (i,x))).trans (capLaw _)
    · change c (m.inner (i,e) j) = xor (parity (j.val+1)) base
      simpa using along i e (j.val+1) (by omega)
  · intro i z
    have raw : G.Adj (m.embed ((template T n).inc i (src z))) (m.embed ((template T n).inc i (dst z))) := by
      rcases z with ⟨e,j⟩|x
      · exact m.step_adj i e j j.isLt
      · exact m.capAdj (.inr (i,x))
    change G.Adj (m.embed ((template T n).inc i (low z))) (m.embed ((template T n).inc i (high z)))
    cases hc : color (src z) <;> simp [low, high, hc, raw, raw.symm]

end Model
end
end Ex571.Extension
