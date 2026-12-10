import Submission.Net

namespace E571.Tile
open SimpleGraph

variable (T : E571.Tile) {p : ℕ}

abbrev PowerV (T : Tile) (p : ℕ) := T.R ⊕ (Fin p × T.U)

def slot (i : Fin p) : T.R ⊕ T.U → T.PowerV p := Sum.map id (Prod.mk i)

def old : T.PowerV p → T.R ⊕ T.U := Sum.map id Prod.snd

@[simp] theorem old_slot (i : Fin p) (x : T.R ⊕ T.U) : T.old (T.slot i x) = x := by cases x <;> rfl

def powerNet (p : ℕ) : Net (T.PowerV p) (Fin p × T.E) where
  col x := T.net.col (T.old x)
  src e := T.slot e.1 (T.net.src e.2)
  dst e := T.slot e.1 (T.net.dst e.2)
  color_src e := by simp [T.net.color_src]
  color_dst e := by simp [T.net.color_dst]
  unique := by
    rintro ⟨i,e⟩ ⟨j,f⟩ hh
    have h₁ := congrArg Prod.fst hh
    have h₂ := congrArg Prod.snd hh
    change T.slot i (T.net.src e) = T.slot j (T.net.src f) at h₁
    change T.slot i (T.net.dst e) = T.slot j (T.net.dst f) at h₂
    have h : e = f := T.net.unique (Prod.ext (by simpa using congrArg T.old h₁) (by simpa using congrArg T.old h₂))
    subst f
    obtain ⟨u,h | h⟩ := T.touches e
    · rw [h] at h₁
      have := congrArg Prod.fst (Sum.inr.inj h₁)
      exact Prod.ext this rfl
    · rw [h] at h₂
      have := congrArg Prod.fst (Sum.inr.inj h₂)
      exact Prod.ext this rfl

theorem slot_adj (i : Fin p) {x y : T.R ⊕ T.U} (h : T.net.graph.Adj x y) :
    (T.powerNet p).graph.Adj (T.slot i x) (T.slot i y) := by
  obtain ⟨e, he⟩ := h
  exact ⟨(i,e),congrArg (Sym2.map (T.slot i)) he⟩

theorem power_conn (hp : 0 < p) : (T.powerNet p).graph.Preconnected := by
  let r0 : T.R := Classical.choice inferInstance
  let join (x : T.PowerV p) : (T.powerNet p).graph.Reachable (.inl r0) x := by
    have go (i : Fin p) (y : T.R ⊕ T.U) : (T.powerNet p).graph.Reachable (.inl r0) (T.slot i y) :=
      (T.conn (.inl r0) y).map (show T.net.graph →g (T.powerNet p).graph from ⟨T.slot i,fun h => T.slot_adj i h⟩)
    cases x with
    | inl r => exact go ⟨0,hp⟩ (.inl r)
    | inr s => exact go s.1 (.inr s.2)
  exact fun x y => (join x).symm.trans (join y)

theorem root_independent (x y : T.R) : ¬T.net.graph.Adj (.inl x) (.inl y) := by
  rintro ⟨e,h⟩
  obtain ⟨u,hr|hr⟩ := T.touches e <;> rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp_all

theorem lower_power_le (p : ℕ) : E571Lower.purePower T.net.graph p ≤ (T.powerNet (p+1)).graph.comap
    (Sum.map id (Prod.map Fin.castSucc id) : T.PowerV p → T.PowerV (p+1)) := by
  rintro (r|⟨i,u⟩) (s|⟨j,v⟩) ⟨he,hj⟩
  · exact (T.root_independent r s he).elim
  · exact T.slot_adj j.castSucc (x := .inl r) (y := .inr v) he
  · exact T.slot_adj i.castSucc (x := .inr u) (y := .inl s) he
  · change i = j at hj
    subst j
    exact T.slot_adj i.castSucc (x := .inr u) (y := .inr v) he

theorem lower_power_contained (p : ℕ) : E571Lower.purePower T.net.graph p ⊑ (T.powerNet (p+1)).graph := by
  let f : T.PowerV p → T.PowerV (p+1) := Sum.map id (Prod.map Fin.castSucc id)
  have hf : Function.Injective f := by
    rintro (r|⟨i,u⟩) (s|⟨j,v⟩) h <;> simp_all [f, Fin.ext_iff]
  exact ⟨⟨⟨f,fun h => T.lower_power_le p h⟩,hf⟩⟩

end E571.Tile
