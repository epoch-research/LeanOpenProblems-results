import Submission.Framework
import Submission.Power
import Submission.PatternStepLift

namespace Apex571
open Power571 SimpleGraph Function
open scoped Sym2

structure Colored {r a b : ℕ} (P : Pattern r a b) where
  col : BaseV r a → Bool
  edge : ∀ i, col (P.u i) ≠ col (P.v i)

def colorPower {r a t : ℕ} (col : BaseV r a → Bool) : PowerV r a t → Bool :=
  Sum.elim (fun v => col (.inl v)) (fun x => col (.inr x.2))

@[simp] theorem colorPower_inl {r a t : ℕ} (col : BaseV r a → Bool) (x : Fin r) :
    colorPower (t := t) col (.inl x) = col (.inl x) := rfl

@[simp] theorem colorPower_inr {r a t : ℕ} (col : BaseV r a → Bool) (j : Fin t) (x : Fin a) :
    colorPower col (.inr (j,x)) = col (.inr x) := rfl

@[simp] theorem colorPower_liftV {r a t : ℕ} (col : BaseV r a → Bool) (j : Fin t)
    (x : BaseV r a) : colorPower col (liftV j x) = col x := by cases x <;> rfl

section Orientation
variable {r a b : ℕ} {P : Pattern r a b} (co : Colored P)

/-- Orient the old edge list from the false shore to the true shore. -/
def Colored.baseBi : Bi (BaseV r a) (Fin b) where
  color := co.col
  left i := if co.col (P.u i) = false then P.u i else P.v i
  right i := if co.col (P.u i) = false then P.v i else P.u i
  cleft i := by
    have h := co.edge i
    cases h₁ : co.col (P.u i) <;> cases h₂ : co.col (P.v i) <;> simp_all
  cright i := by
    have h := co.edge i
    cases h₁ : co.col (P.u i) <;> cases h₂ : co.col (P.v i) <;> simp_all
  inj := by
    intro i k h
    apply P.uniqueEdge
    have perm (i : Fin b) :
        s(if co.col (P.u i) = false then P.u i else P.v i,
          if co.col (P.u i) = false then P.v i else P.u i) = s(P.u i, P.v i) := by
      split <;> simp_all [Sym2.eq_swap]
    change s(P.u i, P.v i) = s(P.u k, P.v k)
    rw [← perm i, ← perm k]
    exact congrArg (fun p : BaseV r a × BaseV r a => s(p.1, p.2)) h

theorem Colored.baseBi_nonroot (i : Fin b) :
    (co.baseBi.left i).isRight ∨ (co.baseBi.right i).isRight := by
  cases h : co.col (P.u i) <;> simpa [Colored.baseBi, h, or_comm] using P.nonroot i

private theorem copy_of_private {r a t : ℕ} {j k : Fin t} (v : BaseV r a) (hv : v.isRight)
    (h : liftV j v = liftV k v) : j = k := by
  cases v with
  | inl _ => cases hv
  | inr _ => exact congrArg Prod.fst (Sum.inr.inj h)

end Orientation

/-- The named edges of a power are indexed faithfully by (copy, old edge):
forgetting the copy identifies the old edge, and a private end identifies the copy. -/
noncomputable def Colored.bi {r a b : ℕ} {P : Pattern r a b} (co : Colored P) (t : ℕ) :
    Bi (PowerV r a t) (Fin t × Fin b) where
  color := colorPower co.col
  left e := liftV e.1 (co.baseBi.left e.2)
  right e := liftV e.1 (co.baseBi.right e.2)
  cleft e := (colorPower_liftV ..).trans (co.baseBi.cleft e.2)
  cright e := (colorPower_liftV ..).trans (co.baseBi.cright e.2)
  inj := by
    rintro ⟨j,i⟩ ⟨k,d⟩ h
    obtain ⟨hl,hr⟩ := Prod.mk.inj h
    let forget : PowerV r a t → BaseV r a := Sum.map id Prod.snd
    have hf (n : Fin t) (x : BaseV r a) : forget (liftV n x) = x := by cases x <;> rfl
    have hi : i = d := co.baseBi.inj (Prod.ext
      (by simpa only [hf] using congrArg forget hl) (by simpa only [hf] using congrArg forget hr))
    subst d
    rcases co.baseBi_nonroot i with h | h
    · exact Prod.ext (copy_of_private _ h hl) rfl
    · exact Prod.ext (copy_of_private _ h hr) rfl

section PowerEdges
variable {r a b : ℕ} {P : Pattern r a b} (co : Colored P) (t : ℕ)

@[simp] theorem Colored.bi_color (v : PowerV r a t) : (co.bi t).color v = colorPower co.col v := rfl

@[simp] theorem Colored.bi_left (j : Fin t) (i : Fin b) :
    (co.bi t).left (j,i) = if co.col (P.u i) = false then liftV j (P.u i) else liftV j (P.v i) := by
  change liftV j (if _ then _ else _) = _
  split <;> rfl

@[simp] theorem Colored.bi_right (j : Fin t) (i : Fin b) :
    (co.bi t).right (j,i) = if co.col (P.u i) = false then liftV j (P.v i) else liftV j (P.u i) := by
  change liftV j (if _ then _ else _) = _
  split <;> rfl

/-- For an undirected host, orienting the edge list does not change edge preservation. -/
theorem Colored.bi_edges_iff {W : Type} {G : SimpleGraph W} (f : PowerV r a t → W) :
    (∀ e, G.Adj (f ((co.bi t).left e)) (f ((co.bi t).right e))) ↔
      ∀ j i, G.Adj (f (liftV j (P.u i))) (f (liftV j (P.v i))) := by
  constructor
  · intro h j i
    have he := h (j,i)
    cases hc : co.col (P.u i)
    · simpa [hc] using he
    · simpa [hc] using he.symm
  · rintro h ⟨j,i⟩
    cases hc : co.col (P.u i)
    · simpa [hc] using h j i
    · simpa [hc] using (h j i).symm

end PowerEdges

theorem Colored.power_bipartite {r a b : ℕ} {P : Pattern r a b} (co : Colored P) (t : ℕ) :
    (P.power t).IsBipartite := by
  refine ⟨Coloring.mk (finTwoEquiv.symm ∘ colorPower co.col) ?_⟩
  rintro x y ⟨j,i,h⟩
  apply finTwoEquiv.symm.injective.ne
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa using co.edge i
  · simpa using (co.edge i).symm

theorem Colored.contained {r a b : ℕ} {P : Pattern r a b} (co : Colored P) (t : ℕ)
    {W : Type} {G : SimpleGraph W} {c : W → Bool} (h : Occurs (co.bi t) G c) :
    P.power t ⊑ G := by
  obtain ⟨f, _, he⟩ := h
  have hf := (co.bi_edges_iff t f).mp he
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  rintro x y ⟨j,i,h⟩
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hf j i
  · exact (hf j i).symm

open PatternStep in
theorem pattern_step {r a b : ℕ} {P : Pattern r a b} (co : Colored P) (hb : 0 < b) (m : ℕ) :
    ∃ (r' : ℕ) (Q : Pattern r' (a+m*b) ((m+1)*b+a)) (cc : Colored Q),
      ∀ t, 1 ≤ t → ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (c : W → Bool), Proper G c →
        Nonempty (Lift (co.bi t) m G) → Occurs (cc.bi t) G c := by
  let B := co.baseBi
  let Q := pattern B m co.baseBi_nonroot
  let cc : Colored Q := {
    col := labelColor B.color m ∘ (baseIndex r a b m).symm
    edge := by
      intro i
      obtain ⟨d,rfl⟩ := (edgeIndex a b m).surjective i
      simpa only [Q, pattern_u, pattern_v, comp_apply, Equiv.symm_apply_apply] using
        different_colors B m d
  }
  refine ⟨r+2, Q, cc, ?_⟩
  intro t ht W _ G c hc hL
  obtain ⟨L⟩ := hL
  let j₀ : Fin t := ⟨0, ht⟩
  let e₀ : Fin b := ⟨0, hb⟩
  refine ⟨copyMap L, copyMap_aligned L hc (j₀,e₀) _ ?_, (cc.bi_edges_iff t _).2 ?_⟩
  · intro z
    obtain ⟨j,x,rfl⟩ := power_representative j₀ z
    obtain ⟨v,rfl⟩ := (baseIndex r a b m).surjective x
    rw [Colored.bi_color, colorPower_liftV, decode_liftV]
    change labelColor B.color m ((baseIndex r a b m).symm (baseIndex r a b m v)) = _
    rw [Equiv.symm_apply_apply]
    exact (labelColor_liftLabel (col := B.color) (col' := (co.bi t).color)
      j (colorPower_liftV co.col j) v).symm
  · intro j i
    obtain ⟨d,rfl⟩ := (edgeIndex a b m).surjective i
    simpa only [Q, pattern_u, pattern_v] using
      copyMap_adj L B j (fun _ => rfl) (fun _ => rfl) (colorPower_liftV co.col j) d
end Apex571
