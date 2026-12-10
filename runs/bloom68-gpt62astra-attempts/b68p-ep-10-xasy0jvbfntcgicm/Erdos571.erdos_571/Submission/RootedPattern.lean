import Submission.PatternEmbedding
import Submission.StarPattern

/-! The fixed rooted template tracked *inside* a full pattern. Its `power` has
exactly the roots in common, even if a full pattern has further shared vertices
and edges. Vertex colours and oriented endpoint indices commute with every copy. -/

namespace Erdos571
open Function

/-- `R` are the common roots, `A` the private vertices and `B` the private edges
of a single group. No choice of this data depends on the number of groups. -/
structure RootTemplate where
  R : Type
  A : Type
  B : Type
  [rfin : Fintype R]
  [afin : Fintype A]
  [bfin : Fintype B]
  l : B → R ⊕ A
  r : B → R ⊕ A
  side : R ⊕ A → Bool
  side_l : ∀ e, side (l e) = false
  side_r : ∀ e, side (r e) = true

attribute [instance] RootTemplate.rfin RootTemplate.afin RootTemplate.bfin

namespace RootTemplate
variable (T : RootTemplate)

def pat : Pat where
  V := T.R ⊕ T.A
  E := T.B
  l := T.l
  r := T.r
  side := T.side
  side_l := T.side_l
  side_r := T.side_r

/-- A root is untagged, a private vertex is tagged with the group index. -/
def tag {t : ℕ} (i : Fin t) : T.R ⊕ T.A → T.R ⊕ (Fin t × T.A) := Sum.map id (Prod.mk i)

def forget (t : ℕ) : T.R ⊕ (Fin t × T.A) → T.R ⊕ T.A := Sum.map id Prod.snd

@[simp] theorem forget_tag {t : ℕ} (i : Fin t) (x : T.R ⊕ T.A) : T.forget t (T.tag i x) = x := by
  cases x <;> rfl

/-- The clean power: all `t` copies of the private edges, with the roots shared. -/
def power (t : ℕ) : Pat where
  V := T.R ⊕ (Fin t × T.A)
  E := Fin t × T.B
  l p := T.tag p.1 (T.l p.2)
  r p := T.tag p.1 (T.r p.2)
  side x := T.side (T.forget t x)
  side_l p := by rw [forget_tag, T.side_l]
  side_r p := by rw [forget_tag, T.side_r]

/-- Include a single group of the clean power, respecting both edge orientation
and the fixed colour of every vertex, not just the incident ones. -/
def copyMap {t : ℕ} (i : Fin t) : T.pat.LabelEmbedding (T.power t) where
  v := ⟨T.tag i, (injective_id.sumMap (fun _ _ h => (Prod.mk.inj h).2))⟩
  e := ⟨Prod.mk i, fun _ _ h => (Prod.mk.inj h).2⟩
  left _ := rfl
  right _ := rfl
  color x := congrArg T.side (T.forget_tag i x)

/-- Reindex the clean power by `Fin` to give exactly the `Groups` interface.
Simplicity is used for the *unordered*, global edge injectivity in `Groups`. -/
theorem power_groups {t : ℕ} {X : Type} {G : SimpleGraph X} (hs : (T.power t).Simple)
    (hg : (T.power t).In G) : Groups G (Fintype.card T.R) (Fintype.card T.A) (Fintype.card T.B) t := by
  classical
  obtain ⟨f,hf,hadj⟩ := hg
  let R := Fintype.equivFin T.R
  let A := Fintype.equivFin T.A
  let B := Fintype.equivFin T.B
  let ev := R.symm.sumCongr ((Equiv.refl (Fin t)).prodCongr A.symm)
  let localV := R.sumCongr A
  let edge := (Equiv.refl (Fin t)).prodCongr B.symm
  let v := f ∘ ev
  let w (i : Fin t) := Sum.elim (fun j => v (.inl j)) (fun j => v (.inr (i,j)))
  have hw (i : Fin t) (x : T.R ⊕ T.A) : w i (localV x) = f (T.tag i x) := by
    rcases x with x | x
    · change f (.inl (R.symm (R x))) = f (.inl x)
      rw [R.symm_apply_apply]
    · change f (.inr (i,A.symm (A x))) = f (.inr (i,x))
      rw [A.symm_apply_apply]
  let l (e : Fin (Fintype.card T.B)) := localV (T.l (B.symm e))
  let r (e : Fin (Fintype.card T.B)) := localV (T.r (B.symm e))
  have hl (p : Fin t × Fin (Fintype.card T.B)) : w p.1 (l p.2) = f ((T.power t).l (edge p)) := hw _ _
  have hr (p : Fin t × Fin (Fintype.card T.B)) : w p.1 (r p.2) = f ((T.power t).r (edge p)) := hw _ _
  refine ⟨v, hf.comp ev.injective, fun _ => l, fun _ => r, ?_, ?_⟩
  · intro i j; change G.Adj (w i (l j)) (w i (r j))
    rw [hl (i,j), hr (i,j)]; exact hadj _
  · intro p q h
    change s(w p.1 (l p.2), w p.1 (r p.2)) = s(w q.1 (l q.2), w q.1 (r q.2)) at h
    rw [hl,hr,hl,hr] at h
    exact edge.injective (hs.unordered (Sym2.map.injective hf h))

/-- Transport the lower witness from any full pattern containing the clean power. -/
theorem groups_of_embedding {t : ℕ} {F : Pat} (m : (T.power t).LabelEmbedding F)
    (hs : F.Simple) {X : Type} {G : SimpleGraph X} (hg : F.In G) :
    Groups G (Fintype.card T.R) (Fintype.card T.A) (Fintype.card T.B) t :=
  T.power_groups (m.pull_simple hs) (m.pull_in hg)

end RootTemplate

/-- The seed has one root, one nonroot and one edge. -/
def starTemplate : RootTemplate where
  R := Unit
  A := Unit
  B := Unit
  l _ := .inl ()
  r _ := .inr ()
  side := Sum.elim (fun _ => false) (fun _ => true)
  side_l _ := rfl
  side_r _ := rfl

def star_power_embedding (t : ℕ) : (starTemplate.power t).LabelEmbedding (star t) where
  v := (Embedding.refl Unit).sumMap (Equiv.prodPUnit (Fin t)).toEmbedding
  e := (Equiv.prodPUnit (Fin t)).toEmbedding
  left _ := rfl
  right _ := rfl
  color x := by rcases x with _ | ⟨_,_⟩ <;> rfl

end Erdos571
