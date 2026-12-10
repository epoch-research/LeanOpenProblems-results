import Submission.EchoDefs

/-! # The graph on bases and their selected sets of earlier points

`Face` is only needed in ascending order of the three bases. Every four-clique,
sorted by the base relation, would force a triangle on the three successive levels.
The transfer theorem reads the color of one joint echo against different masters.
-/
namespace E595

open SimpleGraph

variable {I : Type} [LinearOrder I]

abbrev EchoRow (E : EchoComb I) := Σ x, Hist E.lt x

def Face (E : EchoComb I) (B : SimpleGraph I) (x y z : E.X) : Prop :=
  E.d x y = E.d x z ∧ E.d x y < E.d y z ∧ B.Adj (E.d x y) (E.d y z)

def Forward (E : EchoComb I) (B : SimpleGraph I) (x y : EchoRow E) : Prop :=
  E.lt x.1 y.1 ∧ x.1 ∈ y.2.val ∧ ∀ t ∈ x.2.val, t ∈ y.2.val → Face E B t x.1 y.1

def overlapGraph (E : EchoComb I) (B : SimpleGraph I) : SimpleGraph (EchoRow E) where
  Adj x y := Forward E B x y ∨ Forward E B y x
  symm.symm _ _ := Or.symm
  loopless.irrefl _ h := E.irr _ (h.elim id id).1

theorem face_of_forwards {E : EchoComb I} {B : SimpleGraph I} {x y z : EchoRow E}
    (hxy : Forward E B x y) (hxz : Forward E B x z) (hyz : Forward E B y z) :
    Face E B x.1 y.1 z.1 := hyz.2.2 _ hxy.2.1 hxz.2.1

theorem forbiddenFaces {E : EchoComb I} {B : SimpleGraph I} (hB : B.CliqueFree 3)
    {x y z w : E.X} (h₁ : Face E B x y z) (h₂ : Face E B y z w) (h₃ : Face E B x z w) : False := by
  classical
  exact hB {E.d x y,E.d y z,E.d z w} <| is3Clique_triple_iff.mpr
    ⟨h₁.2.2,h₁.1.symm ▸ h₃.2.2,h₂.2.2⟩

private theorem enum_four {V : Type} [Fintype V] (r : V → V → Prop)
    [IsStrictTotalOrder V r] (h : Fintype.card V = 4) :
    ∃ v : Fin 4 → V, ∀ ⦃i j⦄, i < j → r (v i) (v j) := by
  classical
  let : LinearOrder V := linearOrderOfSTO r
  let v := Fintype.orderIsoFinOfCardEq V h
  exact ⟨v, fun _ _ h ↦ v.strictMono h⟩

theorem overlapGraph_cliqueFree (E : EchoComb I) {B : SimpleGraph I} (hB : B.CliqueFree 3) :
    (overlapGraph E B).CliqueFree 4 := by
  classical
  intro s hs
  let r (a b : s) := E.lt a.val.1 b.val.1
  let sto : IsStrictTotalOrder s r := {
    irrefl := fun a ↦ E.irr a.val.1
    trans := fun _ _ _ h k ↦ E.tr h k
    trichotomous := by
      intro a b hab hba
      by_contra ne
      rcases hs.isClique a.prop b.prop (fun he ↦ ne (Subtype.ext he)) with h | h
      · exact hab h.1
      · exact hba h.1 }
  obtain ⟨v,hv⟩ := enum_four r (by simpa using hs.card_eq)
  have hFor {i j : Fin 4} (ij : i < j) : Forward E B (v i).val (v j).val := by
    have hr := hv ij
    have ne : (v i).val ≠ (v j).val := by
      intro he
      change E.lt (v i).val.1 (v j).val.1 at hr
      rw [he] at hr
      exact E.irr _ hr
    rcases hs.isClique (v i).prop (v j).prop ne with h|h
    · exact h
    · exact False.elim (E.irr _ (E.tr hr h.1))
  have face {i j k : Fin 4} (ij : i < j) (jk : j < k) :
      Face E B (v i).val.1 (v j).val.1 (v k).val.1 :=
    face_of_forwards (hFor ij) (hFor (ij.trans jk)) (hFor jk)
  exact forbiddenFaces hB (face (i:=0) (j:=1) (k:=2) (by decide) (by decide))
    (face (i:=1) (j:=2) (k:=3) (by decide) (by decide))
    (face (i:=0) (j:=2) (k:=3) (by decide) (by decide))

/-- The echo copies a whole joint profile against earlier rows, including a
separate default for nonedges. Thus one can use three different masters. -/
theorem triRamsey_of_master_echo (E : EchoComb I) {B : SimpleGraph I}
    (hB : MasterRamsey B) (c : EchoRow E → EchoRow E → ℕ) :
    ∃ x y z : EchoRow E, (overlapGraph E B).Adj x y ∧ (overlapGraph E B).Adj x z ∧
      (overlapGraph E B).Adj y z ∧ c x y = c x z ∧ c x y = c y z := by
  classical
  let h (x y : EchoRow E) := if Forward E B x y then (c x y).succ else 0
  obtain ⟨z,e,hz,hincr,hdz,hdee,D,hD,hecho⟩ := E.reflect h
  let row (i : I) (M : Set I) : EchoRow E := ⟨e i, D i M⟩
  let cap (N : Set I) : EchoRow E := ⟨z,⟨e '' N, fun _ ⟨j,_,he⟩ ↦ he ▸ hz j⟩⟩
  have lift {i : I} {M N : Set I} (a : Admiss B i M N) : Forward E B (row i M) (cap N) := by
    refine ⟨hz i, ⟨i,a.1,rfl⟩, ?_⟩
    intro t ht ht'
    obtain ⟨k,hk,rfl⟩ := ht'
    have he : E.lt (e k) (e i) := (D i M).prop _ ht
    have ki : k < i := by
      rcases lt_trichotomy k i with h|rfl|h
      · exact h
      · exact (E.irr _ he).elim
      · exact (E.irr _ (E.tr he (hincr _ _ h))).elim
    have bk : B.Adj k i := a.2 k ki ((hD i M k ki).mp ht) hk
    change E.d (e k) (e i) = E.d (e k) z ∧ E.d (e k) (e i) < E.d (e i) z ∧ _
    rw [hdee _ _ ki, hdz, hdz]
    exact ⟨rfl,ki,bk⟩
  obtain ⟨i,j,M,N,P,ij,a,b,ab,eq1,eq2⟩ := hB (fun i M N ↦ c (row i M) (cap N))
  have ra := lift a
  have rb := lift b
  have rc := lift ab
  have echo : h (row i M) (row j N) = h (row i M) (cap N) := hecho i j ij M N
  have resp : h (row i M) (cap N) = (c (row i M) (cap N)).succ := if_pos ra
  have hx : Forward E B (row i M) (row j N) := by
    by_contra hn
    have : h (row i M) (row j N) = 0 := if_neg hn
    exact Nat.succ_ne_zero _ ((echo.trans resp).symm.trans this)
  have resp' : h (row i M) (row j N) = (c (row i M) (row j N)).succ := if_pos hx
  have eq : c (row i M) (row j N) = c (row i M) (cap N) :=
    Nat.succ.inj (resp'.symm.trans <| echo.trans resp)
  exact ⟨row i M,row j N,cap P,Or.inl hx,Or.inl rb,Or.inl rc,eq.trans eq1,eq.trans eq2⟩

/-- The overlap construction produces a four-clique-free graph forcing a
monochromatic triangle on every countable edge coloring. -/
theorem exists_graph (E : EchoComb I) (B : SimpleGraph I) (hB : B.CliqueFree 3)
    (hM : MasterRamsey B) : ∃ (V : Type) (G : SimpleGraph V),
    G.CliqueFree 4 ∧ ∀ c : V → V → ℕ, ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
      c x y = c x z ∧ c x y = c y z :=
  ⟨_,_,overlapGraph_cliqueFree E hB,triRamsey_of_master_echo E hM⟩

end E595
