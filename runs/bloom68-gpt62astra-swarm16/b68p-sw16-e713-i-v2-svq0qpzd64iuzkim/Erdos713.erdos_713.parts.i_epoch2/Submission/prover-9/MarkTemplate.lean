import FormalConjecturesUtil

/-! A marked incidence graph. The vertex and edge labels are independent finite types; in the
intended application they are the points/lines and the incidences of a bipartite graph. -/

namespace Erdos713.Mark

open SimpleGraph Function Finset

universe u v w
variable {U : Type u} {I : Type v}

inductive Core (U : Type u) (I : Type v) where
  | head : U → Core U I
  | tip : U → Core U I
  | anchor : I → Bool → Core U I
  | wit : I → Bool → Bool → Core U I
  deriving DecidableEq, Fintype

inductive Center (U : Type u) (I : Type v) where
  | unary : U → Center U I
  | binary : I → Bool → Bool → Center U I
  deriving DecidableEq, Fintype

def Center.root : Center U I → Core U I
  | .unary v => .head v
  | .binary i s _ => .anchor i s

def Center.tip : Center U I → Core U I
  | .unary v => .tip v
  | .binary i s z => .wit i s z

def pages (d : ℕ) : Center U I → ℕ
  | .unary _ => d + d / 2 + 1
  | .binary .. => d

/-- Two slots per page. The `false` slot is adjacent to the root, the `true` slot to the tip. -/
abbrev Petal (U : Type u) (I : Type v) (d : ℕ) :=
  (c : Center U I) × Fin (pages d c) × Bool

abbrev Vertex (U : Type u) (I : Type v) (d : ℕ) := Core U I ⊕ Petal U I d

/-- Oriented generators of the edges of the marked graph. -/
inductive Arc (ends : I → Bool → U) (d : ℕ) : Vertex U I d → Vertex U I d → Prop where
  | mark (c : Center U I) : Arc ends d (.inl c.root) (.inl c.tip)
  | inc (i : I) (s z : Bool) : Arc ends d (.inl (.head (ends i s))) (.inl (.wit i s z))
  | matching (i : I) : Arc ends d (.inl (.anchor i false)) (.inl (.anchor i true))
  | rootPage (c : Center U I) (j : Fin (pages d c)) :
      Arc ends d (.inl c.root) (.inr ⟨c,j,false⟩)
  | page (c : Center U I) (j : Fin (pages d c)) :
      Arc ends d (.inr ⟨c,j,false⟩) (.inr ⟨c,j,true⟩)
  | tipPage (c : Center U I) (j : Fin (pages d c)) :
      Arc ends d (.inr ⟨c,j,true⟩) (.inl c.tip)

def H (ends : I → Bool → U) (d : ℕ) : SimpleGraph (Vertex U I d) :=
  SimpleGraph.fromRel (Arc ends d)

variable {ends : I → Bool → U} {d : ℕ} {V : Type w} {G : SimpleGraph V}

lemma Arc.adj {a b} (e : Arc ends d a b) : (H ends d).Adj a b := by
  refine ⟨?_, Or.inl e⟩
  cases e with
  | mark c => cases c <;> simp [Center.root,Center.tip]
  | inc => simp
  | matching => simp
  | rootPage => simp
  | tipPage => simp
  | page => simp

/-- Jointly realize all of the center labels and the disjoint page slots in a host. -/
def copy (a : Core U I ↪ V) (b : Petal U I d ↪ V) (hab : ∀ p q, a p ≠ b q)
    (hm : ∀ c : Center U I, G.Adj (a c.root) (a c.tip))
    (hi : ∀ i s z, G.Adj (a (.head (ends i s))) (a (.wit i s z)))
    (he : ∀ i, G.Adj (a (.anchor i false)) (a (.anchor i true)))
    (hp : ∀ (c : Center U I) (j : Fin (pages d c)),
      G.Adj (a c.root) (b ⟨c,j,false⟩) ∧ G.Adj (b ⟨c,j,false⟩) (b ⟨c,j,true⟩) ∧
      G.Adj (b ⟨c,j,true⟩) (a c.tip)) : (H ends d).Copy G := by
  let f : Vertex U I d → V := Sum.elim a b
  have hadj : ∀ {x y}, Arc ends d x y → G.Adj (f x) (f y) := by
    intro x y hh
    cases hh with
    | mark c => exact hm c
    | inc i s z => exact hi i s z
    | matching i => exact he i
    | rootPage c j => exact (hp c j).1
    | page c j => exact (hp c j).2.1
    | tipPage c j => exact (hp c j).2.2
  refine ⟨⟨f,fun hh ↦ hh.2.elim (fun e ↦ hadj e) (fun e ↦ (hadj e).symm)⟩, ?_⟩
  change Injective f
  rintro (p|p) (q|q) hh
  · exact congrArg Sum.inl (a.injective hh)
  · exact (hab p q hh).elim
  · exact (hab q p hh.symm).elim
  · exact congrArg Sum.inr (b.injective hh)

/-- Forget the marks and recover the incidence graph of `ends`. -/
def base (ends : I → Bool → U) : SimpleGraph U :=
  SimpleGraph.fromRel (fun x y ↦ ∃ i, x = ends i false ∧ y = ends i true)

/-- The polarization of every oriented edge induces a bipartition of all marked labels. -/
private def Core.col (col : U → Bool) (ends : I → Bool → U) : Core U I → Bool
  | .head u => col u
  | .tip u => !col u
  | .anchor i s => col (ends i s)
  | .wit i s _ => !col (ends i s)

private def vcol (col : U → Bool) (ends : I → Bool → U) (d : ℕ) : Vertex U I d → Bool
  | .inl a => Core.col col ends a
  | .inr ⟨c,_,false⟩ => !(Core.col col ends c.root)
  | .inr ⟨c,_,true⟩ => Core.col col ends c.root

private lemma col_center (col : U → Bool) (c : Center U I) :
    Core.col col ends c.tip = !(Core.col col ends c.root) := by cases c <;> rfl

lemma bip (col : U → Bool) (hcol : ∀ i, col (ends i false) ≠ col (ends i true)) :
    (H ends d).IsBipartite := by
  let c := vcol col ends d
  have h : ∀ {x y}, Arc ends d x y → c x ≠ c y := by
    intro x y hh
    cases hh with
    | mark z => simp [c,vcol,col_center]
    | inc => simp [c,vcol,Core.col]
    | matching i => exact hcol i
    | rootPage => simp [c,vcol]
    | page => simp [c,vcol]
    | tipPage z j => simp [c,vcol,col_center]
  let tag (b : Bool) : Fin 2 := if b then 1 else 0
  have hinj : Injective tag := by intro x y hh; cases x <;> cases y <;> simp_all [tag]
  refine ⟨⟨fun x ↦ tag (c x), ?_⟩⟩
  intro x y hab
  exact fun he ↦ hab.2.elim (fun e ↦ h e (hinj he)) (fun e ↦ h e (hinj he).symm)

end Erdos713.Mark
