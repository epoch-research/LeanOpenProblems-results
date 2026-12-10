import FormalConjecturesUtil
/-! # Edge-indexed bipartite patterns, rooted powers, and anchored replacements -/

namespace E571
noncomputable section
open SimpleGraph Finset Fintype
open scoped Classical

structure Pat (V E : Type) where
  l : E → V
  r : E → V
  side : V → Bool
  sl : ∀ e, side (l e) = false
  sr : ∀ e, side (r e) = true
  uniq : Function.Injective (fun e => (l e, r e))

structure Root (R U E : Type) extends Pat (R ⊕ U) E where
  privEnd : ∀ e, (∃ u, l e = .inr u) ∨ (∃ u, r e = .inr u)

variable {R U E V W : Type}

def powMap {h : ℕ} (i : Fin h) : R ⊕ U → R ⊕ (Fin h × U) := Sum.map id (Prod.mk i)

theorem powMap_inj {h : ℕ} (i : Fin h) : Function.Injective (powMap (R := R) (U := U) i) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [powMap]

def Root.power (P : Root R U E) (h : ℕ) : Pat (R ⊕ (Fin h × U)) (Fin h × E) where
  l e := powMap e.1 (P.l e.2)
  r e := powMap e.1 (P.r e.2)
  side x := P.side (Sum.map id Prod.snd x)
  sl := by rintro ⟨i,e⟩; cases he : P.l e <;> simpa [he, powMap] using P.sl e
  sr := by rintro ⟨i,e⟩; cases he : P.r e <;> simpa [he, powMap] using P.sr e
  uniq := by
    rintro ⟨i,e⟩ ⟨j,f⟩ he
    have hl := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    change powMap i (P.l e) = powMap j (P.l f) at hl
    change powMap i (P.r e) = powMap j (P.r f) at hr
    have hproj (a : Fin h) (x : R ⊕ U) : Sum.map id Prod.snd (powMap a x) = x := by cases x <;> rfl
    have hef : e = f := P.uniq (Prod.ext ((hproj i _).symm.trans ((congrArg _ hl).trans (hproj j _)))
      ((hproj i _).symm.trans ((congrArg _ hr).trans (hproj j _))))
    subst f
    have : i = j := by
      rcases P.privEnd e with ⟨u,hu⟩ | ⟨u,hu⟩
      · simpa [hu,powMap] using hl
      · simpa [hu,powMap] using hr
    subst j; rfl

def Pat.graph (P : Pat V E) : SimpleGraph V := SimpleGraph.fromEdgeSet (Set.range fun e => s(P.l e, P.r e))

theorem Pat.adj_graph (P : Pat V E) {x y : V} : P.graph.Adj x y ↔
    ∃ e, (P.l e = x ∧ P.r e = y) ∨ (P.l e = y ∧ P.r e = x) := by
  simp only [Pat.graph, fromEdgeSet_adj, Set.mem_range, Sym2.eq_iff]
  constructor
  · exact And.left
  · rintro h; refine ⟨h, ?_⟩; rintro rfl
    obtain ⟨e,he⟩ := h; rcases he with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> have hs := P.sl e <;> simp [hl, ← hr, P.sr] at hs

def Proper (G : SimpleGraph W) (c : W → Bool) : Prop := ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y

def Pat.Occ (P : Pat V E) (G : SimpleGraph W) (c : W → Bool) : Prop :=
  ∃ (f : V ↪ W) (b : Bool), (∀ x, c (f x) = (if P.side x then !b else b)) ∧
    ∀ e, G.Adj (f (P.l e)) (f (P.r e))

def Pat.Upper (P : Pat V E) (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (c : W → Bool),
    Proper G c → ¬ P.Occ G c → (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card W : ℝ)^γ

abbrev JV (V E : Type) (k : ℕ) := Bool ⊕ (V ⊕ E × Fin k)

def chain {X : Type} {k : ℕ} (x y : X) (mid : Fin k → X) : Fin (k+2) → X :=
  Fin.cons x (Fin.snoc mid y)

def Pat.jPath (P : Pat V E) (k : ℕ) (e : E) : Fin (k+2) → JV V E k :=
  chain (.inr (.inl (P.l e))) (.inr (.inl (P.r e))) (fun i => .inr (.inr (e,i)))

/-- `k` counts the private internal vertices of each replacement path. -/
def Pat.JFound (P : Pat V E) (k : ℕ) (G : SimpleGraph W) : Prop :=
  ∃ f : JV V E k ↪ W, (∀ v, G.Adj (f (.inl (P.side v))) (f (.inr (.inl v)))) ∧
    ∀ e (i : Fin (k+1)), G.Adj (f (P.jPath k e i.castSucc)) (f (P.jPath k e i.succ))

end
end E571
