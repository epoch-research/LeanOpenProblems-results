import Submission.Rooted

/-! A bipartite graph of exact size, parameterized by an arbitrary function.
On the right we reserve `A` head coordinates for the value of that function. -/

namespace E571.Lower

abbrev Ax (A B : Type) := A ⊕ B
abbrev Inp (A B : Type) := Ax A B ⊕ B
abbrev WV (A B F : Type) := Bool × (Ax A B → F)

variable {A B F : Type}

def lpt (z : Inp A B → F) : WV A B F := (false, fun j => z (.inl j))
def rpt (g : (Inp A B → F) → A → F) (z : Inp A B → F) : WV A B F :=
  (true, Sum.elim (g z) (fun j => z (.inr j)))
def draw (g : (Inp A B → F) → A → F) (z : Inp A B → F) : Sym2 (WV A B F) :=
  s(lpt z, rpt g z)
def host (g : (Inp A B → F) → A → F) : SimpleGraph (WV A B F) :=
  SimpleGraph.fromEdgeSet (Set.range (draw g))

private theorem lpt_ne_rpt (g : (Inp A B → F) → A → F) (z z' : Inp A B → F) :
    lpt z ≠ rpt g z' := fun h => Bool.noConfusion (congrArg Prod.fst h)

private theorem draw_inj (g : (Inp A B → F) → A → F) : Function.Injective (draw g) := by
  intro z z' h
  rcases Sym2.eq_iff.mp h with ⟨hl,hr⟩ | ⟨hf,_⟩
  · funext j; cases j with
    | inl j => exact congrArg (fun w : WV A B F => w.2 j) hl
    | inr j => exact congrArg (fun w : WV A B F => w.2 (.inr j)) hr
  · exact (lpt_ne_rpt _ _ _ hf).elim

theorem card_host [Fintype A] [Fintype B] [Fintype F]
    (g : (Inp A B → F) → A → F) [Fintype (host g).edgeSet] :
    (host g).edgeFinset.card = Fintype.card F ^ Fintype.card (Inp A B) := by
  classical
  have hs : (host g).edgeSet = Set.range (draw g) := by
    rw [host, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ h
    exact lpt_ne_rpt _ _ _ (Sym2.mk_isDiag_iff.mp h)
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, hs,
    Nat.card_congr (Equiv.ofInjective (draw g) (draw_inj g)).symm,
    Nat.card_eq_fintype_card, Fintype.card_fun]

private def base (T : Shape) {s : ℕ} : T.Vert s → T.R ⊕ T.U :=
  Sum.elim Sum.inl (fun p => .inr p.2)

@[simp] private theorem base_lift (T : Shape) {s : ℕ} (i : Fin s) (v : T.R ⊕ T.U) :
    base T (T.liftV i v) = v := by cases v <;> rfl

private def cleanEdge (T : Shape) {s : ℕ} (e : Fin s × T.E) : Sym2 (T.Vert s) :=
  s(T.liftV e.1 (T.src e.2), T.liftV e.1 (T.dst e.2))

/-- Edges of different copies are distinct even as *unordered* pairs. -/
private theorem cleanEdge_inj (T : Shape) (s : ℕ) : Function.Injective (cleanEdge T (s := s)) := by
  rintro ⟨i,e⟩ ⟨j,d⟩ h
  change s(T.liftV i (T.src e), T.liftV i (T.dst e)) =
    s(T.liftV j (T.src d), T.liftV j (T.dst d)) at h
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have he : e = d := T.simple (Prod.ext (by simpa using congrArg (base T) h₁)
        (by simpa using congrArg (base T) h₂))
    subst d
    rcases T.privateEdge e with ⟨u,hu⟩ | ⟨u,hu⟩
    · simpa [hu, Shape.liftV] using h₁
    · simpa [hu, Shape.liftV] using h₂
  · have he : T.src e = T.dst d := by simpa using congrArg (base T) h₁
    simpa using congrArg T.col he

def label {T : Shape} {s : ℕ} (f : T.Vert s ↪ WV A B F) (p : T.Vert s × Ax A B) : F :=
  (f p.1).2 p.2

/-- Recover the incidence chart data by looking up individual coordinates of
vertices of a clean copy. Each edge input is different. -/
theorem layout {T : Shape} {s : ℕ} (g : (Inp A B → F) → A → F)
    (f : T.Vert s ↪ WV A B F)
    (hf : ∀ i e, (host g).Adj (f (T.liftV i (T.src e))) (f (T.liftV i (T.dst e)))) :
    ∃ (z : Fin s × T.E → Inp A B → T.Vert s × Ax A B)
      (head : Fin s × T.E → A → T.Vert s × Ax A B),
      Function.Injective (fun e => label f ∘ z e) ∧
      ∀ e a, label f (head e a) = g (label f ∘ z e) a := by
  classical
  have hex (e : Fin s × T.E) : ∃ q, draw g q = f.sym2Map (cleanEdge T e) :=
    ((SimpleGraph.fromEdgeSet_adj ..).mp (hf e.1 e.2)).1
  choose q hq using hex
  have hqe : Function.Injective q := by
    intro e e' h
    exact cleanEdge_inj T s (f.sym2Map.injective ((hq e).symm.trans ((congrArg (draw g) h).trans (hq e'))))
  have hv (e : Fin s × T.E) : ∃ u v : T.Vert s, f u = lpt (q e) ∧ f v = rpt g (q e) := by
    rcases Sym2.eq_iff.mp (hq e).symm with ⟨hu,hv⟩ | ⟨hv,hu⟩
    · exact ⟨_,_,hu,hv⟩
    · exact ⟨_,_,hu,hv⟩
  choose u v hu hv using hv
  let z (e : Fin s × T.E) : Inp A B → T.Vert s × Ax A B :=
    Sum.elim (fun j => (u e, j)) (fun j => (v e, .inr j))
  have hrec (e) : label f ∘ z e = q e := by
    funext j; cases j with
    | inl j => exact congrArg (fun w : WV A B F => w.2 j) (hu e)
    | inr j => exact congrArg (fun w : WV A B F => w.2 (.inr j)) (hv e)
  refine ⟨z, fun e a => (v e,.inl a), ?_, ?_⟩
  · simpa only [hrec] using hqe
  · intro e a; rw [hrec]
    exact congrArg (fun w : WV A B F => w.2 (.inl a)) (hv e)

/-- A tagged vector taking more than `2*d^b` different values has more than
`d` values in some one of its `b` scalar coordinates. -/
theorem many_values {B F : Type} [Fintype B] [DecidableEq F] {d m : ℕ}
    (hm : 2 * d ^ Fintype.card B < m) (v : Fin m ↪ Bool × (B → F)) :
    ∃ j : B, d < (Finset.univ.image (fun i => (v i).2 j)).card := by
  classical
  let S (j : B) := Finset.univ.image (fun i => (v i).2 j)
  let enc (i : Fin m) : Bool × ((j : B) → S j) := ((v i).1, fun j =>
    ⟨(v i).2 j, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  have hi : Function.Injective enc := by
    intro i k h; apply v.injective
    exact Prod.ext (congrArg (fun w : Bool × ((j : B) → S j) => w.1) h) (funext fun j => congrArg (fun w => ((w.2 j : S j) : F)) h)
  by_contra! hn
  apply hm.not_ge
  calc
    m ≤ Fintype.card (Bool × ((j : B) → S j)) := by simpa using Fintype.card_le_of_injective enc hi
    _ = 2 * ∏ j, (S j).card := by simp [Fintype.card_pi]
    _ ≤ 2 * (∏ _j : B, d) := Nat.mul_le_mul_left _ (Finset.prod_le_prod' fun i _ => hn i)
    _ = _ := by simp

end E571.Lower
