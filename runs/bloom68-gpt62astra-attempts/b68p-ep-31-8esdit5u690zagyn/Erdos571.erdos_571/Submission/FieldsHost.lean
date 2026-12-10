import Submission.Common
import Submission.Dimension

/-! The bipartite polynomial graph. Both parts store exactly `e` coordinates. -/

namespace Erdos571.Work.Fields

open SimpleGraph Finset

abbrev Vert (e : ℕ) (K : Type*) := Bool × (Fin e → K)
abbrev Input (e d : ℕ) := Fin e ⊕ Fin d
abbrev Label (e d a m : ℕ) := Fin a × (Input e d → Fin m)

variable {K : Type*} [Field K] {e d a m : ℕ}

def left (x : Input e d → K) : Vert e K := (false, fun j => x (.inl j))

noncomputable def right (σ : Fin d ⊕ Fin a ≃ Fin e) (c : Label e d a m → K)
    (x : Input e d → K) : Vert e K :=
  (true, Sum.elim (fun j => x (.inr j)) (fun i => Dimension.Ev c i x) ∘ σ.symm)

@[simp] theorem right_tail (σ : Fin d ⊕ Fin a ≃ Fin e) (c : Label e d a m → K)
    (x : Input e d → K) (j : Fin d) : (right σ c x).2 (σ (.inl j)) = x (.inr j) := by
  simp [right]

@[simp] theorem right_output (σ : Fin d ⊕ Fin a ≃ Fin e) (c : Label e d a m → K)
    (x : Input e d → K) (i : Fin a) : (right σ c x).2 (σ (.inr i)) = Dimension.Ev c i x := by
  simp [right]

noncomputable def edge (σ : Fin d ⊕ Fin a ≃ Fin e) (c : Label e d a m → K)
    (x : Input e d → K) : Sym2 (Vert e K) := s(left x, right σ c x)

theorem edge_injective (σ : Fin d ⊕ Fin a ≃ Fin e) (c : Label e d a m → K) :
    Function.Injective (edge σ c) := by
  intro x y h
  rcases Sym2.eq_iff.mp h with ⟨hl, hr⟩ | ⟨hl, -⟩
  · funext j
    cases j with
    | inl i => exact congrArg (fun z : Vert e K => z.2 i) hl
    | inr i => simpa using congrArg (fun z : Vert e K => z.2 (σ (.inl i))) hr
  · exact Bool.noConfusion (congrArg Prod.fst hl)

noncomputable def host (σ : Fin d ⊕ Fin a ≃ Fin e) (c : Label e d a m → K) :
    SimpleGraph (Vert e K) where
  Adj u v := ∃ x, s(u,v) = edge σ c x
  symm := ⟨by intro u v h; rwa [Sym2.eq_swap] at h⟩
  loopless := ⟨by
    rintro u ⟨x,h⟩
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩ <;>
      exact Bool.noConfusion (congrArg Prod.fst (h₁.symm.trans h₂))⟩

omit [Field K] in
@[simp] theorem card_vert [Fintype K] : Fintype.card (Vert e K) = 2 * Fintype.card K ^ e := by
  simp [Vert]

open scoped Classical in
theorem card_host [Fintype K] (σ : Fin d ⊕ Fin a ≃ Fin e) (c : Label e d a m → K) :
    (host σ c).edgeFinset.card = Fintype.card K ^ (e+d) := by
  classical
  let f : (Input e d → K) → (host σ c).edgeSet := fun x => ⟨edge σ c x, ⟨x,rfl⟩⟩
  have hi : Function.Injective f := fun _ _ h => edge_injective σ c (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    rintro ⟨uv,h⟩
    induction uv using Sym2.ind with
    | _ u v =>
      obtain ⟨x,hx⟩ := h
      exact ⟨x, Subtype.ext hx.symm⟩
  rw [edgeFinset_card, ← Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)]
  simp [Input]

/-- Label a fixed vertex, or the private vertex of a specified block. -/
def locate (P : Pattern) {J : Type*} (j : J) : P.R ⊕ P.A → P.R ⊕ (J × P.A) :=
  Sum.map id (fun u => (j,u))

/-- Any family of disjoint blocks over the same roots, with *unoriented* host incidences. -/
structure Blocks (P : Pattern) (J : Type*) (σ : Fin d ⊕ Fin a ≃ Fin e)
    (c : Label e d a m → K) where
  vert : P.R ⊕ (J × P.A) ↪ Vert e K
  adj (j : J) (i : P.E) : (host σ c).Adj (vert (locate P j (P.x i))) (vert (locate P j (P.y i)))

namespace Blocks

variable {P : Pattern} {J : Type*} {σ : Fin d ⊕ Fin a ≃ Fin e} {c : Label e d a m → K}

/-- A finite ordinary subgraph copy gives a block family without any orientation assumption. -/
noncomputable def ofCopy {t : ℕ} (f : (P.graph t).Copy (host σ c)) : Blocks P (Fin t) σ c where
  vert := ⟨f, f.injective⟩
  adj j i := by
    have h (w : P.R ⊕ P.A) : locate P j w = P.loc j w := by cases w <;> rfl
    exact f.toHom.map_rel' ⟨j,i, Or.inl ⟨(h _).symm,(h _).symm⟩⟩

/-- Restrict the block indices; this does not affect roots. -/
def restrict (b : Blocks P J σ c) {T : Type*} (f : T ↪ J) : Blocks P T σ c where
  vert := ((Function.Embedding.refl P.R).sumMap (f.prodMap (.refl P.A))).trans b.vert
  adj j i := by
    have h (w : P.R ⊕ P.A) : (((Function.Embedding.refl P.R).sumMap
        (f.prodMap (.refl P.A))) (locate P j w)) = locate P (f j) w := by cases w <;> rfl
    simpa only [Function.Embedding.trans_apply, h] using b.adj (f j) i

private theorem ordered_injective : Function.Injective (fun z : J × P.E =>
    (locate P z.1 (P.x z.2), locate P z.1 (P.y z.2))) := by
  rintro ⟨j,i⟩ ⟨k,l⟩ h
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  let forget : P.R ⊕ (J × P.A) → P.R ⊕ P.A := Sum.map id Prod.snd
  have forget_loc (j : J) (v : P.R ⊕ P.A) : forget (locate P j v) = v := by cases v <;> rfl
  have hil : i = l := P.inj (Prod.ext (by simpa only [forget_loc] using congrArg forget hx)
    (by simpa only [forget_loc] using congrArg forget hy))
  subst l
  rcases P.touch i with ⟨u,hu⟩ | ⟨u,hu⟩
  · simpa [hu, locate] using hx
  · simpa [hu, locate] using hy

/-- Edge inputs are distinct even when some components of the copy switch sides. -/
theorem symEdge_injective (b : Blocks P J σ c) : Function.Injective (fun z : J × P.E =>
    s(b.vert (locate P z.1 (P.x z.2)), b.vert (locate P z.1 (P.y z.2)))) := by
  intro u v h
  rcases Sym2.eq_iff.mp h with ⟨hx,hy⟩ | ⟨hx,-⟩
  · exact ordered_injective (Prod.ext (b.vert.injective hx) (b.vert.injective hy))
  · let col : P.R ⊕ (J × P.A) → Bool := P.color ∘ Sum.map id Prod.snd
    have col_loc (j : J) (w : P.R ⊕ P.A) : col (locate P j w) = P.color w := by cases w <;> rfl
    simpa only [col_loc, P.hx, P.hy, Bool.false_eq_true] using congrArg col (b.vert.injective hx)

end Blocks
end Erdos571.Work.Fields
