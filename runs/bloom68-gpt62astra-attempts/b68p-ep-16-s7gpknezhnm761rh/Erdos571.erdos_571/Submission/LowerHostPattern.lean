import Submission.LowerHostGraph
import Submission.BCGrid

/-! The single disjoint pattern. Its vertex variables are the coordinates of
`R ⊕ (Fin s × U)`. Each of its `s * |E|` edge slots has a distinct site in any
injective realization. The chart also sees one scalar of a distinguished
nonroot in each of the `s` copies. -/

namespace E571.LowerHost
open MvPolynomial

variable (P : RP)

abbrev width := 2 * Fintype.card P.E - Fintype.card P.U
abbrev copies := Fintype.card P.R * Fintype.card P.E + 2
abbrev sites := copies P * Fintype.card P.E
abbrev Coeff (k : Type) := Fin (Fintype.card P.U) × (k × Fin (sites P))
abbrev Side := P.R ⊕ P.U → Bool
abbrev PackV (n : ℕ) := P.R ⊕ (Fin n × P.U)

private def forget {n : ℕ} : P.R ⊕ (Fin n × P.U) → P.R ⊕ P.U := Sum.map id Prod.snd

private theorem forget_place {n : ℕ} (i : Fin n) (v : P.R ⊕ P.U) :
    forget P (P.place i v) = v := by cases v <;> rfl

private theorem idx_of_place {n : ℕ} {i j : Fin n} {u : P.U} {v : P.R ⊕ P.U}
    (h : P.place i (.inr u) = P.place j v) : i = j := by
  cases v with
  | inl => cases h
  | inr => exact congrArg Prod.fst (Sum.inr.inj h)

/-- Forgetting copy indices recovers the template edge. One private endpoint
then recovers the copy index itself (the case that fails for root-root edges). -/
theorem power_simple (hs : P.Simple) (hr : P.RootIndependent) (n : ℕ) :
    Function.Injective (fun e : (P.power n).E => s((P.power n).l e, (P.power n).r e)) := by
  rintro ⟨i, e⟩ ⟨j, e'⟩ h
  change s(P.place i (P.l e), P.place i (P.r e)) = s(P.place j (P.l e'), P.place j (P.r e')) at h
  have he : e = e' := hs (by
    simpa only [Sym2.map_mk, forget_place] using congrArg (Sym2.map (forget P (n := n))) h)
  subst e'
  refine Prod.ext ?_ rfl
  rcases hr e with ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [hu] at h
    rcases Sym2.eq_iff.mp h with hp | hp <;> exact idx_of_place P hp.1
  · rw [hu] at h
    rcases Sym2.eq_iff.mp h with hp | hp <;> exact idx_of_place P hp.2

theorem power_adj (hb : P.Bip) {n : ℕ} (e : (P.power n).E) :
    (P.power n).graph.Adj ((P.power n).l e) ((P.power n).r e) := by
  refine ⟨⟨e, rfl⟩, fun h => hb e.2 (congrArg P.col ?_)⟩
  simpa only [RP.power, forget_place] using congrArg (forget P (n := n)) h

section Field
variable {k : Type} [Field k] [Fintype k]

def values {K : Type} [Field K] [Algebra k K] (c : Coeff P k → K)
    (z : Fin (width P) → K) (l : Fin (Fintype.card P.U)) :=
  ∑ j : k × Fin (sites P), BCGrid.feature z j * c (l,j)

def host (ha : Fintype.card P.U ≤ Fintype.card P.E) {K : Type} [Field K] [Algebra k K]
    (c : Coeff P k → K) := graph (layout ha) (values P c)

private abbrev Vars := PackV P (copies P) × Fin (Fintype.card P.E)

private theorem arity : Fintype.card (Vars P) + Fintype.card P.U *
    (Fintype.card k * sites P - sites P) + 1 < copies P + Fintype.card P.U * (Fintype.card k * sites P) := by
  have hm : sites P ≤ Fintype.card k * sites P := Nat.le_mul_of_pos_left _ Fintype.card_pos
  simp only [Vars, PackV, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
  calc
    _ = (Fintype.card P.R * Fintype.card P.E + 1) + Fintype.card P.U *
        ((Fintype.card k * sites P - sites P) + sites P) := by unfold sites; ring
    _ = _ := by rw [Nat.sub_add_cancel hm]
    _ < _ := by unfold copies; omega

/-- One eliminant for a coordinate of `x`, with a full template side map `χ`.
The coordinates of the roots are variables too: the identity holds for every
placement of the shared roots. -/
theorem selector_relation (hs : P.Simple) (hr : P.RootIndependent)
    (ha : Fintype.card P.U ≤ Fintype.card P.E)
    (hk : sites P * sites P * width P < Fintype.card k)
    (χ : Side P) (x : P.U) (j : Fin (Fintype.card P.E)) :
    ∃ Q : MvPolynomial (Fin (copies P) ⊕ Coeff P k) k, Q ≠ 0 ∧
      ∀ {K : Type} [Field K] [Algebra k K] (c : Coeff P k → K)
        (F : PackV P (copies P) ↪ Vertex (Fintype.card P.E) K),
        (∀ i e, (host P ha c).Adj (F (P.place i (P.l e))) (F (P.place i (P.r e)))) →
        (∀ i v, (F (P.place i v)).1 = χ v) →
        aeval (Sum.elim (fun i => (F (P.place i (.inr x))).2 j) c) Q = 0 := by
  classical
  let en : Fin (sites P) ≃ Fin (copies P) × P.E :=
    (Fintype.equivFinOfCardEq (by simp [sites])).symm
  let coords (e : Fin (sites P)) (q : Fin (width P) ⊕ Fin (Fintype.card P.U)) :
      MvPolynomial (Vars P) k :=
    read (layout ha) (χ (P.l (en e).2))
      (fun b => X (P.place (en e).1 (P.l (en e).2), b))
      (fun b => X (P.place (en e).1 (P.r (en e).2), b)) q
  let obs (i : Fin (copies P)) : MvPolynomial (Vars P) k := X (P.place i (.inr x), j)
  obtain ⟨Q, hQ, rel⟩ := BCGrid.pattern_relation (d := sites P) le_rfl hk
    (by simpa only [Fintype.card_fin] using arity P (k := k))
    (fun e i => coords e (.inl i)) (fun l e => coords e (.inr l)) obs
  refine ⟨Q, hQ, ?_⟩
  intro K _ _ c F hAdj hside
  let v : Vars P → K := fun t => (F t.1).2 t.2
  let L (e : Fin (sites P)) := F (P.place (en e).1 (P.l (en e).2))
  let R (e : Fin (sites P)) := F (P.place (en e).1 (P.r (en e).2))
  have hco (e q) : aeval v (coords e q) = read (layout ha) (L e).1 (L e).2 (R e).2 q := by
    dsimp only [coords]
    rw [map_read (layout ha) (aeval (R := k) v)]
    simp only [Function.comp_def, aeval_X, L, hside, R, v]
  choose z he hz using fun e : Fin (sites P) =>
    read_adj (u := L e) (v := R e) (layout ha) (values P c) (hAdj (en e).1 (en e).2)
  have hsite (e i) : aeval v (coords e (.inl i)) = z e i := (hco ..).trans (hz e (.inl i))
  have htgt (e l) : aeval v (coords e (.inr l)) = values P c (z e) l := (hco ..).trans (hz e (.inr l))
  have hinj : Function.Injective z := by
    intro i j hij
    apply en.injective
    apply power_simple P hs hr (copies P)
    apply Sym2.map.injective F.injective
    exact (he i).trans ((congrArg _ hij).trans (he j).symm)
  have hrel := rel v c (by simpa only [hsite] using hinj) (fun l e => by
    simp only [hsite, htgt]; rfl)
  simpa only [obs, aeval_X, v] using hrel

end Field
end E571.LowerHost
