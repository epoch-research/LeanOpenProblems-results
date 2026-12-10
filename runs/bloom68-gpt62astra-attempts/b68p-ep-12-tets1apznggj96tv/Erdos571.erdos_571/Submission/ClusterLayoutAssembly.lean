import Submission.ClusterLayoutRouting

/-!
# Packing routable edges into a layout

Keep the caps and cores fixed. Process the edge list in any order, reserving
all previously occupied vertices. Finally index each packed interior by `Fin k`.
-/

namespace E571.ClusterLayoutAux

open Finset Route

variable {W : Type} {G : SimpleGraph W}

private def Fits (G : SimpleGraph W) (k : ℕ) (F : Finset W) (x y : W) (l : List W) : Prop :=
  l.length = k ∧ l.Nodup ∧ (∀ w ∈ l, w ∉ F) ∧ (x :: (l ++ [y])).IsChain G.Adj

private theorem pack {I : Type} [Fintype I] (x y : I → W) (F₀ : Finset W) {k K : ℕ}
    (hK : F₀.card + Fintype.card I * k + (k+1) ≤ K) (hr : ∀ e, Routable G K (k+1) (x e) (y e))
    (T : Finset I) : ∃ l : I → List W, (∀ e ∈ T, Fits G k F₀ (x e) (y e) (l e)) ∧
      ∀ e ∈ T, ∀ d ∈ T, e ≠ d → ∀ w ∈ l e, w ∉ l d := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => [], by simp, by simp⟩
  | insert e T he ih =>
    obtain ⟨l, hl, hsep⟩ := ih
    let U := T.biUnion (fun d => (l d).toFinset)
    have hu : U.card ≤ Fintype.card I * k := calc
      _ ≤ T.card * k := T.card_biUnion_le_card_mul _ _ (fun d hd =>
        (l d).toFinset_card_le.trans_eq (hl d hd).1)
      _ ≤ _ := Nat.mul_le_mul_right _ T.card_le_univ
    have hF := card_union_le F₀ U
    obtain ⟨m, hm, hmnd, hmfr, hmc⟩ := hr e (F₀ ∪ U) (by omega)
    have hmfit : Fits G k F₀ (x e) (y e) m :=
      ⟨by omega, hmnd, fun w hw hh => hmfr _ hw (mem_union_left _ hh), hmc⟩
    have hdis (d) (hd : d ∈ T) (w) (hw : w ∈ m) : w ∉ l d := by
      intro h
      exact hmfr _ hw (mem_union_right _ (mem_biUnion.mpr ⟨d, hd, List.mem_toFinset.mpr h⟩))
    let v := Function.update l e m
    have hve : v e = m := Function.update_self ..
    have hv (d) (hd : d ∈ T) : v d = l d := Function.update_of_ne (ne_of_mem_of_not_mem hd he) ..
    refine ⟨v, ?_, ?_⟩
    · intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · rwa [hve]
      · rw [hv d hd]; exact hl d hd
    · intro a ha b hb hab
      rcases mem_insert.mp ha with ha' | ha'
      · subst a
        have hb' := (mem_insert.mp hb).resolve_left hab.symm
        rw [hve, hv b hb']; exact hdis _ hb'
      · rcases mem_insert.mp hb with hb' | hb'
        · subst b
          rw [hve, hv a ha']; exact fun w hw hh => hdis _ ha' w hh hw
        · rw [hv a ha', hv b hb']; exact hsep a ha' b hb' hab

private theorem list_of_entries (l : List W) {k : ℕ} (h : l.length = k) :
    List.ofFn (fun i : Fin k => l.get (i.cast h.symm)) = l := by
  subst k; exact List.ofFn_get _

/-- Routable core pairs, together with the two caps, suffice for a `Layout`. -/
theorem layout_of_routable (H : Shape) (k K : ℕ) (seed : Bool ⊕ H.V ↪ W)
    (hcap : ∀ v, G.Adj (seed (.inl (H.col v))) (seed (.inr v)))
    (hK : 2 + Fintype.card H.V + Fintype.card H.E * k + (k+1) ≤ K)
    (hr : ∀ e, Routable G K (k+1) (seed (.inr (H.src e))) (seed (.inr (H.dst e)))) :
    Nonempty (Layout H k G) := by
  classical
  let F := univ.map seed
  have hcard : F.card = 2 + Fintype.card H.V := by simp [F]
  have hmem (a : Bool ⊕ H.V) : seed a ∈ F := mem_map.mpr ⟨a, mem_univ _, rfl⟩
  obtain ⟨l, hl, hsep⟩ := pack _ _ F (hcard ▸ hK) hr univ
  have hh (e) := hl e (mem_univ e)
  let inside (p : H.E × Fin k) := (l p.1).get (p.2.cast (hh p.1).1.symm)
  have hin (p) : inside p ∈ l p.1 := List.get_mem ..
  have fresh (a : Bool ⊕ H.V) (p) : seed a ≠ inside p := fun h =>
    (hh p.1).2.2.1 _ (hin p) (h ▸ hmem a)
  have hi : Function.Injective inside := by
    rintro ⟨e,i⟩ ⟨d,b⟩ heq
    by_cases he : e = d
    · subst d
      have hh' := List.nodup_iff_injective_get.mp (hh e).2.1 heq
      have := Fin.cast_injective (hh e).1.symm hh'
      exact congrArg (Prod.mk e) this
    · exact (hsep e (mem_univ _) d (mem_univ _) he _ (hin (e,i)) (heq ▸ hin (d,b))).elim
  let f : H.CapV k → W := Sum.elim (fun b => seed (.inl b)) (Sum.elim (fun v => seed (.inr v)) inside)
  have hf : Function.Injective f := by
    apply Sum.elim_injective.mpr
    refine ⟨fun _ _ h => Sum.inl.inj (seed.injective h), Sum.elim_injective.mpr
      ⟨fun _ _ h => Sum.inr.inj (seed.injective h), hi, fun v p => fresh (.inr v) p⟩, ?_⟩
    intro b v
    cases v with
    | inl v => intro h; cases seed.injective h
    | inr p => exact fresh (.inl b) p
  refine ⟨⟨⟨f, hf⟩, hcap, ?_⟩⟩
  intro e i
  let r : Route W (k+1) := fun b => f (H.stepV k e b)
  have hlist : List.ofFn r = seed (.inr (H.src e)) :: (l e ++ [seed (.inr (H.dst e))]) := by
    rw [List.ofFn_succ, List.ofFn_succ' (fun b : Fin (k+1) => r b.succ), List.concat_eq_append]
    simp only [r, Shape.stepV, Fin.cases_zero, Fin.cases_succ, Fin.lastCases_last, Fin.lastCases_castSucc,
      f, Sum.elim_inl, Sum.elim_inr, inside]
    rw [list_of_entries (l e) (hh e).1]
  have hc := List.isChain_ofFn.mp (hlist ▸ (hh e).2.2.2 : (List.ofFn r).IsChain G.Adj)
  exact hc i.val (by omega)

end E571.ClusterLayoutAux
