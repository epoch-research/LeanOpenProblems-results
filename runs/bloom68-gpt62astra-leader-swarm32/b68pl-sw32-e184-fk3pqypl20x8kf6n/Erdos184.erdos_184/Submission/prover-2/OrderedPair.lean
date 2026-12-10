import FormalConjecturesUtil
namespace Erdos184Framework
private def adjacentIndex {k : ℕ} (i : Fin (k+k)) : Fin (k+k) :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by
    have hi := i.isLt
    split <;> omega⟩
private theorem adjacentIndex_inv {k : ℕ} : Function.Involutive (@adjacentIndex k) := by
  intro i
  apply Fin.ext
  dsimp [adjacentIndex]
  split_ifs <;> omega
private theorem adjacentIndex_ne {k : ℕ} (i : Fin (k+k)) : adjacentIndex i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  dsimp [adjacentIndex] at h'
  split at h' <;> omega
private theorem adjacentIndex_no_between {k : ℕ} (i z : Fin (k+k)) :
    ¬ (adjacentIndex i < z ∧ z < i) := by
  rintro ⟨hl, hr⟩
  change (if i.val % 2 = 0 then i.val + 1 else i.val - 1) < z.val at hl
  change z.val < i.val at hr
  split at hl <;> omega
theorem exists_adjacent_permutation {α β : Type*} [Fintype α] [LinearOrder β]
    (rank : α → β) (hrank : Function.Injective rank) (heven : Even (Fintype.card α)) :
    ∃ p : Equiv.Perm α, Function.Involutive p ∧ (∀ x, p x ≠ x) ∧
      ∀ x z, ¬ (rank (p x) < rank z ∧ rank z < rank x) := by
  classical
  obtain ⟨k, hk⟩ := heven
  let : LinearOrder α := LinearOrder.lift' rank hrank
  let e : Fin (k+k) ≃o α := Fintype.orderIsoFinOfCardEq α hk
  let f (x : α) := e (adjacentIndex (e.symm x))
  have hf : Function.Involutive f := by
    intro x
    simp only [f, OrderIso.symm_apply_apply, adjacentIndex_inv (e.symm x), OrderIso.apply_symm_apply]
  refine ⟨⟨f, f, hf, hf⟩, hf, ?_, ?_⟩
  · intro x hx
    apply adjacentIndex_ne (e.symm x)
    change e (adjacentIndex (e.symm x)) = x at hx
    simpa only [OrderIso.symm_apply_apply] using congrArg e.symm hx
  · intro x z ⟨h₁, h₂⟩
    change f x < z at h₁
    change z < x at h₂
    apply adjacentIndex_no_between (e.symm x) (e.symm z)
    exact ⟨by simpa [f] using e.symm.strictMono h₁, e.symm.strictMono h₂⟩
open SimpleGraph
theorem exists_orderedPair {V K : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [LinearOrder K] (rank : V → K) (hrank : Function.Injective rank)
    (heven : ∀ v, Even (G.degree v)) :
    ∃ pair : Equiv.Perm G.Dart, Function.Involutive pair ∧ (∀ d, pair d ≠ d) ∧
      (∀ d, (pair d).fst = d.fst) ∧
      ∀ d r : G.Dart, d.fst = r.fst → ¬ (rank (pair d).snd < rank r.snd ∧ rank r.snd < rank d.snd) := by
  classical
  have hlocal (v : V) :
      ∃ p : Equiv.Perm ↥(G.neighborSet v), Function.Involutive p ∧ (∀ y, p y ≠ y) ∧
        ∀ y z : G.neighborSet v, ¬ (rank ↑(p y) < rank ↑z ∧ rank ↑z < rank ↑y) :=
    exists_adjacent_permutation (fun x : G.neighborSet v ↦ rank (x : V))
      (hrank.comp Subtype.val_injective) (by simpa only [G.card_neighborSet_eq_degree] using heven v)
  choose p hinv hne hbetween using hlocal
  let f : G.Dart → G.Dart := fun d ↦
    let y := p d.fst ⟨d.snd, d.adj⟩
    ⟨(d.fst, y.val), y.property⟩
  have hf : Function.Involutive f := by
    rintro ⟨⟨u,v⟩, huv⟩
    apply Dart.ext
    change (u, (p u (p u ⟨v, huv⟩)).val) = _
    rw [hinv u]
  refine ⟨⟨f, f, hf, hf⟩, hf, ?_, fun _ ↦ rfl, ?_⟩
  · rintro ⟨⟨u,v⟩, huv⟩ hx
    apply hne u ⟨v, huv⟩
    exact Subtype.ext (congrArg (fun d : G.Dart ↦ d.snd) hx)
  · rintro ⟨⟨u,v⟩, huv⟩ ⟨⟨u',v'⟩, huv'⟩ hu
    change u = u' at hu
    subst u'
    exact hbetween u ⟨v, huv⟩ ⟨v', huv'⟩
end Erdos184Framework
