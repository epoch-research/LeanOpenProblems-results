import Submission.Y.Base

/-! Extract a slim tripartite system from transverse circles by fixing the
three sides of the chords joining their chosen witnesses. -/

noncomputable section
namespace Erdos104.Count
open Erdos104 Cu A D Filter Topology Finset
open scoped Classical EuclideanGeometry
variable {P Q : Finset Pt}

lemma extract (h : ∀ p ∈ Q, Transverse P p) :
    ∃ d E, Good d E ∧ N E ≤ P.card ∧ (Q.card:ℝ) ≤ 8 * E.card := by
  unfold Transverse at h
  choose! a ha b hb c hc hr using h
  let color (p : Pt) := (side p (a p) (b p), side p (b p) (c p), side p (c p) (a p))
  have avg : (univ : Finset (Bool × Bool × Bool)).card • ((Q.card : ℝ) / 8) ≤ (Q.card : ℝ) := by
    norm_num [nsmul_eq_mul, Fintype.card_prod]
    linarith
  obtain ⟨i, _, hi⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := Q) (f := color) (fun _ _ => mem_univ _) univ_nonempty avg
  let S := Q.filter fun p => color p = i
  have sub : S ⊆ Q := filter_subset _ _
  have col (p) (hp : p ∈ S) : color p = i := (mem_filter.mp hp).2
  obtain ⟨f, _, hf⟩ := P.finite_toSet.exists_injOn_of_encard_le
    (t := (range P.card : Set ℕ)) (by simp only [Set.encard_coe_eq_coe_finsetCard, card_range, le_refl])
  let edge (p : Pt) : Edge := (f (a p), f (b p), f (c p))
  -- A pair of labels recovers the chord, and the fixed side recovers its center.
  have pair (u v : Pt → Pt) (hu : ∀ p ∈ Q, u p ∈ P) (hv : ∀ p ∈ Q, v p ∈ P)
      (ht : ∀ p ∈ Q, eqOne (u p) p ∧ eqOne (v p) p ∧ tr p (u p) (v p))
      (j : Bool) (hs : ∀ p ∈ S, side p (u p) (v p) = j) :
      Set.InjOn (fun p => (f (u p), f (v p))) ↑S := by
    intro x hx y hy he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    have eu := hf (hu x (sub hx)) (hu y (sub hy)) h₁
    have ev := hf (hv x (sub hx)) (hv y (sub hy)) h₂
    obtain ⟨hux, hvx, tx⟩ := ht x (sub hx)
    obtain ⟨huy, hvy, _⟩ := ht y (sub hy)
    have sy := hs y hy
    rw [← eu, ← ev] at sy
    exact fixed_unit hux hvx (eu.symm ▸ huy) (ev.symm ▸ hvy) tx ((hs x hx).trans sy.symm)
  have ab : Set.InjOn ((fun e => (fst e, mid e)) ∘ edge) ↑S :=
    pair a b ha hb (fun p hp => ⟨(hr p hp).ia, (hr p hp).ib, (hr p hp).ab⟩)
      i.1 (fun p hp => congrArg Prod.fst (col p hp))
  have bc : Set.InjOn ((fun e => (mid e, lst e)) ∘ edge) ↑S :=
    pair b c hb hc (fun p hp => ⟨(hr p hp).ib, (hr p hp).ic, (hr p hp).bc⟩)
      i.2.1 (fun p hp => congrArg (fun t => t.2.1) (col p hp))
  have ca : Set.InjOn ((fun e => (lst e, fst e)) ∘ edge) ↑S :=
    pair c a hc ha (fun p hp => ⟨(hr p hp).ic, (hr p hp).ia, (hr p hp).ca⟩)
      i.2.2 (fun p hp => congrArg (fun t => t.2.2) (col p hp))
  let E := S.image edge
  have coeE : (E : Set Edge) = edge '' ↑S := coe_image
  have slim : Slim E := by
    rw [Slim, coeE]
    exact ⟨ab.image_of_comp, bc.image_of_comp, ca.image_of_comp⟩
  let decode := Function.invFunOn f ↑P
  let center := Function.invFunOn edge ↑S
  have iv : Set.InjOn decode ↑(P.image f) := by
    rw [coe_image]
    exact Function.invFunOn_injOn_image f ↑P
  have ip : Set.InjOn center ↑E := by
    rw [coeE]
    exact Function.invFunOn_injOn_image edge ↑S
  have verts (k : Edge → ℕ) (hk : ∀ p ∈ Q, k (edge p) ∈ P.image f) : E.image k ⊆ P.image f := by
    intro n hn
    obtain ⟨e, he, rfl⟩ := mem_image.mp hn
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact hk p (sub hp)
  have va := verts fst (fun p hp => mem_image_of_mem f (ha p hp))
  have vb := verts mid (fun p hp => mem_image_of_mem f (hb p hp))
  have vc := verts lst (fun p hp => mem_image_of_mem f (hc p hp))
  refine ⟨⟨decode, decode, decode, center⟩, E,
    ⟨slim, iv.mono va, iv.mono vb, iv.mono vc, ip, ?_⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    change Regular (center (edge p)) (decode (f (a p))) (decode (f (b p))) (decode (f (c p)))
    unfold center decode
    rw [ab.of_comp.leftInvOn_invFunOn hp, hf.leftInvOn_invFunOn (ha p (sub hp)),
      hf.leftInvOn_invFunOn (hb p (sub hp)), hf.leftInvOn_invFunOn (hc p (sub hp))]
    exact hr p (sub hp)
  · exact le_trans (max_le (card_le_card va) (max_le (card_le_card vb) (card_le_card vc)))
      card_image_le
  · rw [show E.card = S.card from card_image_of_injOn ab.of_comp, mul_comm]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mp hi

end Erdos104.Count
