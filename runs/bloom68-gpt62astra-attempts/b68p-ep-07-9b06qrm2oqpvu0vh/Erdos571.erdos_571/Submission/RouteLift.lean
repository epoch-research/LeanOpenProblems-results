import Submission.RouteLiftHost

namespace Apex571
open Finset SimpleGraph RouteLift Function

namespace RouteLift

variable {W : Type} {m : ℕ} {G : SimpleGraph W} {s t : W} (R : Routing m G s t)

/-- One bit controls both apex assignment and orientation of every connection. -/
private def orientColor : Bool → Equiv.Perm Bool
  | false => Equiv.refl _
  | true => Equiv.boolNot

private def orientIndex (n : ℕ) : Bool → Equiv.Perm (Fin n)
  | false => Equiv.refl _
  | true => Fin.revPerm

private def along (sw : Bool) (p : Chain W (m+3)) : Chain W (m+1) :=
  fun i => connection p (orientIndex _ sw i)

private theorem along_path {p} (hp : p ∈ R.P) (sw : Bool) : IsPath G (along sw p) := by
  cases sw
  · exact connection_path R hp
  · exact PathCount.isPath_rev (connection_path R hp)

private theorem along_inside (sw : Bool) (p : Chain W (m+3)) (i : Fin m) :
    along sw p i.succ.castSucc = via p (orientIndex m sw i) := by
  cases sw
  · rfl
  · change connection p i.succ.castSucc.rev = connection p i.rev.succ.castSucc
    rw [Fin.rev_castSucc, Fin.rev_succ, Fin.succ_castSucc]

private theorem edge_route (a b : Site R) (he : (Q R).Adj a b) :
    ∃ p : R.P, along (side R a) p.val 0 = label R a ∧
      along (side R a) p.val (Fin.last (m+1)) = label R b := by
  rcases a with x | y <;> rcases b with x' | y'
  · exact False.elim he
  · obtain ⟨p, hp, hx, hy⟩ := he
    exact ⟨⟨p, hp⟩, hx, hy⟩
  · obtain ⟨p, hp, hx, hy⟩ := he
    refine ⟨⟨p, hp⟩, ?_, ?_⟩
    · change connection p (Fin.rev 0) = y.val
      rw [Fin.rev_zero]; exact hy
    · change connection p (Fin.last (m+1)).rev = x'.val
      rw [Fin.rev_last]; exact hx
  · exact False.elim he

private theorem lift_of_occurs {V E : Type} {B : Bi V E} (hne : R.P.Nonempty)
    (occ : Occurs B (Q R) (side R)) : Nonempty (Lift B m G) := by
  classical
  obtain ⟨f, ha, he⟩ := occ
  obtain ⟨sw, hc⟩ : ∃ sw : Bool, ∀ v, side R (f v) = orientColor sw (B.color v) := by
    rcases ha with ha | ha
    · exact ⟨false, ha⟩
    · exact ⟨true, ha⟩
  let apex := root s t ∘ orientColor sw
  let branch := label R ∘ f
  have hb : Injective branch := (label_inj R).comp f.injective
  have routes (e : E) : ∃ p : R.P, along sw p.val 0 = branch (B.left e) ∧
      along sw p.val (Fin.last (m+1)) = branch (B.right e) := by
    have hside : side R (f (B.left e)) = sw := by rw [hc, B.cleft]; cases sw <;> rfl
    exact hside ▸ edge_route R _ _ (he e)
  choose route hh hl using routes
  let path (e : E) := along sw (route e).val
  -- If two edges used the same route, both *ordered* branch labels would agree.
  have hr : Injective route := by
    intro e d h
    apply B.inj
    apply Prod.ext
    · apply hb
      rw [← hh e, ← hh d, h]
    · apply hb
      rw [← hl e, ← hl d, h]
  refine ⟨{ apex := apex, branch := branch, path := path, head := hh, last := hl,
            walk := fun e => (along_path R (route e).property sw).2, apexAdj := ?_, inj := ?_ }⟩
  · intro v
    change G.Adj (root s t (orientColor sw (B.color v))) (label R (f v))
    rw [← hc]
    exact star_adj R (f v)
  · let key : Bool ⊕ (V ⊕ (E × Fin m)) → Bool ⊕ (Site R ⊕ (R.P × Fin m)) :=
      Sum.map (orientColor sw) (Sum.map f (Prod.map route (orientIndex m sw)))
    have hk : Injective key := (orientColor sw).injective.sumMap
      (f.injective.sumMap (hr.prodMap (orientIndex m sw).injective))
    have factor : Sum.elim apex (Sum.elim branch (fun ei : E × Fin m => path ei.1 ei.2.succ.castSucc)) =
        routedLabel R ∘ key := by
      funext z
      rcases z with a | v | ⟨e, i⟩
      · rfl
      · rfl
      · exact along_inside sw (route e).val i
    rw [factor]
    exact (routed_inj R hne).comp hk

end RouteLift

theorem routes_lift {V E : Type} [Fintype V] [Fintype E] (B : Bi V E) (η C : ℝ)
    (h0 : 0 ≤ η) (hC : 1 ≤ C)
    (hB : ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (c : W → Bool),
      Proper G c → C * (Fintype.card W : ℝ) ^ (1+η) < (ec G : ℝ) → Occurs B G c)
    {W : Type} [Fintype W] {G : SimpleGraph W} {s t : W} {D m : ℕ} (R : Routing m G s t)
    (hD : ∀ v, deg G v ≤ D) (hm : C * (2 * (D : ℝ))^(1+η) < R.P.card) :
    Nonempty (Lift B m G) := by
  classical
  have hCn : 0 ≤ C := by linarith
  have hn : (Fintype.card (Site R) : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast order_le R hD
  have hlt : C * (Fintype.card (Site R) : ℝ) ^ (1+η) < (ec (Q R) : ℝ) := by
    rw [edge_count]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hn (by linarith)) hCn) hm
  have hocc := hB (Site R) (Q R) (side R) (proper R) hlt
  have hpos : (0 : ℝ) < R.P.card := lt_of_le_of_lt (mul_nonneg hCn (Real.rpow_nonneg (by positivity) _)) hm
  exact lift_of_occurs R (card_pos.mp (by exact_mod_cast hpos)) hocc
end Apex571
