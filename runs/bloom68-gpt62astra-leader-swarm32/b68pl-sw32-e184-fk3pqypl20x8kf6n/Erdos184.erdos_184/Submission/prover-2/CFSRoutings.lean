import Submission.DemandRouter
import Submission.PathReservoir

/-! # Simultaneously routing paths through a small reservoir -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos184.CFSRoutings
set_option backward.isDefEq.respectTransparency false
universe u

/-- If every exterior pair admits a bounded-length robust connector through the reservoir, the
paths in an exterior partition admit edge-disjoint simultaneous return paths. -/
theorem of_oracle' {V : Type u} [Fintype V] (G : SimpleGraph V) {U : Finset V}
    (O : PathTools.OutsidePaths G U) {w H L : ℕ} (hw : 0 < w)
    (bound : L+2 + 3 * Fintype.card V * L/w ≤ H)
    (oracle : ∀ y x : V, y ∉ U → x ∉ U → y ≠ x → ∀ (Z : Finset V) (F : Finset (Sym2 V)),
      Z.card ≤ H → (∀ v, (F.filter (fun e ↦ v ∈ e)).card ≤ 2*(w+6)) →
      ∃ p : G.Walk y x, p.IsPath ∧ p.length < L ∧ 2 ≤ p.length ∧
        (∀ v ∈ p.support, v ≠ y → v ≠ x → v ∈ U) ∧
        Disjoint p.edges.toFinset F ∧ Disjoint (DemandRouting.interior p) Z) :
    Nonempty O.Routings := by
  classical
  let src (i : Fin O.N) := (O.P i).en
  let dst (i : Fin O.N) := (O.P i).st
  let ok (i : Fin O.N) (p : G.Walk (src i) (dst i)) :=
    2 ≤ p.length ∧ ∀ v ∈ p.support, v ≠ src i → v ≠ dst i → v ∈ U
  have hb : 0 + 1*(L+2) + Fintype.card (Fin O.N)*L/w ≤ H := by
    simp only [Nat.zero_add, Nat.one_mul, Fintype.card_fin]
    exact le_trans (Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ O.size_le)) _) bound
  obtain ⟨p, hp, hdis, _⟩ := DemandRouting.route_walks G src dst (id : Fin O.N → Fin O.N)
    (fun _ ↦ (∅ : Finset V)) ok (z := 0) (b := 1) (T := 6) hw (by
      intro i
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq] at ha hb
      exact ha.trans hb.symm) (by
      intro v
      have hU : (univ.filter fun i ↦ v = src i ∨ v = dst i) =
          (univ.filter fun i ↦ (O.P i).st = v) ∪ (univ.filter fun i ↦ (O.P i).en = v) := by
        ext i; simp [src, dst, eq_comm, or_comm]
      rw [hU]
      apply (card_union_le _ _).trans
      convert! O.load v using 3 <;> ext i <;> simp) (by simp) hb (by
        intro i Z F hZ _ hF
        have hs : src i ∉ U := O.avoids i _ (O.P i).walk.end_mem_support
        have hd : dst i ∉ U := O.avoids i _ (O.P i).walk.start_mem_support
        obtain ⟨p, hp, hlen, hlong, hinside, hempty, hdis⟩ :=
          oracle _ _ hs hd (O.P i).ne.symm Z F hZ hF
        exact ⟨p, hp, hlen, ⟨hlong, hinside⟩, hempty, hdis⟩)
  refine ⟨⟨p, fun i ↦ (hp i).1, fun i ↦ (hp i).2.2.1, fun i ↦ (hp i).2.2.2, ?_⟩⟩
  intro i j hij
  exact Set.disjoint_left.mpr fun e he hf ↦ Finset.disjoint_left.mp (hdis hij) (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr hf)

/-- Oracle variant taking the pointwise interior and edge certificates supplied by `CFS.route_of_hits`. -/
theorem of_oracle {V : Type u} [Fintype V] (G : SimpleGraph V) {U : Finset V}
    (O : PathTools.OutsidePaths G U) {w H L : ℕ} (hw : 0 < w)
    (bound : L+2 + 3 * Fintype.card V * L/w ≤ H)
    (oracle : ∀ y x : V, y ∉ U → x ∉ U → y ≠ x → ∀ (Z : Finset V) (F : Finset (Sym2 V)),
      Z.card ≤ H → (∀ v, (F.filter (fun e ↦ v ∈ e)).card ≤ 2*(w+6)) →
      ∃ p : G.Walk y x, p.IsPath ∧ 2 ≤ p.length ∧ p.length < L ∧
        (∀ v ∈ p.support, v ≠ y → v ≠ x → v ∈ U ∧ v ∉ Z) ∧ ∀ e ∈ p.edges, e ∉ F) :
    Nonempty O.Routings := by
  classical
  apply of_oracle' G O hw bound
  intro y x hy hx hyx Z F hz hf
  obtain ⟨p,hp,hlen,hlen',hsupp,hedge⟩ := oracle y x hy hx hyx Z F hz hf
  refine ⟨p,hp,hlen',hlen,fun v hv h₁ h₂ ↦ (hsupp v hv h₁ h₂).1,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun e he ↦ hedge e (List.mem_toFinset.mp he)
  · rw [Finset.disjoint_left]
    intro v hv
    have hv' : v ∈ p.support ∧ v ≠ y ∧ v ≠ x := by simpa [DemandRouting.interior, not_or] using hv
    exact (hsupp v hv'.1 hv'.2.1 hv'.2.2).2

end Erdos184.CFSRoutings
