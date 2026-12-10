import Submission.EGScaffold
import Submission.EGColor
import Submission.EGSchedule

/-!
# Single-demand routing in one simultaneous color split

Assign a four-coloring to all vertices, making every lower-neighbor set of every routing
scaffold approximately balanced. Then a demand whose two endpoints have the same color
can be routed by descending levels, choosing at each step a vertex of a third color.
The small forbidden sets and used neighborhoods do not exhaust that color's choices.
-/

namespace EGRoute
open Finset SimpleGraph Schedule
universe u
variable {V : Type u} [Fintype V]

private theorem exists_third (i j : Fin 4) : ∃ k, k ≠ i ∧ k ≠ j := by
  revert i j
  decide

private theorem room {T : ℕ} (hT : 100 ≤ T) : T ^ 60 + T ^ 64 + T ^ 64 < T ^ 84 := by
  have htpos : 0 < T := by omega
  have h64 : T ^ 60 ≤ T ^ 64 := Nat.pow_le_pow_right htpos (by decide)
  calc
    _ ≤ 3 * T ^ 64 := by omega
    _ < T ^ 20 * T ^ 64 := by
      exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by omega : 3 < T)
        (Nat.le_pow (by decide : 0 < 20))) (pow_pos htpos _)
    _ = _ := by rw [← pow_add]

omit [Fintype V] in
open scoped Classical in
private theorem edges_cons_head {v w : V} {l : List V} (h : l.head? = some w) :
    Schedule.edges (v :: l) = insert s(v,w) (Schedule.edges l) := by
  classical
  cases l with
  | nil => simp at h
  | cons a l =>
    obtain rfl : a = w := by simpa using h
    simp [Schedule.edges]

/-- Greedily route from the top of a colorful scaffold; no fresh-edge volume hypothesis is needed. -/
theorem route_from_colorful {G : SimpleGraph V} {T : ℕ} (hT : 100 ≤ T) {c : V → Fin 4}
    {x y : V} (hxy : x ≠ y) (_hcxy : c x = c y) (R : Scaffold G x y (T ^ 12) (T ^ 85))
    (hR : Colorful R c (T ^ 84)) (S : Finset V) (used : Finset (Sym2 V))
    (hS : S.card ≤ T ^ 60) (hu : ∀ v, (neighbors used v).card ≤ T ^ 64) :
    ∃ p : RPath G y x, RouteOK T c S used p := by
  classical
  have go (v : V) : v ≠ x →
      (R.level v = 0 → c v ≠ c x ∧ s(v,x) ∉ used) →
      ∃ p : RPath G v x, p.verts.length ≤ R.level v + 2 ∧
        (∀ z ∈ p.verts, z ≠ x → R.level z ≤ R.level v) ∧
        Disjoint (edges p.verts) used ∧
        (∀ z ∈ internal p, z ∉ S ∧ c z ≠ c x) ∧
        p.verts.IsChain (fun a b ↦ c a ≠ c b) := by
    induction v using (measure R.level).wf.induction with
    | h v ih =>
      intro hv hfirst
      by_cases hz : R.level v = 0
      · obtain ⟨hcv, huv⟩ := hfirst hz
        let p : RPath G v x :=
          ⟨[v,x], by simp [hv], by simpa using R.first v hz, rfl, rfl⟩
        exact ⟨p, by simp [p], by simp [p, hv], by simpa [p, edges] using huv,
          by simp [p, internal], by simpa [p] using hcv⟩
      · obtain ⟨k, hkx, hkv⟩ := exists_third (c x) (c v)
        let ok := (univ : Finset V).filter fun w ↦ G.Adj v w ∧ R.level w < R.level v ∧ c w = k
        have hok : T ^ 84 ≤ ok.card := hR v (Nat.pos_of_ne_zero hz) k
        let bad := S ∪ neighbors used v ∪ neighbors used x
        have hbad : bad.card ≤ T ^ 60 + T ^ 64 + T ^ 64 :=
          (card_union_le ..).trans (Nat.add_le_add
            ((card_union_le ..).trans (Nat.add_le_add hS (hu v))) (hu x))
        obtain ⟨w, hwo, hwb⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_lt ((room hT).trans_le hok))
        obtain ⟨hadj, hlt, hwk⟩ := (mem_filter.mp hwo).2
        have hcw : c w ≠ c x := hwk ▸ hkx
        have hcw' : c v ≠ c w := hwk ▸ hkv.symm
        have hwx : w ≠ x := fun he ↦ hcw (congrArg c he)
        have ⟨hwS, hvu, hxu⟩ : w ∉ S ∧ s(v,w) ∉ used ∧ s(x,w) ∉ used := by
          simpa only [bad, mem_union, mem_neighbors, not_or, and_assoc] using hwb
        obtain ⟨p, hplen, hplevel, hpfresh, hpint, hpcol⟩ :=
          ih w hlt hwx (fun _ ↦ ⟨hcw, by rwa [Sym2.eq_swap]⟩)
        have hvp : v ∉ p.verts := fun h ↦ (hlt.not_ge (hplevel v h hv))
        let q : RPath G v x := {
          verts := v :: p.verts
          nodup := List.nodup_cons.mpr ⟨hvp, p.nodup⟩
          chain := p.chain.cons (by simpa [p.head_eq] using hadj)
          head_eq := rfl
          last_eq := by simp only [List.getLast?_cons, p.last_eq, Option.getD_some] }
        refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [q, List.length_cons]; omega
        · intro z hzq hzx
          rcases List.mem_cons.mp hzq with rfl | hm
          · rfl
          · exact (hplevel _ hm hzx).trans hlt.le
        · simpa only [q, edges_cons_head p.head_eq, disjoint_insert_left] using And.intro hvu hpfresh
        · intro z hzq
          obtain ⟨hzmem, hzv, hzx⟩ := mem_internal.mp hzq
          have hzm := (List.mem_cons.mp hzmem).resolve_left hzv
          by_cases hzw : z = w
          · simpa only [hzw] using And.intro hwS hcw
          · exact hpint z (mem_internal.mpr ⟨hzm, hzw, hzx⟩)
        · exact hpcol.cons (by simpa [p.head_eq] using hcw')
  obtain ⟨p, plen, _, pfresh, pint, phet⟩ := go y hxy.symm (fun h ↦ (R.start.ne' h).elim)
  exact ⟨p, plen.trans (Nat.add_le_add_right (R.bounded y) 2), pfresh, pint, phet⟩

/-- One coloring works for all endpoint pairs and all admissible small sets. -/
theorem exists_route_oracle :
    ∃ T₀ : ℕ, 100 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      Fintype.card V ≤ T ^ 100 → Expands G (T ^ 95) → ∃ c : V → Fin 4, RouteOracle G T c := by
  classical
  obtain ⟨M, split⟩ := EGColor.exists_threshold_polynomial.{u} 300
  refine ⟨max 100 M, le_max_left .., ?_⟩
  intro T hT V _ G hn hexp
  have hT' : 100 ≤ T := (le_max_left ..).trans hT
  let R (x y : V) (hxy : x ≠ y) :=
    (nonempty_scaffold_of_expands G hT' hn hexp x y hxy).some
  let predSet (x y : V) (hxy : x ≠ y) (z : V) := (univ : Finset V).filter fun w ↦
    G.Adj z w ∧ (R x y hxy).level w < (R x y hxy).level z
  let test (p : V × V × V) : Finset V := if hxy : p.1 ≠ p.2.1 then predSet _ _ hxy p.2.2 else ∅
  let F := (univ.image test).filter (fun A ↦ T ^ 85 ≤ A.card)
  have hfc : F.card ≤ T ^ 300 := calc
    F.card ≤ (univ.image test).card := card_filter_le ..
    _ ≤ Fintype.card (V × V × V) := by simpa only [card_univ] using (card_image_le (f := test) (s := univ))
    _ ≤ T ^ 100 * (T ^ 100 * T ^ 100) := by simp only [Fintype.card_prod]; gcongr
    _ = T ^ 300 := by rw [←pow_add, ←pow_add]
  have hfsize (A) (hA : A ∈ F) : T ≤ A.card :=
    (Nat.le_pow (by decide : 0 < 85)).trans (mem_filter.mp hA).2
  obtain ⟨c, hc⟩ := split T ((le_max_right ..).trans hT) F hfc hfsize
  refine ⟨c, ?_⟩
  intro x y hxy hcc S used hS hu
  refine route_from_colorful hT' hxy hcc (R x y hxy) ?_ S used hS hu
  intro z hz i
  let A := predSet x y hxy z
  have hAc : T ^ 85 ≤ A.card := (R x y hxy).down z hz
  have hA : A ∈ F := mem_filter.mpr ⟨mem_image.mpr ⟨(x,y,z), mem_univ _, by simp [test, hxy, A]⟩, hAc⟩
  have h₁ : 8 * T ^ 84 ≤ T ^ 85 := by
    rw [pow_succ' T 84]; exact Nat.mul_le_mul_right _ (by omega)
  have h₂ := (h₁.trans hAc).trans (hc _ hA i)
  simpa only [A, predSet, filter_filter, and_assoc] using (show T ^ 84 ≤ (A.filter fun v ↦ c v = i).card by omega)

end EGRoute
