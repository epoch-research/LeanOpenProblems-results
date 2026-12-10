import FormalConjecturesUtil

/-!
# Routing a path along levels while avoiding forbidden edges

Only the sets of candidate vertices and forbidden edges need to be finite.
-/

namespace EGApprox
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

open scoped Classical in
/-- Route to a positive level in `T`. Every vertex already on the path has label at most
that of its endpoint, so appending a vertex of strictly higher label preserves simplicity.
The lower bound records that a step from above level one must first reach a *positive* level. -/
private theorem route_to_level {G : SimpleGraph V} {T : Finset V} {x : V} {lv : V → ℕ}
    {A : Finset (Sym2 V)} (hx0 : lv x = 0)
    (hbase : ∀ v ∈ T, lv v = 1 → G.Adj x v ∧ s(x, v) ∉ A)
    (hstep : ∀ v ∈ T, 1 < lv v → ∃ u ∈ T,
      0 < lv u ∧ lv u < lv v ∧ G.Adj u v ∧ s(u, v) ∉ A)
    (v : V) : v ∈ T → 0 < lv v →
    ∃ p : G.Walk x v, p.IsPath ∧ min 2 (lv v) ≤ p.length ∧ p.length ≤ lv v ∧
      (∀ z ∈ p.support, lv z ≤ lv v ∧ (z = x ∨ z ∈ T)) ∧ Disjoint p.edges.toFinset A := by
  induction v using (measure lv).wf.induction with
  | h v ih =>
    intro hv hvpos
    by_cases hv1 : lv v = 1
    · obtain ⟨h, ha⟩ := hbase v hv hv1
      refine ⟨h.toWalk, h.isPath_toWalk, ?_, ?_, ?_, ?_⟩
      · simp [h.length_toWalk, hv1]
      · simp [h.length_toWalk, hv1]
      · intro z hz
        rw [h.support_toWalk] at hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨hx0 ▸ Nat.zero_le _, Or.inl rfl⟩
        · obtain rfl := List.mem_singleton.mp hz
          exact ⟨le_rfl, Or.inr hv⟩
      · simpa [h.edges_toWalk] using ha
    · obtain ⟨u, hu, hupos, hlt, h, ha⟩ := hstep v hv (by omega)
      obtain ⟨p, hp, hlo, hhi, hs, havoid⟩ := ih u hlt hu hupos
      have hnew : v ∉ p.support := fun hm ↦ hlt.not_ge (hs v hm).1
      refine ⟨p.concat h, hp.concat hnew h, ?_, ?_, ?_, ?_⟩
      · have h1 : 1 ≤ min 2 (lv u) := le_min (by decide) hupos
        rw [Walk.length_concat]
        exact (min_le_left ..).trans (Nat.succ_le_succ (h1.trans hlo))
      · rw [Walk.length_concat]
        exact (Nat.succ_le_succ hhi).trans hlt
      · intro z hz
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact ⟨(hs z hz).1.trans hlt.le, (hs z hz).2⟩
        · exact ⟨le_rfl, Or.inr hv⟩
      · simp [Walk.edges_concat, List.concat_eq_append, List.toFinset_append, havoid, ha]

open scoped Classical in
/-- Double-count incidences between heavy vertices and forbidden edges. A symmetric pair
contributes at most two incidences, even when it is diagonal. -/
private lemma route_heavy_mul {H : Finset V} {A : Finset (Sym2 V)} {d : ℕ}
    (hh : ∀ v ∈ H, d ≤ (A.filter (fun e ↦ v ∈ e)).card) :
    H.card * d ≤ A.card * 2 := by
  apply card_mul_le_card_mul (fun (v : V) (e : Sym2 V) ↦ v ∈ e) hh
  intro e _
  refine (card_le_card (t := e.toFinset) ?_).trans ?_
  · intro v hv
    exact Sym2.mem_toFinset.mpr (mem_filter.mp hv).2
  · rw [Sym2.card_toFinset]
    split <;> decide

open scoped Classical in
/-- For fixed `v`, distinct rejected neighbors give distinct forbidden edges incident to `v`. -/
private lemma route_blocked_le (U : Finset V) (A : Finset (Sym2 V)) (v : V) :
    (U.filter (fun u ↦ s(v, u) ∈ A)).card ≤ (A.filter (fun e ↦ v ∈ e)).card := by
  exact card_le_card_of_injOn (Sym2.mkEmbedding v)
    (fun u hu ↦ mem_filter.mpr ⟨(mem_filter.mp hu).2, Sym2.mem_mk_left ..⟩)
    (Sym2.mkEmbedding v).injective.injOn

private lemma route_margin {k : ℕ} (hk : 1000 ≤ k) :
    16 * k ^ 54 + 2 + k ^ 56 < k ^ 62 := by
  have hk0 : 0 < k := by omega
  have hle : k ^ 54 ≤ k ^ 56 := Nat.pow_le_pow_right hk0 (by decide)
  have hp : 0 < k ^ 56 := pow_pos hk0 _
  calc
    _ ≤ 19 * k ^ 56 := by omega
    _ < k * k ^ 56 := Nat.mul_lt_mul_of_pos_right (by omega) hp
    _ = k ^ 57 := (pow_succ' k 56).symm
    _ ≤ _ := Nat.pow_le_pow_right hk0 (by decide)

open scoped Classical in
/-- A rich system of descending levels admits a short simple path avoiding `A`, with every
internal vertex in `U`. The path has length at least two even if `x` and `y` are adjacent. -/
theorem cfs_route {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {x y : V}
    {lv : V → ℕ} {A : Finset (Sym2 V)} {k : ℕ} (hk : 1000 ≤ k)
    (hx0 : lv x = 0) (hy2 : 2 ≤ lv y) (hyD : lv y ≤ 2 + k ^ 10)
    (hpred : ∀ v ∈ insert y U, 1 < lv v → k ^ 62 ≤
      (U.filter (fun u ↦ G.Adj v u ∧ 0 < lv u ∧ lv u < lv v)).card)
    (hroot : ∀ u ∈ U, lv u = 1 → G.Adj x u)
    (hA : A.card ≤ 8 * k ^ 110)
    (hAx : (A.filter (fun e ↦ x ∈ e)).card ≤ 2)
    (hAy : (A.filter (fun e ↦ y ∈ e)).card ≤ 2) :
    ∃ q : G.Walk x y, q.IsPath ∧ 2 ≤ q.length ∧ q.length ≤ 2 + k ^ 10 ∧
      (∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ U) ∧ Disjoint q.edges.toFinset A := by
  let d (v : V) := (A.filter (fun e ↦ v ∈ e)).card
  let H := U.filter (fun v ↦ k ^ 56 ≤ d v)
  let B (v : V) := U.filter (fun u ↦ s(v, u) ∈ A)
  let S := U \ (H ∪ B x)
  have hk0 : 0 < k := by omega
  have hk56 : 2 ≤ k ^ 56 := (show 2 ≤ k by omega).trans (Nat.le_self_pow (by decide) k)
  have hH : H.card ≤ 16 * k ^ 54 := by
    apply Nat.le_of_mul_le_mul_right (c := k ^ 56) ?_ (pow_pos hk0 _)
    calc
      H.card * k ^ 56 ≤ A.card * 2 := route_heavy_mul (fun v hv ↦ (mem_filter.mp hv).2)
      _ ≤ (8 * k ^ 110) * 2 := Nat.mul_le_mul_right 2 hA
      _ = (16 * k ^ 54) * k ^ 56 := by
        rw [mul_assoc 16, ← pow_add, show 54 + 56 = 110 by decide]
        omega
  have hB (v : V) : (B v).card ≤ d v := route_blocked_le U A v
  have hS (v : V) (hv : v ∈ S) : v ∈ U ∧ d v < k ^ 56 ∧ s(x, v) ∉ A := by
    obtain ⟨hvU, hnot⟩ := mem_sdiff.mp hv
    refine ⟨hvU, lt_of_not_ge (fun h ↦ hnot (mem_union_left _ (mem_filter.mpr ⟨hvU, h⟩))), ?_⟩
    exact fun h ↦ hnot (mem_union_right _ (mem_filter.mpr ⟨hvU, h⟩))
  have hbase (v : V) (hv : v ∈ insert y S) (hv1 : lv v = 1) :
      G.Adj x v ∧ s(x, v) ∉ A := by
    rcases mem_insert.mp hv with rfl | hv
    · omega
    · exact ⟨hroot v (hS v hv).1 hv1, (hS v hv).2.2⟩
  have hstep (v : V) (hv : v ∈ insert y S) (hv2 : 1 < lv v) :
      ∃ u ∈ insert y S, 0 < lv u ∧ lv u < lv v ∧ G.Adj u v ∧ s(u, v) ∉ A := by
    have hd : d v ≤ k ^ 56 := by
      rcases mem_insert.mp hv with rfl | hv
      · exact hAy.trans hk56
      · exact (hS v hv).2.1.le
    let L := U.filter (fun u ↦ G.Adj v u ∧ 0 < lv u ∧ lv u < lv v)
    have hL : k ^ 62 ≤ L.card := hpred v (insert_subset_insert y sdiff_subset hv) hv2
    have hbad : ((H ∪ B x) ∪ B v).card < L.card := calc
      _ ≤ (H ∪ B x).card + (B v).card := card_union_le ..
      _ ≤ H.card + (B x).card + (B v).card := Nat.add_le_add_right (card_union_le ..) _
      _ ≤ 16 * k ^ 54 + 2 + k ^ 56 :=
        Nat.add_le_add (Nat.add_le_add hH ((hB x).trans hAx)) ((hB v).trans hd)
      _ < k ^ 62 := route_margin hk
      _ ≤ L.card := hL
    obtain ⟨u, huL, huBad⟩ := exists_mem_notMem_of_card_lt_card hbad
    obtain ⟨huU, hadj, hupos, hlt⟩ := mem_filter.mp huL
    have huS : u ∈ S := mem_sdiff.mpr ⟨huU, fun h ↦ huBad (mem_union_left _ h)⟩
    have ha : s(v, u) ∉ A := fun h ↦ huBad (mem_union_right _ (mem_filter.mpr ⟨huU, h⟩))
    exact ⟨u, mem_insert_of_mem huS, hupos, hlt, hadj.symm, by rwa [Sym2.eq_swap]⟩
  obtain ⟨q, hp, hlo, hhi, hs, ha⟩ :=
    route_to_level hx0 hbase hstep y (mem_insert_self ..) (by omega)
  refine ⟨q, hp, min_eq_left hy2 ▸ hlo, hhi.trans hyD, ?_, ha⟩
  intro z hz hzx hzy
  exact (hS z ((mem_insert.mp ((hs z hz).2.resolve_left hzx)).resolve_left hzy)).1

end EGApprox
