import Submission.VertexReserveLayers

/-! Descent through the retained predecessor neighborhoods, and packing the
resulting paths while avoiding the heavily visited interior vertices. -/

namespace EG.VertexReserve
open Finset

private theorem prepend {F : Edges} {T : Vert} {L x y z : ℕ} {l : List ℕ}
    (p : RoutePath F T L y z l) (hx : x ∉ l) (he : s(x,y) ∈ F) :
    RoutePath F (insert x T) (L+1) x z (x :: l) := by
  obtain ⟨as, rfl⟩ := List.head?_eq_some_iff.mp p.head_eq
  refine ⟨rfl, p.last_eq, List.nodup_cons.mpr ⟨hx, p.nodup⟩, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · apply mem_insert_self
    · exact mem_insert_of_mem (p.vertices _ ht)
  · have eq : pathE (x :: y :: as) = insert s(x,y) (pathE (y :: as)) := by simp [pathE, steps]
    rw [eq]; exact insert_subset he p.edges
  · exact Nat.succ_le_succ p.length_le

/-- Only the neighbors already used at the root must be forbidden throughout
the descent. At each individual move we also exclude the used neighbors of
the current vertex, and the set `B` of saturated vertices. -/
private theorem connect {E D : Edges} {A U B : Vert} {w : ℝ} {R K d u v : ℕ}
    (hU : U ⊆ A) (full : layer E A w v R = A) (first : nb E A u ∈ family E A w R)
    (hit : ∀ T ∈ family E A w R, K ≤ (T ∩ U).card)
    (hu : u ∈ A \ U) (hv : v ∈ A \ U) (hne : u ≠ v) (huB : u ∉ B) (hvB : v ∉ B)
    (deg : ∀ x ∈ A, x ∉ B → (nb D A x).card ≤ d) (budget : B.card + 2*d < K) :
    ∃ l, RoutePath (E \ D) A (R+2) u v l ∧ 3 ≤ l.length ∧ routeInterior u v l ⊆ U := by
  classical
  let W := B ∪ nb D A v
  let V := U \ W
  let X := layer E A w v
  have vA := (mem_sdiff.mp hv).1
  have subV : V ⊆ U := sdiff_subset
  have low {x : ℕ} (hx : x ∈ V) : x ∉ B := fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h)
  have lastEdge {x : ℕ} (hx : x ∈ V) : s(v,x) ∉ D := fun he => (mem_sdiff.mp hx).2
    (mem_union_right _ (mem_filter.mpr ⟨hU (subV hx), he⟩))
  have pick {x : ℕ} (hx : x ∈ A) (hxB : x ∉ B) {T : Vert} (hT : T ∈ family E A w R) :
      ∃ y ∈ T, y ∈ V ∧ s(x,y) ∉ D := by
    have hc : (W ∪ nb D A x).card ≤ B.card + d + d := (card_union_le ..).trans
      (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left (deg v vA hvB) _)) (deg x hx hxB))
    obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card (s := W ∪ nb D A x) (t := T ∩ U)
      (hc.trans_lt ((by omega : B.card+d+d < K).trans_le (hit T hT)))
    obtain ⟨hyT, hyU⟩ := mem_inter.mp hy
    exact ⟨y, hyT, mem_sdiff.mpr ⟨hyU, fun h => hy' (mem_union_left _ h)⟩,
      fun he => hy' (mem_union_right _ (mem_filter.mpr ⟨hU hyU, he⟩))⟩
  -- The path built from layer j contains only the root and points of V in that layer.
  -- This invariant proves simplicity when prepending a point from a fresh layer.
  have down (j : ℕ) (hj : j ≤ R) (x : ℕ) (hx : x ∈ X j) (hxV : x ∈ V) :
      ∃ l, RoutePath (E \ D) (insert v (X j ∩ V)) (j+1) x v l ∧ 2 ≤ l.length := by
    have hne' : x ≠ v := fun he => (mem_sdiff.mp hv).2 (he ▸ subV hxV)
    induction j generalizing x with
    | zero =>
      have edge : s(v,x) ∈ E \ D := mem_sdiff.mpr ⟨(mem_filter.mp hx).2, lastEdge hxV⟩
      rw [Sym2.eq_swap] at edge
      refine ⟨[x,v], ⟨rfl, rfl, by simp [hne'], ?_, ?_, by simp⟩, by simp⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxV⟩)
        · exact mem_insert.mpr (Or.inl (List.mem_singleton.mp hy))
      · simpa [pathE, steps] using edge
    | succ j ih =>
      have inc : insert v (X j ∩ V) ⊆ insert v (X (j+1) ∩ V) :=
        insert_subset_insert v (inter_subset_inter (layer_mono E A w v (Nat.le_succ _)) Subset.rfl)
      rcases mem_union.mp hx with hold | hnew
      · obtain ⟨l, hl, hlen⟩ := ih (by omega) x hold hxV hne'
        have hp := hl.mono (Subset.rfl) inc
        exact ⟨l, {hp with length_le := hp.length_le.trans (Nat.le_succ _)}, hlen⟩
      · obtain ⟨y, hy, hyV, he⟩ := pick (hU (subV hxV)) (low hxV) (family_pred vA (by omega : j < R) hnew)
        obtain ⟨hyX, hxy⟩ := mem_filter.mp hy
        have hyv : y ≠ v := fun eq => (mem_sdiff.mp hv).2 (eq ▸ subV hyV)
        obtain ⟨l, hl, hlen⟩ := ih (by omega) y hyX hyV hyv
        have hxold : x ∉ X j := (mem_sdiff.mp (mem_filter.mp hnew).1).2
        have hxl : x ∉ l := by
          intro hm
          rcases mem_insert.mp (hl.vertices x hm) with eq | h
          · exact hne' eq
          · exact hxold (mem_inter.mp h).1
        have hp := prepend hl hxl (mem_sdiff.mpr ⟨hxy, he⟩)
        exact ⟨_, hp.mono (Subset.rfl) (insert_subset (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxV⟩)) inc),
          hlen.trans (Nat.le_succ _)⟩
  obtain ⟨y, hy, hyV, he⟩ := pick (mem_sdiff.mp hu).1 huB first
  have hyX : y ∈ X R := by change y ∈ layer E A w v R; rw [full]; exact hU (subV hyV)
  obtain ⟨l, hl, hlen⟩ := down R le_rfl y hyX hyV
  have hu' : u ∉ l := by
    intro hm
    rcases mem_insert.mp (hl.vertices u hm) with eq | h
    · exact hne eq
    · exact (mem_sdiff.mp hu).2 (subV (mem_inter.mp h).2)
  have hp := prepend hl hu' (mem_sdiff.mpr ⟨(mem_filter.mp hy).2, he⟩)
  refine ⟨_, hp.mono Subset.rfl (insert_subset (mem_sdiff.mp hu).1
    (insert_subset vA (inter_subset_right.trans (subV.trans hU)))), Nat.succ_le_succ hlen, ?_⟩
  intro x hx
  obtain ⟨hm, hxu, hxv⟩ := mem_routeInterior.mp hx
  have hxl := (List.mem_cons.mp hm).resolve_left hxu
  exact subV (mem_inter.mp ((mem_insert.mp (hl.vertices x hxl)).resolve_left hxv)).2

private def visits {ι : Type*} (J : Finset ι) (u v : ι → ℕ) (p : ι → List ℕ) (x : ℕ) : ℕ :=
  (J.filter fun i => x ∈ routeInterior (u i) (v i) (p i)).card

private theorem volume {ι : Type*} {J : Finset ι} {E : Edges} {A : Vert} {L : ℕ}
    {u v : ι → ℕ} {p : ι → List ℕ} (paths : ∀ i ∈ J, RoutePath E A L (u i) (v i) (p i)) (h : ℕ) :
    (A.filter fun x => h ≤ visits J u v p x).card * h ≤ J.card * L := by
  let B := A.filter fun x => h ≤ visits J u v p x
  calc
    B.card * h = ∑ _x ∈ B, h := by simp
    _ ≤ ∑ x ∈ B, visits J u v p x := sum_le_sum fun _ hx => (mem_filter.mp hx).2
    _ ≤ ∑ x ∈ A, visits J u v p x := sum_le_sum_of_subset (filter_subset ..)
    _ = ∑ i ∈ J, ∑ x ∈ A, if x ∈ routeInterior (u i) (v i) (p i) then 1 else 0 := by
      simp only [visits, card_filter]; rw [sum_comm]
    _ ≤ ∑ _i ∈ J, L := by
      apply sum_le_sum
      intro i hi
      rw [sum_boole, Nat.cast_id]
      exact (card_le_card fun _ hx => (mem_filter.mp hx).2).trans (paths i hi).card_interior_le
    _ = _ := by simp

private theorem used_degree {ι : Type*} {J : Finset ι} {E : Edges} {A : Vert} {L : ℕ}
    {u v : ι → ℕ} {p : ι → List ℕ} (paths : ∀ i ∈ J, RoutePath E A L (u i) (v i) (p i)) (x : ℕ) :
    (nb (routeUsed J p) A x).card ≤ 2 * visits J u v p x + routeOccurrences J u v x := by
  have sub : nb (routeUsed J p) A x ⊆ J.biUnion (fun i => nb (pathE (p i)) A x) := by
    intro y hy
    obtain ⟨hyA, he⟩ := mem_filter.mp hy
    obtain ⟨i, hi, he'⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hyA, he'⟩⟩
  calc
    _ ≤ _ := (card_le_card sub).trans card_biUnion_le
    _ ≤ _ := sum_le_sum fun i hi => (paths i hi).degree_le A x
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_boole]; rfl

/-- A uniform multicover of the layer neighborhoods supplies *every* admissible
list of terminal pairs. Each insertion only needs the total volume bound on
earlier interiors, rather than a simultaneous degree restriction on all vertices. -/
theorem routeMany {E : Edges} {A U : Vert} {w : ℝ} {R K h t : ℕ} (hU : U ⊆ A)
    (full : ∀ r ∈ A, layer E A w r R = A) (first : ∀ x ∈ A, nb E A x ∈ family E A w R)
    (hit : ∀ T ∈ family E A w R, K ≤ (T ∩ U).card) (hpos : 0 < h)
    (vol : A.card * (R+2) ≤ h*h) (budget : h + 2*(2*h+2) < K)
    (u v : Fin t → ℕ) (ht : t ≤ A.card) (ends : ∀ i, u i ∈ A \ U ∧ v i ∈ A \ U ∧ u i ≠ v i)
    (occ : ∀ x, routeOccurrences univ u v x ≤ 2) :
    ∃ p : Fin t → List ℕ,
      (∀ i, RoutePath E A (R+2) (u i) (v i) (p i) ∧ 3 ≤ (p i).length ∧ routeInterior (u i) (v i) (p i) ⊆ U) ∧
      Pairwise (fun i j => Disjoint (pathE (p i)) (pathE (p j))) := by
  classical
  let Good (i : Fin t) (l : List ℕ) := RoutePath E A (R+2) (u i) (v i) l ∧
    3 ≤ l.length ∧ routeInterior (u i) (v i) l ⊆ U
  have build (J : Finset (Fin t)) : ∃ p : Fin t → List ℕ, (∀ i ∈ J, Good i (p i)) ∧
      (J : Set (Fin t)).PairwiseDisjoint (fun i => pathE (p i)) := by
    induction J using Finset.induction_on with
    | empty => exact ⟨fun _ => [], by simp, by simp⟩
    | insert i J hi ih =>
      obtain ⟨p, hp, hdis⟩ := ih
      have paths (j : Fin t) (hj : j ∈ J) := (hp j hj).1
      let B := A.filter fun x => h ≤ visits J u v p x
      have hs : B.card ≤ h := by
        apply Nat.le_of_mul_le_mul_right _ hpos
        have hc : J.card ≤ t := (card_le_univ J).trans_eq (Fintype.card_fin t)
        exact (volume paths h).trans ((Nat.mul_le_mul_right (R+2) (hc.trans ht)).trans vol)
      let D := routeUsed J p
      have deg (x : ℕ) (hx : x ∈ A) (hb : x ∉ B) : (nb D A x).card ≤ 2*h+2 := by
        have hl : visits J u v p x < h := lt_of_not_ge (fun hh => hb (mem_filter.mpr ⟨hx, hh⟩))
        have ho : routeOccurrences J u v x ≤ routeOccurrences univ u v x := sum_le_sum_of_subset (subset_univ J)
        exact (used_degree paths x).trans (Nat.add_le_add (Nat.mul_le_mul_left _ hl.le) (ho.trans (occ x)))
      have low (x : ℕ) (hx : x ∉ U) : x ∉ B := by
        intro hb
        have hh := (mem_filter.mp hb).2
        change h ≤ visits J u v p x at hh
        have hz : visits J u v p x = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
          fun j hmem => hx ((hp j (mem_filter.mp hmem).1).2.2 (mem_filter.mp hmem).2))
        omega
      obtain ⟨hu, hv, hne⟩ := ends i
      obtain ⟨l, hl, hlen, hint⟩ := connect hU (full _ (mem_sdiff.mp hv).1) (first _ (mem_sdiff.mp hu).1) hit
        hu hv hne (low _ (mem_sdiff.mp hu).2) (low _ (mem_sdiff.mp hv).2) deg
        ((Nat.add_le_add_right hs _).trans_lt budget)
      let q := Function.update p i l
      have qi : q i = l := Function.update_self ..
      have qold (j : Fin t) (hj : j ∈ J) : q j = p j := Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
      refine ⟨q, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · rw [qi]; exact ⟨hl.mono sdiff_subset Subset.rfl, hlen, hint⟩
        · rw [qold j hj]; exact hp j hj
      · rw [coe_insert, Set.pairwiseDisjoint_insert]
        constructor
        · intro j hj k hk hn
          change Disjoint (pathE (q j)) (pathE (q k))
          rw [qold j hj, qold k hk]; exact hdis hj hk hn
        · intro j hj _
          rw [qi, qold j hj]
          refine Finset.disjoint_left.mpr fun e he he' => ?_
          exact (mem_sdiff.mp (hl.edges he)).2 (mem_biUnion.mpr ⟨j, hj, he'⟩)
  obtain ⟨p, hp, hdis⟩ := build univ
  exact ⟨p, fun i => hp i (mem_univ i), fun i j hn => hdis (mem_univ i) (mem_univ j) hn⟩

end EG.VertexReserve
