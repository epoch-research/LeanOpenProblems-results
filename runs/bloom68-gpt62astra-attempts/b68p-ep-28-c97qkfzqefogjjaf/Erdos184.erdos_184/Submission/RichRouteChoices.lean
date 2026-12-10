import Submission.RichRouteBounds

/-! # Fresh choices in the reserve

A crossing has to avoid both used edges and saturated endpoints. A gap
needs only one fresh site, but both of its incident edges must be unused.
-/

namespace EG.Route.RichRouting

variable {V : Type*} [DecidableEq V]

/-- Count the incidences at saturated vertices by edges instead: an edge
is charged at most twice, regardless of the threshold. -/
private theorem saturated_cost (U : Finset V) (H : ES V) (d : ℕ) :
    (U.filter (fun v => d ≤ deg H v)).card * d ≤ 2*H.card := by
  let T := U.filter (fun v => d ≤ deg H v)
  let r (v : V) (e : Sym2 V) := v ∈ e
  calc
    T.card * d = ∑ _v ∈ T, d := by simp
    _ ≤ ∑ v ∈ T, deg H v := Finset.sum_le_sum fun _ hv => (Finset.mem_filter.mp hv).2
    _ = ∑ e ∈ H, (Finset.bipartiteBelow r T e).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ ∑ _e ∈ H, 2 := by
      apply Finset.sum_le_sum
      intro e _
      have hs : Finset.bipartiteBelow r T e ⊆ e.toFinset := fun _ hv =>
        Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
      exact (Finset.card_le_card hs).trans (by rw [Sym2.card_toFinset]; split <;> decide)
    _ = 2*H.card := by simp [Nat.mul_comm]

variable {n : ℕ} {U X R B C D : Finset V} {E H : ES V} {P : Finset (Finset V)}

/-- Select and orient an unused rich crossing whose two ends are fresh and
still have room to be used as endpoints of same-class gaps. -/
theorem crossing (hn : Room n) (hU : U.card = n) (hG : Good U E)
    (hq : (P.card : ℝ) ≤ (n : ℝ)^(0.02 : ℝ)) (hR : Classes.IsReserve n U E P R)
    (hH : H.card ≤ scale n 1.031) (hB : B.card ≤ allowance n P.card)
    (hC : C ∈ P) (hD : D ∈ P) (hrich : Rich n E C D) :
    ∃ u ∈ C, ∃ v ∈ D, u ∈ R \ B ∧ v ∈ R \ B ∧ u ≠ v ∧
      deg H u ≤ scale n 0.79 ∧ deg H v ≤ scale n 0.79 ∧ s(u,v) ∈ E \ H := by
  let T := U.filter fun v => scale n 0.79 ≤ deg H v
  let star (z : V) := E.filter fun e => z ∈ e
  let bad := H ∪ (B ∪ T).biUnion star
  have hstar (z : V) : (star z).card ≤ n := by
    change deg E z ≤ n
    rw [← Potential.card_nb hG, ← hU]
    exact Finset.card_filter_le ..
  have hbad : bad.card ≤ H.card + (allowance n P.card + T.card)*n := calc
    _ ≤ H.card + ((B ∪ T).biUnion star).card := Finset.card_union_le ..
    _ ≤ H.card + (B ∪ T).card * n := Nat.add_le_add_left
      (Finset.card_biUnion_le_card_mul _ star n (fun z _ => hstar z)) _
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Finset.card_union_le B T).trans
      (Nat.add_le_add_right hB _))) _
  have hlt : bad.card < (Classes.edgesBetween (inside E R) C D).card := by
    have h := (hn.crossing hq hH (saturated_cost U H (scale n 0.79))).trans_le
      (hR.rich_pairs C hC D hD hrich.2)
    exact hbad.trans_lt (by exact_mod_cast h)
  obtain ⟨e, he, hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hi, u, hu, v, hv, rfl⟩ := Classes.mem_edgesBetween.mp he
  have heE := Potential.inside_subset E R hi
  obtain ⟨huv, huR, hvR⟩ := Potential.good_inside hG R u v hi
  have fresh (z : V) (hzR : z ∈ R) (hz : z ∈ s(u,v)) :
      z ∈ R \ B ∧ deg H z ≤ scale n 0.79 := by
    have avoid (hm : z ∈ B ∪ T) : False := hfree (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨z, hm, Finset.mem_filter.mpr ⟨heE, hz⟩⟩))
    refine ⟨Finset.mem_sdiff.mpr ⟨hzR, fun h => avoid (Finset.mem_union_left _ h)⟩, ?_⟩
    exact le_of_lt (lt_of_not_ge fun h => avoid (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hR.subset hzR, h⟩)))
  obtain ⟨huB, hdu⟩ := fresh u huR (Sym2.mem_mk_left ..)
  obtain ⟨hvB, hdv⟩ := fresh v hvR (Sym2.mem_mk_right ..)
  exact ⟨u, hu, v, hv, huB, hvB, huv, hdu, hdv,
    Finset.mem_sdiff.mpr ⟨heE, fun h => hfree (Finset.mem_union_left _ h)⟩⟩

/-- Fill a gap with a fresh common neighbor, excluding all used incident
edges at either end. The neighbor itself need not be unsaturated. -/
theorem gap (hn : Room n) (hG : Good U H) (hX : X ⊆ U)
    (hP : Classes.IsClassPartition n U E X P) (hR : Classes.IsReserve n U E P R)
    (hB : B.card ≤ allowance n P.card) (hC : C ∈ P) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    (hdx : deg H x ≤ scale n 0.79) (hdy : deg H y ≤ scale n 0.79) :
    ∃ z ∈ R \ B, s(x,z) ∈ E \ H ∧ s(z,y) ∈ E \ H := by
  let bad := B ∪ (nb U H x ∪ nb U H y)
  have hbad : bad.card ≤ allowance n P.card + 2*scale n 0.79 := calc
    _ ≤ B.card + ((nb U H x) ∪ (nb U H y)).card := Finset.card_union_le ..
    _ ≤ B.card + ((nb U H x).card + (nb U H y).card) :=
      Nat.add_le_add_left (Finset.card_union_le ..) _
    _ ≤ _ := by rw [Potential.card_nb hG, Potential.card_nb hG]; omega
  have hlt : bad.card < (Classes.commonNb R E x y).card := by
    have h := (hn.gap hP.count_le).trans_le (hR.same_class hP hX hC hx hy hxy)
    exact hbad.trans_lt (by exact_mod_cast h)
  obtain ⟨z, hz, hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hzx, hzy⟩ := Finset.mem_inter.mp hz
  obtain ⟨hzR, hxz⟩ := Finset.mem_filter.mp hzx
  have hzU := hR.subset hzR
  change z ∉ B ∪ (nb U H x ∪ nb U H y) at hfree
  simp only [Finset.mem_union, not_or] at hfree
  refine ⟨z, Finset.mem_sdiff.mpr ⟨hzR, hfree.1⟩,
    Finset.mem_sdiff.mpr ⟨hxz, fun h => hfree.2.1 (Finset.mem_filter.mpr ⟨hzU,h⟩)⟩, ?_⟩
  rw [Sym2.eq_swap (a := z) (b := y)]
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hzy).2,
    fun h => hfree.2.2 (Finset.mem_filter.mpr ⟨hzU,h⟩)⟩

end EG.Route.RichRouting
