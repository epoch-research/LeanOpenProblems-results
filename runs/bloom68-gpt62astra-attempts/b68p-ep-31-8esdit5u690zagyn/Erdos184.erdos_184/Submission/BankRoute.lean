import Submission.BankDefs

/-!
# Routing in a safe bank

At each step delete the used edges and the saturated vertices other than the two
current ends. Safety gives reachability for this pair, not necessarily connectivity
of the residual graph. The residual degree bound controls a geodesic in its component.
-/

open Filter Finset SimpleGraph

namespace EG184
namespace BankRoute

open Routing

/-- The power comparisons needed by the greedy routing invariant. -/
private structure Budgets (m : ℝ) : Prop where
  one_le : 1 ≤ m
  degree : m ^ (0.95 : ℝ) + 2 + m ^ (0.25 : ℝ) ≤ m ^ (0.96 : ℝ)
  saturated : 2 * m ^ (1.02 : ℝ) / m ^ (0.95 : ℝ) ≤ m ^ (0.08 : ℝ)
  loss : m ^ (0.08 : ℝ) + m ^ (0.96 : ℝ) ≤ m ^ (0.985 : ℝ) / 2
  short : 6 * (3 * m ^ (0.99 : ℝ)) / m ^ (0.985 : ℝ) ≤ m ^ (0.02 : ℝ)

private lemma eventually_mul_rpow_le (c : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop c, eventually_ge_atTop (1 : ℕ)] with n hc hn
  calc
    _ ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add (Nat.cast_pos.mpr hn), sub_add_cancel]

private lemma eventually_budgets : ∀ᶠ n : ℕ in atTop, Budgets n := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_mul_rpow_le 4 (by norm_num : (0.95 : ℝ) < 0.96),
    eventually_mul_rpow_le 2 (by norm_num : (0.07 : ℝ) < 0.08),
    eventually_mul_rpow_le 4 (by norm_num : (0.96 : ℝ) < 0.985),
    eventually_mul_rpow_le 18 (by norm_num : (0.99 : ℝ) < 1.005)] with n hn hdeg hsat hloss hshort
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨hn₁, ?_, ?_, ?_, ?_⟩
  · linarith only [hdeg, Real.one_le_rpow hn₁ (by norm_num : (0 : ℝ) ≤ 0.95),
      Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (0.25 : ℝ) ≤ 0.95)]
  · calc
      _ = 2 * (n : ℝ) ^ (0.07 : ℝ) := (div_eq_iff (Real.rpow_pos_of_pos hn₀ _).ne').mpr (by
        rw [mul_assoc, ← Real.rpow_add hn₀]; norm_num)
      _ ≤ _ := hsat
  · linarith only [hloss, Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (0.08 : ℝ) ≤ 0.96)]
  · apply (div_le_iff₀ (Real.rpow_pos_of_pos hn₀ _)).mpr
    rw [← Real.rpow_add hn₀, show (0.02 : ℝ) + 0.985 = 1.005 by norm_num]
    linarith only [hshort]

variable {V Z : Type*} [Fintype V] {H : SimpleGraph V} {z : V → Z} {n : ℕ} {T : Finset V}

open Classical in
/-- One short ambient path which avoids all consumed edges. Only its actual ends
are exempt from the saturation cutoff. -/
private theorem safe_step (B : Budgets n) (safe : SafeBank H z n T) (F : SimpleGraph V)
    (hE : (F.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ (1.02 : ℝ))
    (hF : ∀ v, (F.degree v : ℝ) ≤ (n : ℝ) ^ (0.96 : ℝ))
    {x y : V} (hx : x ∈ T) (hy : y ∈ T) (hxy : z x = z y) :
    ∃ p : H.Walk x y, p.IsPath ∧ (p.length : ℝ) ≤ (n : ℝ) ^ (0.02 : ℝ) ∧
      Disjoint p.edgeSet F.edgeSet ∧ (∀ v ∈ p.support, v ∈ T) ∧
      ∀ v ∈ p.support, v ≠ x → v ≠ y → (F.degree v : ℝ) < (n : ℝ) ^ (0.95 : ℝ) := by
  let A := (n : ℝ) ^ (0.95 : ℝ)
  let D := saturated F A \ {x, y}
  have hn₀ := zero_lt_one.trans_le B.one_le
  have hA : 0 < A := Real.rpow_pos_of_pos hn₀ _
  have hδ := Real.rpow_pos_of_pos hn₀ (0.985 : ℝ)
  have hD : (D.card : ℝ) ≤ (n : ℝ) ^ (0.08 : ℝ) := calc
    _ ≤ ((saturated F A).card : ℝ) := Nat.cast_le.mpr (card_le_card sdiff_subset)
    _ ≤ 2 * F.edgeFinset.card / A := card_saturated_le F hA
    _ ≤ 2 * (n : ℝ) ^ (1.02 : ℝ) / A := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE (by norm_num)) hA.le
    _ ≤ _ := B.saturated
  let a : ↥(T \ D) := ⟨x, mem_sdiff.mpr ⟨hx, by simp [D]⟩⟩
  let b : ↥(T \ D) := ⟨y, mem_sdiff.mpr ⟨hy, by simp [D]⟩⟩
  have hreach := safe.reach F D hD (hE.trans (Real.rpow_le_rpow_of_exponent_le B.one_le
    (by norm_num : (1.02 : ℝ) ≤ 1.03))) hF a b hxy
  obtain ⟨p, hp, hgeo⟩ := hreach.exists_path_of_dist
  have hlen := residual_geodesic_length_lt (W := D) (fun v _ => safe.deg v) hδ
    (fun v _ => hF v) ((add_le_add_left hD _).trans B.loss) p hgeo
  have hshort : (p.length : ℝ) ≤ (n : ℝ) ^ (0.02 : ℝ) := hlen.le.trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left safe.size_le (by norm_num)) hδ.le).trans B.short)
  -- Map out of the induced graph, then include the difference graph in H.
  let f : residual H F T D →g (H \ F) := ⟨Subtype.val, fun h => h⟩
  let q : (H \ F).Walk x y := p.map f
  have hle : H \ F ≤ H := fun _ _ h => h.1
  have hsupport (v : V) (hv : v ∈ (q.mapLe hle).support) : v ∈ T \ D := by
    rw [Walk.support_mapLe_eq_support, show q.support = p.support.map f from p.support_map f] at hv
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
    exact u.property
  refine ⟨q.mapLe hle, (Walk.isPath_mapLe hle).mpr ((Walk.isPath_map_iff_of_injective
    (f := f) Subtype.val_injective).mpr hp), ?_, ?_, fun v hv => (mem_sdiff.mp (hsupport v hv)).1, ?_⟩
  · simpa only [Walk.length_mapLe, q, Walk.length_map] using hshort
  · rw [Walk.edgeSet_mapLe_eq_edgeSet]
    apply Set.disjoint_left.mpr
    intro e he
    have hm := q.edges_subset_edgeSet he
    rw [edgeSet_sdiff] at hm
    exact hm.2
  · intro v hv hvx hvy
    simpa [D, saturated, A, hvx, hvy] using (mem_sdiff.mp (hsupport v hv)).2

open Classical in
/-- Run the safe step on each prefix. `Routed.snoc` charges the length to the
edge budget and updates the degree bound using the end load of the new prefix. -/
private theorem ordered {ι : Type*} (B : Budgets n) (safe : SafeBank H z n T)
    (qs : List ι) (x y : ι → V) (hcount : qs.length ≤ n)
    (hends : ∀ i ∈ qs, x i ∈ T ∧ y i ∈ T ∧ z (x i) = z (y i))
    (hload : ∀ v, (endLoad x y qs v : ℝ) ≤ (n : ℝ) ^ (0.25 : ℝ)) :
    ∃ ps : List (Leg H x y), Routed T ((n : ℝ) ^ (0.02 : ℝ)) ((n : ℝ) ^ (0.95 : ℝ))
      (fun _ _ => ∅) qs ps := by
  let L := (n : ℝ) ^ (0.02 : ℝ)
  let A := (n : ℝ) ^ (0.95 : ℝ)
  have hL : 0 ≤ L := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hA : 0 ≤ A := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hnL : (n : ℝ) * L = (n : ℝ) ^ (1.02 : ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one (zero_lt_one.trans_le B.one_le).ne']; norm_num
  have build (r : List ι) (hr : r.IsPrefix qs) :
      ∃ ps : List (Leg H x y), Routed T L A (fun _ _ => ∅) r ps := by
    induction r using List.reverseRecOn with
    | nil =>
      refine ⟨[], ⟨⟨by simp, by simp⟩, rfl, ?_, ?_⟩⟩
      · have he : (used ([] : List (Leg H x y))).edgeFinset = ∅ := by
          ext e; rw [mem_edgeFinset]; simp
        rw [he]; simp
      · intro v
        have hv : (used ([] : List (Leg H x y))).neighborFinset v = ∅ := by
          ext u; rw [mem_neighborFinset]; simp
        rw [degree, hv]; simp [endLoad]; linarith
    | append_singleton r i ih =>
      have hr' := (r.prefix_append [i]).trans hr
      obtain ⟨ps, hps⟩ := ih hr'
      have hE : ((used ps).edgeFinset.card : ℝ) ≤ (n : ℝ) ^ (1.02 : ℝ) := calc
        _ ≤ r.length * L := hps.edge_bound
        _ ≤ (n : ℝ) * L := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr'.length_le.trans hcount)) hL
        _ = _ := hnL
      have hF (v : V) : ((used ps).degree v : ℝ) ≤ (n : ℝ) ^ (0.96 : ℝ) := calc
        _ ≤ A + 2 + endLoad x y r v := hps.degree_bound v
        _ ≤ A + 2 + (n : ℝ) ^ (0.25 : ℝ) := add_le_add le_rfl
          ((Nat.cast_le.mpr (endLoad_prefix hr' v)).trans (hload v))
        _ ≤ _ := B.degree
      obtain ⟨hx, hy, hxy⟩ := hends i (hr.subset (by simp))
      obtain ⟨p, hp, hl, hf, hin, hint⟩ := safe_step B safe (used ps) hE hF hx hy hxy
      let t : Leg H x y := ⟨i, p, hp⟩
      exact ⟨ps ++ [t], hps.snoc (t := t) ⟨hl, hin, fun v hv hvx hvy =>
        ⟨notMem_empty v, hint v hv hvx hvy⟩⟩ hf⟩
  exact build qs (List.prefix_refl _)

private theorem routes_of_budgets (B : Budgets n) (safe : SafeBank H z n T) : RoutesBank H z n T := by
  classical
  intro k hk x y hends hload
  let qs := (univ : Finset (Fin k)).toList
  have load (v : V) : (endLoad x y qs v : ℝ) ≤ (n : ℝ) ^ (0.25 : ℝ) := by
    have he : endLoad x y qs v = (univ.filter fun i => x i = v ∨ y i = v).card := by
      rw [endLoad, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((nodup_toList (univ : Finset (Fin k))).filter _),
        List.toFinset_filter, toList_toFinset]
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro i _
      simp only [decide_eq_true_eq]
      exact or_congr eq_comm eq_comm
    exact he ▸ hload v
  obtain ⟨ps, hps⟩ := ordered B safe qs x y (by simpa [qs] using hk) (fun i _ => hends i) load
  -- Retrieve each dependent walk by request label rather than by its endpoints.
  have locate (i : Fin k) : ∃ (p : H.Walk (x i) (y i)) (hp : p.IsPath),
      (⟨i, p, hp⟩ : Leg H x y) ∈ ps := by
    have hi : i ∈ ps.map Leg.request := by rw [hps.labels]; simp [qs]
    obtain ⟨⟨j, p, hp⟩, ht, he⟩ := List.mem_map.mp hi
    cases he
    exact ⟨p, hp, ht⟩
  choose q hp hm using locate
  have inside (t : Leg H x y) (ht : t ∈ ps) : ∀ v ∈ t.walk.support, v ∈ T := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ht
    exact (hps.step j j.isLt).inside
  refine ⟨q, fun i => ⟨hp i, inside _ (hm i)⟩, ?_⟩
  let : Std.Symm (fun t u : Leg H x y => Disjoint t.walk.edgeSet u.walk.edgeSet) :=
    ⟨fun _ _ h => h.symm⟩
  intro i j hij
  exact hps.disjoint.forall (hm i) (hm j) (fun he => hij (congrArg Leg.request he))

end BankRoute

/-- At all sufficiently large orders, a safe bank routes all the labelled
same-zone requests in `RoutesBank`. In particular take `n = Fintype.card V`;
the threshold only depends on the scalar routing budgets. -/
theorem routes_of_safe.{u, v} :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {V : Type u} [Fintype V] {Z : Type v}
      (H : SimpleGraph V) (z : V → Z) (T : Finset V), SafeBank H z n T → RoutesBank H z n T := by
  apply eventually_atTop.mp
  filter_upwards [BankRoute.eventually_budgets] with n B
  intro V _ Z H z T safe
  exact BankRoute.routes_of_budgets B safe

end EG184
