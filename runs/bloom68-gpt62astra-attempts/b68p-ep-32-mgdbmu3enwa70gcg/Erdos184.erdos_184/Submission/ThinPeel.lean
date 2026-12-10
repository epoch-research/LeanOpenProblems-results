import Submission.ThinPacking

/-!
# Local stripping in a graph of bounded circumference

Apply constant-weight Pósa to get a set `S` with closed neighborhood `U`.
Only the edges meeting `S` go into the supported graph on which we use the
local packing. Delete **all** these edges before recursing, including the
unpacked ones. Charging `|U| ≤ 3 |S|` to newly isolated live vertices pays
both the block count and the residual edge count.
-/

open SimpleGraph

universe u
namespace Weighted184.Thinning
variable {V : Type u} {G J : SimpleGraph V}

/-- Edge-subgraph with exactly the edges touching `S`. -/
private def stars (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ S ∨ y ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

open Classical in
private theorem stars_supported [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    (stars G S).support ⊆ (↑(S ∪ border G S) : Set V) := by
  intro x hx
  obtain ⟨y, ha, hor⟩ := ((stars G S).mem_support).mp hx
  by_cases hxS : x ∈ S
  · exact Finset.mem_union_left _ hxS
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hxS, y, hor.resolve_left hxS, ha.symm⟩)

private theorem not_live_of_isolated [Fintype V] {x : V} (h : J.IsIsolated x) : x ∉ live J := by
  classical
  simp [live, h.degree_eq_zero]

open Classical in
private theorem drop_live [Fintype V] (S : Finset V) (hs : ∀ x ∈ S, 0 < G.degree x) :
    S.card + (live (G.deleteEdges (stars G S).edgeSet)).card ≤ (live G).card := by
  let J := G.deleteEdges (stars G S).edgeSet
  have hiso (x) (hx : x ∈ S) : J.IsIsolated x := by
    intro y hy
    obtain ⟨ha, hn⟩ := deleteEdges_adj.mp hy
    exact hn (show (stars G S).Adj x y from ⟨ha, Or.inl hx⟩)
  have hdis : Disjoint S (live J) := Finset.disjoint_left.mpr fun x hx =>
    not_live_of_isolated (hiso x hx)
  have hsub : S ∪ live J ⊆ live G := Finset.union_subset
    (fun x hx => by simpa [live] using hs x hx) (live_sub (G.deleteEdges_le _))
  simpa only [Finset.card_union_of_disjoint hdis] using Finset.card_le_card hsub

private theorem light_sub {w : V → ℝ} (h : Light G w) (hle : J ≤ G) : Light J w := by
  intro r p hp
  simpa only [Walk.support_mapLe_eq_support] using h (p.mapLe hle) (hp.mapLe hle)

open Classical in
/-- Local form of the oracle, after linearizing its residual bound for orders `≤ L`. -/
def SmallOracle (K : ℕ) (L B : ℝ) : Prop :=
  ∀ {W : Type u} [Fintype W] (H : SimpleGraph W), (Fintype.card W : ℝ) ≤ L →
    ∃ P : Blocks W, Packing H P ∧ P.card ≤ K * Fintype.card W ∧
      ((rest H P).edgeFinset.card : ℝ) ≤ B * Fintype.card W

open Classical in
private theorem light_step [Fintype V] {t B : ℝ} {K : ℕ} (ht : 1 < t) (hB : 0 ≤ B)
    (oracle : SmallOracle.{u} K (2*t) B) (light : Light G (fun _ => 1/t)) (he : ∃ x y, G.Adj x y) :
    ∃ (H : SimpleGraph V) (k : ℕ) (P : Blocks V), H ≤ G ∧ 0 < k ∧
      k + (live (G.deleteEdges H.edgeSet)).card ≤ (live G).card ∧ Packing H P ∧
      P.card ≤ (3*K)*k ∧ ((rest H P).edgeFinset.card : ℝ) ≤ (3*B)*k := by
  have ht' : 0 < t := by linarith
  obtain ⟨S, hs, hbor, hmass, hdeg⟩ := weighted_posa (fun _ => by positivity)
    (fun _ => (div_lt_iff₀ ht').mpr (by simpa using ht)) light he
  let U := S ∪ border G S
  let H := stars G S
  have hU : U.card ≤ 3*S.card := by
    have hu := Finset.card_union_le S (border G S)
    change U.card ≤ _ at hu
    omega
  have hmass' : (U.card : ℝ)/t < 2 := by simpa [U, div_eq_mul_inv] using hmass
  have hsmall : (Fintype.card ↥U : ℝ) ≤ 2*t := by
    simpa only [Fintype.card_coe] using ((div_lt_iff₀ ht').mp hmass').le
  obtain ⟨Q, hQ, hQc, hQr⟩ := @oracle ↥U inferInstance (H.induce (U : Set V)) hsmall
  obtain ⟨P, hP, hPc, hPr⟩ := lift_supported H U (stars_supported G S) hQ
  refine ⟨H, S.card, P, fun _ _ h => h.1, hs.card_pos, drop_live S hdeg, hP, ?_, ?_⟩
  · rw [Fintype.card_coe] at hQc
    calc
      _ ≤ K*U.card := hPc.trans hQc
      _ ≤ K*(3*S.card) := Nat.mul_le_mul_left _ hU
      _ = _ := by ring
  · rw [Fintype.card_coe] at hQr
    calc
      _ ≤ ((rest (H.induce (U : Set V)) Q).edgeFinset.card : ℝ) := by exact_mod_cast hPr
      _ ≤ B*U.card := hQr
      _ ≤ B*(3*S.card) := mul_le_mul_of_nonneg_left (by exact_mod_cast hU) hB
      _ = _ := by ring

open Classical in
/-- The sum of the sizes passed to the oracle is paid at most three times
per live vertex, even though border vertices may occur in several calls. -/
theorem pack_light [Fintype V] {t B : ℝ} {K : ℕ} (ht : 1 < t) (hB : 0 ≤ B)
    (oracle : SmallOracle.{u} K (2*t) B) (G : SimpleGraph V) :
    Light G (fun _ => 1/t) → ∃ P : Blocks V, Packing G P ∧
      P.card ≤ (3*K)*(live G).card ∧ ((rest G P).edgeFinset.card : ℝ) ≤ (3*B)*(live G).card := by
  induction G using (measure (fun H : SimpleGraph V => (live H).card)).wf.induction with
  | h G ih =>
    intro light
    by_cases he : ∃ x y, G.Adj x y
    · obtain ⟨H, k, P, hle, hk, hdrop, hP, hc, hr⟩ := light_step ht hB oracle light he
      let J := G.deleteEdges H.edgeSet
      change k + (live J).card ≤ _ at hdrop
      obtain ⟨Q, hQ, hcQ, hrQ⟩ := ih J (show (live J).card < (live G).card by omega)
        (light_sub light (G.deleteEdges_le _))
      obtain ⟨hpack, hsplit⟩ := split_packing hle hP hQ
      refine ⟨P ∪ Q, hpack, ?_, ?_⟩
      · calc
          _ ≤ P.card + Q.card := Finset.card_union_le ..
          _ ≤ (3*K)*k + (3*K)*(live J).card := Nat.add_le_add hc hcQ
          _ ≤ _ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hdrop
      · calc
          _ ≤ ((rest H P).edgeFinset.card : ℝ) + (rest J Q).edgeFinset.card := by exact_mod_cast hsplit
          _ ≤ (3*B)*k + (3*B)*(live J).card := add_le_add hr hrQ
          _ ≤ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdrop) (by positivity)
    · have hbot : G = ⊥ := bot_unique fun x y hxy => (he ⟨x,y,hxy⟩).elim
      refine ⟨∅, by simp [Packing], by simp, ?_⟩
      have hz : (rest G ∅).edgeFinset = ∅ := edgeFinset_eq_empty.mpr ((rest_empty G).trans hbot)
      rw [hz, Finset.card_empty, Nat.cast_zero]
      positivity

end Weighted184.Thinning
