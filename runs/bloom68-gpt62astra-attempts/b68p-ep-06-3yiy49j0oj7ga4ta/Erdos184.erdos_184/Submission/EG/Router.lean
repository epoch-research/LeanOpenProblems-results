import Submission.EG.RouterPath

/-!
# A resilient three-colour router

In a reserve with edge expansion `N^.969`, take fixed balls with entry
threshold `N^.938 / 4`. They cover the region in at most `ceil(4 N^.062)+1`
steps. Balance their neighborhoods simultaneously, before seeing the forbidden
vertices or spent edges. The same colouring can balance a further `N^3` sets.

`colored_router` is the endpoint theorem. `colored_router_with_balance` allows
extra prescribed sets and needs no lower bound on the order of the region.
-/
namespace EG
open Filter

/-- All routing requests are made *after* the colouring is chosen. `length`
counts vertices, and `W` restricts only the internal vertices. -/
def ColoredRouter (N : ℕ) (U : Finset ℕ) (R : Edges ℕ) (col : ℕ → Fin 3) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ (i : Fin 3) (W : Finset ℕ),
    (W.card : ℝ) ≤ (N : ℝ)^(91/100 : ℝ) → ∀ F ⊆ R,
    (∀ x ∈ U, ((adjIn F x U).card : ℝ) ≤ (N : ℝ)^(90/100 : ℝ)) →
    ∃ l : List ℕ, l.Nodup ∧ l.head? = some u ∧ l.getLast? = some v ∧ l.toFinset ⊆ U ∧
      pathEdges l ⊆ R \ F ∧ (l.length : ℝ) ≤ (N : ℝ)^(7/100 : ℝ) ∧
      ∀ x ∈ l, x ≠ u → x ≠ v → col x = i ∧ x ∉ W

namespace Router

private noncomputable def threshold (N : ℕ) : ℝ := (N : ℝ)^(938/1000 : ℝ)/4
private noncomputable def depth (N : ℕ) : ℕ := ⌈4 * (N : ℝ)^(62/1000 : ℝ)⌉₊ + 1

private structure Margins (N : ℕ) : Prop where
  pos : (0 : ℝ) < N
  threshold_pos : 0 < threshold N
  half : 2 * threshold N ≤ (N : ℝ)^(969/1000 : ℝ)
  scale : 4 * N * threshold N ≤ (N : ℝ)^(969/1000 : ℝ) * (N : ℝ)^(969/1000 : ℝ)
  cover : (N : ℝ) < (depth N : ℝ) * threshold N
  large : (N : ℝ)^(3/10 : ℝ) ≤ threshold N
  slack : (N : ℝ)^(91/100 : ℝ) + 2*(N : ℝ)^(90/100 : ℝ) + 2 < threshold N / 6
  length_le : (depth N : ℝ) + 3 ≤ (N : ℝ)^(7/100 : ℝ)
  depth_le : depth N ≤ N

private theorem eventually_scaled_le (a b c : ℝ) (hab : a < b) :
    ∀ᶠ N : ℕ in atTop, c * (N : ℝ)^a ≤ (N : ℝ)^b := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^(b-a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop c, eventually_gt_atTop (0 : ℕ)] with N hc hN
  calc c * (N : ℝ)^a ≤ (N : ℝ)^(b-a) * (N : ℝ)^a :=
         mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg N.cast_nonneg _)
       _ = _ := by rw [← Real.rpow_add (Nat.cast_pos.mpr hN), sub_add_cancel]

private theorem eventually_margins : ∀ᶠ N : ℕ in atTop, Margins N := by
  filter_upwards [eventually_scaled_le (91/100) (938/1000) 144 (by norm_num),
    eventually_scaled_le (62/1000) (7/100) 9 (by norm_num), eventually_ge_atTop (1 : ℕ)] with N hb hl hN
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := zero_lt_one.trans_le h1
  have ht : 0 < threshold N := div_pos (Real.rpow_pos_of_pos hpos _) (by norm_num)
  have hpower {a b : ℝ} (hab : a ≤ b) := Real.rpow_le_rpow_of_exponent_le h1 hab
  have ha (a : ℝ) (ha : 0 ≤ a) := Real.one_le_rpow h1 ha
  have hdep : (4 * (N : ℝ)^(62/1000 : ℝ)) < (depth N : ℝ) := by
    unfold depth; push_cast; linarith only [Nat.le_ceil (4 * (N : ℝ)^(62/1000 : ℝ))]
  have hprod : (N : ℝ)^(62/1000 : ℝ) * (N : ℝ)^(938/1000 : ℝ) = N := by
    rw [← Real.rpow_add hpos]; norm_num
  have hlength : (depth N : ℝ) + 3 ≤ (N : ℝ)^(7/100 : ℝ) := by
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (N : ℝ)^(62/1000 : ℝ))
    unfold depth; push_cast; linarith only [hc, hl, ha (62/1000) (by norm_num)]
  refine ⟨hpos, ht, ?_, ?_, ?_, ?_, ?_, hlength, ?_⟩
  · unfold threshold; linarith only [hpower (by norm_num : (938/1000 : ℝ) ≤ 969/1000),
      ha (938/1000) (by norm_num)]
  · rw [← Real.rpow_add hpos, show (969/1000 : ℝ) + 969/1000 = 938/1000 + 1 by norm_num,
      Real.rpow_add_one hpos.ne']
    unfold threshold; linarith only
  · calc (N : ℝ) = (4 * (N : ℝ)^(62/1000 : ℝ)) * threshold N := by
           unfold threshold; linarith only [hprod]
         _ < _ := mul_lt_mul_of_pos_right hdep ht
  · unfold threshold; linarith only [hb, hpower (by norm_num : (3/10 : ℝ) ≤ 91/100), ha (91/100) (by norm_num)]
  · unfold threshold; linarith only [hb, hpower (by norm_num : (90/100 : ℝ) ≤ 91/100), ha (91/100) (by norm_num)]
  · have hp := hpower (by norm_num : (7/100 : ℝ) ≤ 1)
    rw [Real.rpow_one] at hp
    exact Nat.cast_le.mp (by linarith only [hlength, hp] : (depth N : ℝ) ≤ (N : ℝ))

end Router

/-- The colourings for all calls and for all extra prescribed sets are the same.
For example, the extra sets can be neighborhoods into `U` of vertices outside
`U` in another graph. Only their number, not the size of their union, is bounded. -/
theorem colored_router_with_balance : ∀ᶠ N : ℕ in atTop,
    ∀ (U : Finset ℕ) (R : Edges ℕ) (A : Finset (Finset ℕ)), U.card ≤ N →
    Expands R U ((N : ℝ)^(969/1000 : ℝ)) → A.card ≤ N^3 → ∃ col : ℕ → Fin 3,
      ColoredRouter N U R col ∧ ∀ S ∈ A, (N : ℝ)^(3/10 : ℝ) ≤ S.card → ColorBalanced col S := by
  filter_upwards [choose_balanced_colors, Router.eventually_margins, eventually_ge_atTop (3 : ℕ)] with N hchoose hm hN
  intro U R A hU hex hA
  let t := Router.threshold N
  let K := Router.depth N
  let T := Router.tests R U t K
  have hcard : (A ∪ T).card ≤ N^4 := calc
    _ ≤ A.card + T.card := Finset.card_union_le _ _
    _ ≤ N^3 + (N + N*N*N) := Nat.add_le_add hA ((Router.card_tests R U t K).trans
      (Nat.add_le_add hU (Nat.mul_le_mul (Nat.mul_le_mul hU hm.depth_le) hU)))
    _ ≤ 3 * N^3 := by
      have hpow := Nat.pow_le_pow_right (by omega : 0 < N) (by decide : 1 ≤ 3)
      rw [pow_one] at hpow; linarith only [hpow]
    _ ≤ N * N^3 := Nat.mul_le_mul_right _ hN
    _ = _ := by ring
  obtain ⟨col, hc⟩ := hchoose (A ∪ T) hcard
  refine ⟨col, ?_, fun S hS => hc S (Finset.mem_union_left _ hS)⟩
  have hbal (S : Finset ℕ) (hS : S ∈ T) (hs : t ≤ (S.card : ℝ)) : ColorBalanced col S :=
    hc S (Finset.mem_union_right _ hS) (hm.large.trans hs)
  intro u hu v hv huv i W hw F _ hF
  have h2 : 2 ≤ U.card := by
    rw [← Finset.card_pair huv]; exact Finset.card_le_card (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
  have hfull := Router.layer_full hv h2 hex hm.pos (Nat.cast_le.mpr hU) hm.threshold_pos hm.half hm.scale K hm.cover
  have hdeg := Router.degree_of_expands h2 hex hu
  obtain ⟨l, hn, hh, hl, hin, he, hlen, hgood⟩ := Router.route_of_balance (W := W) hbal hu hv huv i hfull
    (by linarith only [hdeg, hm.half, hm.threshold_pos]) hF (by linarith only [hw, hm.slack])
  have hlen' : (l.length : ℝ) ≤ (K : ℝ) + 3 := by exact_mod_cast hlen
  exact ⟨l, hn, hh, hl, hin, he, hlen'.trans hm.length_le, hgood⟩

/-- In particular the router can simultaneously balance the large attachment
neighborhoods of all the hubs. `E` is the original graph, not the reserve. -/
theorem colored_router_with_hubs : ∀ᶠ N : ℕ in atTop,
    ∀ (U : Finset ℕ) (R : Edges ℕ) (H : Finset ℕ) (E : Edges ℕ), U.card ≤ N →
    Expands R U ((N : ℝ)^(969/1000 : ℝ)) → H.card ≤ N → ∃ col : ℕ → Fin 3,
      ColoredRouter N U R col ∧ ∀ z ∈ H, (N : ℝ)^(4/10 : ℝ) ≤ (adjIn E z U).card →
        ColorBalanced col (adjIn E z U) := by
  filter_upwards [colored_router_with_balance, eventually_ge_atTop (1 : ℕ)] with N hrouter hN
  intro U R H E hU hex hH
  let A := H.image fun z => adjIn E z U
  have hcard : A.card ≤ N^3 := Finset.card_image_le.trans (hH.trans (by
    simpa using Nat.pow_le_pow_right hN (by decide : 1 ≤ 3)))
  obtain ⟨col, hroute, hbal⟩ := hrouter U R A hU hex hcard
  exact ⟨col, hroute, fun z hz hd => hbal _ (Finset.mem_image_of_mem _ hz)
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1 : ℝ) ≤ N)
      (by norm_num : (3/10 : ℝ) ≤ 4/10)).trans hd)⟩

/-- Section 2 endpoint: a single colouring works for every pair, chosen colour,
forbidden vertex set, and spent edge set. The endpoints need not avoid `W`. -/
theorem colored_router : ∀ᶠ N : ℕ in atTop, ∀ (U : Finset ℕ) (R : Edges ℕ), U.card ≤ N →
    (N : ℝ)^(998/1000 : ℝ) ≤ U.card → On R U → Expands R U ((N : ℝ)^(969/1000 : ℝ)) →
    ∃ col : ℕ → Fin 3, ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ (i : Fin 3) (W : Finset ℕ),
      (W.card : ℝ) ≤ (N : ℝ)^(91/100 : ℝ) → ∀ F ⊆ R,
      (∀ x ∈ U, ((adjIn F x U).card : ℝ) ≤ (N : ℝ)^(90/100 : ℝ)) →
      ∃ l : List ℕ, l.Nodup ∧ l.head? = some u ∧ l.getLast? = some v ∧ l.toFinset ⊆ U ∧
        pathEdges l ⊆ R \ F ∧ (l.length : ℝ) ≤ (N : ℝ)^(7/100 : ℝ) ∧
        ∀ x ∈ l, x ≠ u → x ≠ v → col x = i ∧ x ∉ W := by
  filter_upwards [colored_router_with_balance] with N hN
  intro U R hU _ _ hex
  obtain ⟨col, hroute, _⟩ := hN U R ∅ hU hex (by simp)
  exact ⟨col, hroute⟩

end EG
