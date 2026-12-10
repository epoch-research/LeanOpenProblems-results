import Submission.CoreDefs
import FormalConjecturesUtil

/-!
# A family of large sets certifying short routes through a reservoir

The family is fixed *before* choosing the reservoir, the residual graph,
blocked vertices, or the endpoints. The layer transition requires many
predecessors rather than just one; this is what makes it robust to deletions.
-/

namespace EG184
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]

private noncomputable def layerStep (m : ℕ) (S : Finset V) : Finset V :=
  S ∪ Finset.univ.filter (fun v => m ≤ (S ∩ G.neighborFinset v).card)

private noncomputable def routingLayer (m : ℕ) (x : V) : ℕ → Finset V
  | 0 => G.neighborFinset x
  | i+1 => layerStep G m (routingLayer m x i)

/-- Frame zero supplies full neighborhoods; later frames supply the predecessor sets. -/
private noncomputable def layerFrame (m : ℕ) (x : V) : ℕ → Finset V
  | 0 => Finset.univ
  | i+1 => routingLayer G m x i

private noncomputable def layerFamily (m : ℕ) : Finset (Finset V) :=
  ((((Finset.univ ×ˢ Finset.range (Fintype.card V)) ×ˢ Finset.univ).image
    (fun a : (V × ℕ) × V => layerFrame G m a.1.1 a.1.2 ∩ G.neighborFinset a.2)).filter
      (fun s => m ≤ s.card))

private theorem layerFamily_card (m : ℕ) : (layerFamily G m).card ≤ (Fintype.card V)^3 := by
  unfold layerFamily
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp only [Finset.card_product, Finset.card_univ, Finset.card_range]
  exact le_of_eq (by ring)

/-- The predetermined family of full neighborhoods and layer-predecessor neighborhoods,
filtered to keep only sets larger than `n/(8t²)`. -/
noncomputable def routingFamily (t : ℕ) : Finset (Finset V) :=
  layerFamily G (Fintype.card V / (8 * t^2) + 1)

theorem routingFamily_card_le (t : ℕ) : (routingFamily G t).card ≤ (Fintype.card V)^3 :=
  layerFamily_card G _

/-- An unrounded lower bound on the sizes of the test sets. -/
theorem routingFamily_large {t : ℕ} (ht : 1 ≤ t) {s : Finset V} (hs : s ∈ routingFamily G t) :
    Fintype.card V < 8 * t^2 * s.card := by
  have h : Fintype.card V / (8 * t^2) < s.card := (Finset.mem_filter.mp hs).2
  rw [Nat.mul_comm (8 * t^2)]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp h

private theorem pred_mem_layerFamily {m i : ℕ} (x v : V) (hi : i + 1 < Fintype.card V)
    (hm : m ≤ (routingLayer G m x i ∩ G.neighborFinset v).card) :
    routingLayer G m x i ∩ G.neighborFinset v ∈ layerFamily G m := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨((x, i + 1), v), ?_, rfl⟩, hm⟩
  simp [hi]

private theorem layer_subset_step (m : ℕ) (S : Finset V) : S ⊆ layerStep G m S :=
  Finset.subset_union_left

private theorem neighbors_subset_layer (m : ℕ) (x : V) (i : ℕ) :
    G.neighborFinset x ⊆ routingLayer G m x i := by
  induction i with
  | zero => exact fun _ h => h
  | succ i ih => exact ih.trans (layer_subset_step G m _)

omit [Fintype V] in
private theorem layer_cross_rows (C S : Finset V) :
    cross G C S = ∑ v ∈ C, (S ∩ G.neighborFinset v).card := by
  classical
  have hrow (v : V) : S.filter (G.Adj v) = S ∩ G.neighborFinset v := by ext; simp
  simp only [← hrow, cross, Finset.card_filter, Finset.sum_product]

variable {G} {t : ℕ}

/-- A convenient division-free consequence of the singleton cuts. -/
private theorem layer_degree (hG : CutDense G t) (hn : 2 ≤ Fintype.card V) (x : V) :
    Fintype.card V ≤ 2 * t * (G.neighborFinset x).card := by
  have h := hG {x}
  rw [layer_cross_rows, Finset.sum_singleton, Finset.card_compl, Finset.card_singleton,
    Nat.one_mul] at h
  have hd := h.trans (Nat.mul_le_mul_left t (Finset.card_le_card Finset.inter_subset_right))
  rw [Nat.mul_assoc]
  omega

/-- At least a `1/(2t)` share of the complement is added whenever the layer
is large compared to the threshold. The small rows contribute at most `|C|m`. -/
private theorem layer_gain (hG : CutDense G t) (m : ℕ) (S : Finset V)
    (hS : 0 < S.card) (hm : 2 * t * m ≤ S.card) :
    Sᶜ.card ≤ 2 * t * (layerStep G m S \ S).card := by
  classical
  let A := layerStep G m S \ S
  have hsub : A ⊆ Sᶜ := fun _ hv => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2
  have hbound : cross G Sᶜ S ≤ Sᶜ.card * m + A.card * S.card := by
    rw [layer_cross_rows]
    calc
      _ ≤ ∑ v ∈ Sᶜ, (m + if v ∈ A then S.card else 0) := by
        apply Finset.sum_le_sum
        intro v hv
        by_cases h : v ∈ A
        · simp only [h, if_true]
          exact (Finset.card_le_card Finset.inter_subset_left).trans (Nat.le_add_left _ _)
        · simp only [h, if_false, Nat.add_zero]
          by_contra! hl
          exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.le⟩), Finset.mem_compl.mp hv⟩)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
        simp
  have hcut := hG Sᶜ
  rw [compl_compl] at hcut
  have hc := hcut.trans (Nat.mul_le_mul_left t hbound)
  change Sᶜ.card ≤ 2 * t * A.card
  apply Nat.le_of_mul_le_mul_left (c := S.card) _ hS
  nlinarith only [hc, Nat.mul_le_mul_left Sᶜ.card hm]

/-- After `8t²` steps every vertex has at least the threshold number of
predecessors, including vertices that already belonged to the layer. -/
private theorem layer_finish (hG : CutDense G t) (ht : 1 ≤ t)
    (hn : 16 * t^2 ≤ Fintype.card V) (x y : V) :
    let m := Fintype.card V / (8 * t^2) + 1
    m ≤ (routingLayer G m x (8 * t^2) ∩ G.neighborFinset y).card := by
  let n := Fintype.card V
  let L := 8 * t^2
  let m := n / L + 1
  let W := routingLayer G m x
  change m ≤ (W L ∩ G.neighborFinset y).card
  have hL : 0 < L := by dsimp [L]; positivity
  have hn2 : 2 ≤ n := by dsimp only [L] at hL; dsimp only [n]; omega
  have hm4sq : m * (4 * t^2) ≤ n := by
    have h := Nat.div_mul_le_self n L
    change n / L * (8 * t^2) ≤ n at h
    change 16 * t^2 ≤ n at hn
    dsimp only [m]
    nlinarith only [h, hn]
  have hdeg (z : V) : n ≤ 2 * t * (G.neighborFinset z).card := layer_degree hG hn2 z
  have hW (i : ℕ) : n ≤ 2 * t * (W i).card :=
    (hdeg x).trans (Nat.mul_le_mul_left _ (Finset.card_le_card (neighbors_subset_layer G m x i)))
  have hpos (i : ℕ) : 0 < (W i).card := by
    by_contra! hz
    have h := hW i
    rw [show (W i).card = 0 by omega, Nat.mul_zero] at h
    omega
  have hthresh (i : ℕ) : 2 * t * m ≤ (W i).card := by
    apply Nat.le_of_mul_le_mul_left (c := 2 * t) _ (by positivity)
    calc
      _ = m * (4 * t^2) := by ring
      _ ≤ n := hm4sq
      _ ≤ _ := hW i
  have lower (i : ℕ) : n ≤ 4 * t * (W i)ᶜ.card → i * n + L ≤ L * (W i).card := by
    induction i with
    | zero =>
      intro _
      simpa using Nat.mul_le_mul_left L (show 1 ≤ (W 0).card from hpos 0)
    | succ i ih =>
      intro hbig
      have hs : W i ⊆ W (i + 1) := layer_subset_step G m _
      have hprev : n ≤ 4 * t * (W i)ᶜ.card := hbig.trans (Nat.mul_le_mul_left _
        (Finset.card_le_card (Finset.compl_subset_compl.mpr hs)))
      have hg : (W i)ᶜ.card ≤ 2 * t * (W (i + 1) \ W i).card :=
        layer_gain hG m _ (hpos i) (hthresh i)
      have hgain : n ≤ L * (W (i + 1) \ W i).card := by
        calc
          _ ≤ 4 * t * (2 * t * (W (i + 1) \ W i).card) := hprev.trans (Nat.mul_le_mul_left _ hg)
          _ = _ := by dsimp only [L]; ring
      calc
        _ = (i * n + L) + n := by ring
        _ ≤ L * (W i).card + L * (W (i + 1) \ W i).card := Nat.add_le_add (ih hprev) hgain
        _ = _ := by
          rw [← Nat.mul_add, Nat.add_comm (W i).card, Finset.card_sdiff_add_card_eq_card hs]
  have hsmall : 4 * t * (W L)ᶜ.card < n := by
    by_contra! h
    have hlow := lower L h
    have hupp : L * (W L).card ≤ L * n := Nat.mul_le_mul_left _ (Finset.card_le_univ _)
    omega
  have hsub : G.neighborFinset y ⊆ (W L)ᶜ ∪ (W L ∩ G.neighborFinset y) := by
    intro z hz
    by_cases hw : z ∈ W L
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hz⟩)
    · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hw)
  have hd := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hm4 : 4 * t * m ≤ n := by
    rw [Nat.mul_comm (4 * t)]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 (Nat.le_self_pow (by decide) t))).trans hm4sq
  by_contra! h
  nlinarith only [hdeg y, hsmall, hm4, Nat.mul_le_mul_left (4*t) hd,
    Nat.mul_le_mul_left (4*t) h.le]

variable {H : SimpleGraph V} [∀ v, Fintype (H.neighborSet v)]

/-- Hit the explicit family, then route in any residual graph. Losses only need to
be bounded at unblocked vertices. In fact no distinct pair uses its direct edge,
even if one or both endpoints belong to `R`. -/
theorem CutDense.route_through_routingFamily (hG : CutDense G t) (ht : 1 ≤ t)
    (hn : 16 * t^2 ≤ Fintype.card V) (R : Finset V) {h d : ℕ}
    (hit : ∀ s ∈ routingFamily G t, h ≤ (s ∩ R).card) (Z : Finset V)
    (loss : ∀ v ∉ Z, (G.neighborFinset v \ H.neighborFinset v).card ≤ d)
    (budget : 2 * d + Z.card + 2 < h) {x y : V} (hx : x ∉ Z) (hy : y ∉ Z) :
    ∃ p : H.Walk x y, p.IsPath ∧ p.length ≤ 8 * t^2 + 2 ∧
      (∀ z ∈ p.support, z ≠ x → z ≠ y → z ∈ R \ Z) ∧ (x ≠ y → 2 ≤ p.length) := by
  classical
  by_cases hxy : x = y
  · subst y
    exact ⟨.nil, .nil, by simp, by simp, by simp⟩
  let L := 8 * t^2
  let m := Fintype.card V / L + 1
  let W := routingLayer G m x
  let D := fun v => G.neighborFinset v \ H.neighborFinset v
  -- Ban both endpoints as intermediates; ban start-edge losses for the entire induction.
  let B := insert x (insert y (Z ∪ D x))
  have hZB : Z ⊆ B := fun _ hz => Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))
  have hDB : D x ⊆ B := fun _ hd => Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ hd))
  have hxB : x ∈ B := by simp [B]
  have hyB : y ∈ B := by simp [B]
  have hB : B.card ≤ Z.card + d + 2 := by
    have h₁ := Finset.card_insert_le x (insert y (Z ∪ D x))
    have h₂ := Finset.card_insert_le y (Z ∪ D x)
    have h₃ := Finset.card_union_le Z (D x)
    have h₄ : (D x).card ≤ d := loss x hx
    dsimp only [B]
    omega
  have retain {u v : V} (hu : u ∈ G.neighborFinset v) (hd : u ∉ D v) : H.Adj v u := by
    apply (H.mem_neighborFinset v u).mp
    by_contra hnH
    exact hd (Finset.mem_sdiff.mpr ⟨hu, hnH⟩)
  have pick (i : ℕ) (hi : i ≤ L) (v : V) (hv : v ∉ Z)
      (hm : m ≤ (W i ∩ G.neighborFinset v).card) :
      ∃ u ∈ W i, u ∈ R \ B ∧ H.Adj u v := by
    have hi' : i + 1 < Fintype.card V := by
      dsimp only [L] at hi
      have : 0 < t^2 := by positivity
      omega
    let s := (W i ∩ G.neighborFinset v) ∩ R
    have hs : h ≤ s.card := hit _ (pred_mem_layerFamily G x v hi' hm)
    have hvD : (D v).card ≤ d := loss v hv
    have hbd : (B ∪ D v).card < s.card := by have := Finset.card_union_le B (D v); omega
    obtain ⟨u, hus, hu⟩ := Finset.not_subset.mp fun hsub => hbd.not_ge (Finset.card_le_card hsub)
    obtain ⟨huB, huD⟩ := Finset.notMem_union.mp hu
    obtain ⟨hup, huR⟩ := Finset.mem_inter.mp hus
    obtain ⟨huW, huG⟩ := Finset.mem_inter.mp hup
    exact ⟨u, huW, Finset.mem_sdiff.mpr ⟨huR, huB⟩, (retain huG huD).symm⟩
  have reach (i : ℕ) : i ≤ L → ∀ v ∈ W i, v ∈ R \ B →
      ∃ p : H.Walk x v, p.length ≤ i + 1 ∧ ∀ u ∈ p.support, u = x ∨ u ∈ R \ B := by
    induction i with
    | zero =>
      intro _ v hv hg
      have ha : H.Adj x v := retain hv (fun hd => (Finset.mem_sdiff.mp hg).2 (hDB hd))
      refine ⟨ha.toWalk, by simp, ?_⟩
      intro u hu
      rw [Adj.support_toWalk, List.mem_cons, List.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hg
    | succ i ih =>
      intro hi v hv hg
      have hi' : i ≤ L := by omega
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨p, hp, hs⟩ := ih hi' v hv hg
        exact ⟨p, by omega, hs⟩
      · have hvZ : v ∉ Z := fun hz => (Finset.mem_sdiff.mp hg).2 (hZB hz)
        obtain ⟨u, hu, hgu, huv⟩ := pick i hi' v hvZ (Finset.mem_filter.mp hv).2
        obtain ⟨p, hp, hs⟩ := ih hi' u hu hgu
        refine ⟨p.concat huv, by simpa only [Walk.length_concat] using Nat.succ_le_succ hp, ?_⟩
        intro a ha
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hs a ha
        · exact Or.inr hg
  obtain ⟨u, hu, hgu, huy⟩ := pick L le_rfl y hy (layer_finish hG ht hn x y)
  obtain ⟨p, hp, hs⟩ := reach L le_rfl u hu hgu
  -- Erase loops before appending `y`. The penultimate vertex cannot be `x`,
  -- and `y` is absent from the entire walk to that vertex.
  let q := p.bypass
  have hq (a : V) (ha : a ∈ q.support) : a = x ∨ a ∈ R \ B :=
    hs a (p.support_bypass_subset_support ha)
  have hyq : y ∉ q.support := by
    intro hmem
    rcases hq y hmem with he | hg
    · exact hxy he.symm
    · exact (Finset.mem_sdiff.mp hg).2 hyB
  have hpos : 0 < q.length := by
    by_contra! hz
    have he : x = u := Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hz)
    exact (Finset.mem_sdiff.mp hgu).2 (he ▸ hxB)
  refine ⟨q.concat huy, p.bypass_isPath.concat hyq huy, ?_, ?_, ?_⟩
  · rw [Walk.length_concat]
    exact Nat.succ_le_succ (p.length_bypass_le_length.trans hp)
  · intro z hz hzx hzy
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    have hg := Finset.mem_sdiff.mp ((hq z (hz.resolve_right hzy)).resolve_left hzx)
    exact Finset.mem_sdiff.mpr ⟨hg.1, fun hzZ => hg.2 (hZB hzZ)⟩
  · intro _
    rw [Walk.length_concat]
    omega

/-- A cut-dense graph has a polynomial-size family of large sets such that every
multicover is a short-path reservoir. The family works simultaneously for all
subsequent edge and vertex deletions satisfying the budget. -/
theorem CutDense.exists_routing_family (hG : CutDense G t) (ht : 1 ≤ t)
    (hn : 16 * t^2 ≤ Fintype.card V) :
    ∃ F : Finset (Finset V), F.card ≤ (Fintype.card V)^4 ∧
      (∀ s ∈ F, Fintype.card V / (10 * t^2) ≤ s.card) ∧
      ∀ (R : Finset V) (h : ℕ), (∀ s ∈ F, h ≤ (s ∩ R).card) →
        ∀ (H : SimpleGraph V) [∀ v, Fintype (H.neighborSet v)] (d : ℕ) (Z : Finset V),
          (∀ v ∉ Z, (G.neighborFinset v \ H.neighborFinset v).card ≤ d) →
          2 * d + 2 * Z.card + 5 < h → ∀ x ∉ Z, ∀ y ∉ Z,
          ∃ p : H.Walk x y, p.IsPath ∧ p.length ≤ 20 * t^2 + 4 ∧
            (∀ z ∈ p.support, z ≠ x → z ≠ y → z ∈ R \ Z) ∧ (x ≠ y → 2 ≤ p.length) := by
  have ht' : 0 < t^2 := by positivity
  refine ⟨routingFamily G t, (routingFamily_card_le G t).trans (Nat.pow_le_pow_right (by omega)
    (by decide)), ?_, ?_⟩
  · intro s hs
    apply Nat.div_le_of_le_mul
    exact (routingFamily_large G ht hs).le.trans (Nat.mul_le_mul_right _ (by omega))
  · intro R h hit H instH d Z loss budget x hx y hy
    obtain ⟨p, hp, hlen, hin, hlo⟩ := hG.route_through_routingFamily ht hn R hit Z loss
      (by omega) hx hy
    exact ⟨p, hp, by omega, hin, hlo⟩

end EG184
