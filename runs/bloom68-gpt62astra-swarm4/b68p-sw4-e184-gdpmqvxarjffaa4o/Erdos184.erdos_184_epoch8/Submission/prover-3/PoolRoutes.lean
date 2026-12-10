import Submission.CutDefs

/-!
# Short, robust paths through a vertex pool

`EG.poolRouter` constructs small test families for routing through pools in cut-dense
sets. `EG.cutDense_shortPath` is the deterministic version with the whole set as pool.
The graphs are ambient graphs: the vertex type itself need not be finite.
-/

namespace EG
open Finset SimpleGraph

noncomputable section

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A short simple route. Only endpoints are exempt from the vertex restrictions;
there is no exemption for edges incident to an endpoint. -/
def HasPoolPath (H : SimpleGraph V) (B Z : Finset V) (d : ℝ) (x y : V) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ 2 * ⌈8 / d⌉₊ + 2 ∧
    (∀ v ∈ p.support, v ≠ x → v ≠ y → v ∈ B ∧ v ∉ Z) ∧ Disjoint p.edgeSet H.edgeSet

private lemma cut_le_degrees (A T : Finset V) :
    cut G A T ≤ ∑ v ∈ A, degreeOn G T v := by
  unfold cut degreeOn
  rw [Rel.interedges_eq_biUnion]
  exact Finset.card_biUnion_le.trans_eq (by simp)

/-- The additions are disjoint from `R`, so their cardinality is exactly the gain. -/
private def additions (S R : Finset V) (d : ℝ) : Finset V :=
  (S \ R).filter fun v ↦ d * (R.card : ℝ) / 2 ≤ degreeOn G R v

private def layer (S : Finset V) (d : ℝ) (x : V) : ℕ → Finset V
  | 0 => S.filter (G.Adj x)
  | i + 1 => let R := layer S d x i; R ∪ additions G S R d

variable {G} {S R : Finset V} {d : ℝ} {x : V}

private lemma additions_sub : additions G S R d ⊆ S \ R := filter_subset _ _

private lemma layer_sub_succ (i : ℕ) : layer G S d x i ⊆ layer G S d x (i + 1) :=
  subset_union_left

private lemma layer_sub (i : ℕ) : layer G S d x i ⊆ S := by
  induction i with
  | zero => exact filter_subset _ _
  | succ i ih => exact union_subset ih (additions_sub.trans sdiff_subset)

private lemma layer_card_succ (i : ℕ) :
    (layer G S d x (i+1)).card = (layer G S d x i).card +
      (additions G S (layer G S d x i) d).card := by
  apply card_union_of_disjoint
  exact Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_sdiff.mp (additions_sub h₂)).2 h₁

private lemma seed_large (hdense : CutDense G S d) (hd : 0 < d) (hs : 2 ≤ S.card) (hx : x ∈ S) :
    d * (S.card : ℝ) / 2 ≤ (layer G S d x 0).card := by
  have hsub : {x} ⊆ S := singleton_subset_iff.mpr hx
  have h := hdense {x} hsub
  have hu := cut_le_degrees G ({x} : Finset V) (S \ {x})
  simp only [sum_singleton] at hu
  have hv : degreeOn G (S \ {x}) x ≤ degreeOn G S x :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have h' := h.trans (Nat.cast_le.mpr (hu.trans hv))
  rw [Finset.cast_card_sdiff hsub] at h'
  simp only [card_singleton, Nat.cast_one, mul_one] at h'
  change d * (S.card : ℝ) / 2 ≤ degreeOn G S x
  have hs' : (2 : ℝ) ≤ S.card := by exact_mod_cast hs
  nlinarith only [h', mul_nonneg hd.le (sub_nonneg.mpr hs')]

private lemma layer_seed_le (i : ℕ) : (layer G S d x 0).card ≤ (layer G S d x i).card := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (card_le_card (layer_sub_succ i))

/-- At least a `d/2` fraction of the complement joins the layer. -/
private lemma additions_large (hdense : CutDense G S d) (hd : 0 < d)
    (hR : R ⊆ S) (hr : 0 < R.card) :
    d * ((S \ R).card : ℝ) / 2 ≤ (additions G S R d).card := by
  let T := S \ R
  let C := additions G S R d
  let f := fun u ↦ (degreeOn G R u : ℝ)
  have hC : C ⊆ T := additions_sub
  have hcut := hdense R hR
  change d * (R.card : ℝ) * T.card ≤ cut G R T at hcut
  have := G.symm
  have hcomm : cut G R T = cut G T R := Rel.card_interedges_comm (r := G.Adj) _ _
  rw [hcomm] at hcut
  have hsum : (cut G T R : ℝ) ≤ ∑ u ∈ T, f u := by
    simpa only [f, Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr (cut_le_degrees G T R)
  have hgood : ∑ u ∈ C, f u ≤ (C.card : ℝ) * R.card := by
    calc
      _ ≤ ∑ _u ∈ C, (R.card : ℝ) := sum_le_sum fun _ _ ↦
        Nat.cast_le.mpr (card_filter_le _ _)
      _ = _ := by simp
  have hbad : ∑ u ∈ T \ C, f u ≤ (T.card : ℝ) * (d * R.card / 2) := by
    calc
      _ ≤ ∑ _u ∈ T \ C, (d * (R.card : ℝ) / 2) := by
        apply sum_le_sum
        intro u hu
        obtain ⟨huT, huC⟩ := mem_sdiff.mp hu
        exact le_of_not_ge fun h ↦ huC (mem_filter.mpr ⟨huT, h⟩)
      _ = ((T \ C).card : ℝ) * (d * R.card / 2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset))
        (by positivity)
  have hu := add_le_add hbad hgood
  rw [sum_sdiff hC] at hu
  have hall := hcut.trans (hsum.trans hu)
  apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < R.card by exact_mod_cast hr)).mp
  nlinarith only [hall]

private lemma seed_pos (hdense : CutDense G S d) (hd : 0 < d) (hs : 2 ≤ S.card) (hx : x ∈ S) :
    0 < (layer G S d x 0).card := by
  have h := seed_large hdense hd hs hx
  have hs' : (0 : ℝ) < S.card := Nat.cast_pos.mpr (by omega)
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h)

/-- Unless the layer already covers three quarters of `S`, each step gains
at least `d |S| / 8` vertices. -/
private lemma layer_dichotomy (hdense : CutDense G S d) (hd : 0 < d) (hs : 2 ≤ S.card)
    (hx : x ∈ S) (i : ℕ) :
    3 * (S.card : ℝ) / 4 ≤ (layer G S d x i).card ∨
      (i : ℝ) * (d * S.card / 8) ≤ (layer G S d x i).card := by
  induction i with
  | zero => right; simp
  | succ i ih =>
    let R := layer G S d x i
    by_cases h : 3 * (S.card : ℝ) / 4 ≤ R.card
    · exact Or.inl (h.trans (Nat.cast_le.mpr (card_le_card (layer_sub_succ i))))
    · right
      have hi := ih.resolve_left h
      have hR : R ⊆ S := layer_sub i
      have hRpos : 0 < R.card := (seed_pos hdense hd hs hx).trans_le (layer_seed_le i)
      have hg := additions_large hdense hd hR hRpos
      have hT : (S.card : ℝ) / 4 ≤ (S \ R).card := by
        rw [Finset.cast_card_sdiff hR]; linarith [lt_of_not_ge h]
      rw [layer_card_succ]
      simp only [Nat.cast_add, Nat.cast_succ]
      change (↑i + 1) * _ ≤ (R.card : ℝ) + (additions G S R d).card
      change (i : ℝ) * _ ≤ (R.card : ℝ) at hi
      nlinarith only [hi, hg, mul_le_mul_of_nonneg_left hT hd.le]

private lemma final_large (hdense : CutDense G S d) (hd : 0 < d) (hs : 2 ≤ S.card) (hx : x ∈ S) :
    3 * (S.card : ℝ) / 4 ≤ (layer G S d x ⌈8 / d⌉₊).card := by
  rcases layer_dichotomy hdense hd hs hx ⌈8 / d⌉₊ with h | h
  · exact h
  · have hL := (div_le_iff₀ hd).mp (Nat.le_ceil (8 / d))
    nlinarith only [h, mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) S.card),
      Nat.cast_nonneg (α := ℝ) S.card]

private lemma pool_size_le_seed (hd : 0 < d) (hd1 : d ≤ 1) (n : ℕ) :
    d^2 * (n : ℝ) / 4 ≤ d * n / 2 := by
  have h : 0 ≤ d * (n : ℝ) := by positivity
  nlinarith only [h, mul_le_mul_of_nonneg_right hd1 h]

variable (G) in
/-- A root's tests up to level `i`. Charge the initial neighborhood to one
seed vertex, then charge each new test to the entering vertex that produced it. -/
private def tests (S : Finset V) (d : ℝ) (x : V) : ℕ → Finset (Finset V)
  | 0 => {layer G S d x 0}
  | i + 1 => let R := layer G S d x i
             tests S d x i ∪ (additions G S R d).image (fun v ↦ R.filter (G.Adj v))

private lemma tests_card (hdense : CutDense G S d) (hd : 0 < d) (hs : 2 ≤ S.card)
    (hx : x ∈ S) (i : ℕ) : (tests G S d x i).card ≤ (layer G S d x i).card := by
  induction i with
  | zero => simpa only [tests, card_singleton] using Nat.succ_le_of_lt (seed_pos hdense hd hs hx)
  | succ i ih =>
    rw [layer_card_succ]
    exact (card_union_le _ _).trans (Nat.add_le_add ih card_image_le)

private lemma tests_good (hdense : CutDense G S d) (hd : 0 < d) (hd1 : d ≤ 1) (hs : 2 ≤ S.card)
    (hx : x ∈ S) (i : ℕ) :
    ∀ F ∈ tests G S d x i, F ⊆ S ∧ d^2 * (S.card : ℝ) / 4 ≤ F.card := by
  induction i with
  | zero =>
    intro F hF
    obtain rfl := mem_singleton.mp hF
    exact ⟨layer_sub 0, (pool_size_le_seed hd hd1 _).trans (seed_large hdense hd hs hx)⟩
  | succ i ih =>
    intro F hF
    obtain hold | hnew := mem_union.mp hF
    · exact ih _ hold
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hnew
      refine ⟨(filter_subset _ _).trans (layer_sub i), ?_⟩
      have hseed := (seed_large hdense hd hs hx).trans (Nat.cast_le.mpr (layer_seed_le i))
      apply le_trans _ (mem_filter.mp hu).2
      nlinarith only [mul_le_mul_of_nonneg_left hseed hd.le]

private lemma seed_test (i : ℕ) : S.filter (G.Adj x) ∈ tests G S d x i := by
  induction i with
  | zero => exact mem_singleton_self _
  | succ i ih => exact mem_union_left _ ih

variable (G) in
private def middle (S : Finset V) (d : ℝ) (x y : V) : Finset V :=
  layer G S d x ⌈8 / d⌉₊ ∩ layer G S d y ⌈8 / d⌉₊

private lemma middle_good (hdense : CutDense G S d) (hd : 0 < d) (hd1 : d ≤ 1) (hs : 2 ≤ S.card)
    (hx : x ∈ S) {y : V} (hy : y ∈ S) :
    middle G S d x y ⊆ S ∧ d^2 * (S.card : ℝ) / 4 ≤ (middle G S d x y).card := by
  refine ⟨inter_subset_left.trans (layer_sub _), (pool_size_le_seed hd hd1 _).trans ?_⟩
  have hu : (layer G S d x ⌈8 / d⌉₊ ∪ layer G S d y ⌈8 / d⌉₊).card ≤ S.card :=
    card_le_card (union_subset (layer_sub _) (layer_sub _))
  rw [middle, Finset.cast_card_inter]
  have hu' := (Nat.cast_le (α := ℝ)).mpr hu
  linarith only [hu', final_large hdense hd hs hx, final_large hdense hd hs hy,
    mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg (α := ℝ) S.card)]

variable (G) in
private def pools (S : Finset V) (d : ℝ) : Finset (Finset V) :=
  (S.biUnion fun x ↦ tests G S d x ⌈8 / d⌉₊) ∪
    ((S ×ˢ S).image fun p ↦ middle G S d p.1 p.2)

private lemma pools_card (hdense : CutDense G S d) (hd : 0 < d) (hs : 2 ≤ S.card) :
    (pools G S d).card ≤ 2 * S.card^2 := by
  have ht : (S.biUnion fun x ↦ tests G S d x ⌈8 / d⌉₊).card ≤ S.card * S.card := by
    calc
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _x ∈ S, S.card := sum_le_sum fun x hx ↦
        (tests_card hdense hd hs hx _).trans (card_le_card (layer_sub _))
      _ = _ := by simp
  have hm : ((S ×ˢ S).image fun p ↦ middle G S d p.1 p.2).card ≤ S.card * S.card :=
    card_image_le.trans_eq (card_product ..)
  calc
    _ ≤ _ := card_union_le _ _
    _ ≤ S.card * S.card + S.card * S.card := Nat.add_le_add ht hm
    _ = _ := by ring

private lemma pools_good (hdense : CutDense G S d) (hd : 0 < d) (hd1 : d ≤ 1) (hs : 2 ≤ S.card) :
    ∀ F ∈ pools G S d, F ⊆ S ∧ d^2 * (S.card : ℝ) / 4 ≤ F.card := by
  intro F hF
  obtain hl | hr := mem_union.mp hF
  · obtain ⟨x, hx, h⟩ := mem_biUnion.mp hl
    exact tests_good hdense hd hd1 hs hx _ _ h
  · obtain ⟨⟨x,y⟩, h, rfl⟩ := mem_image.mp hr
    exact middle_good hdense hd hd1 hs (mem_product.mp h).1 (mem_product.mp h).2

private lemma root_tests_sub_pools (hx : x ∈ S) : tests G S d x ⌈8 / d⌉₊ ⊆ pools G S d :=
  (subset_biUnion_of_mem (fun z ↦ tests G S d z ⌈8 / d⌉₊) hx).trans subset_union_left

/-- A pick avoids `Z` and the forbidden neighbors of two specified vertices. -/
private def CanPick (S B Z : Finset V) (H : SimpleGraph V) (F : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∃ w ∈ F, w ∈ B ∧ w ∉ Z ∧ ¬H.Adj a w ∧ ¬H.Adj b w

private lemma pick_of_card {B Z F : Finset V} {H : SimpleGraph V} [DecidableRel H.Adj]
    {D : ℕ} (hB : B ⊆ S) (hdeg : ∀ v ∈ S, degreeOn H S v ≤ D)
    (hroom : Z.card + 2 * D < (F ∩ B).card) : CanPick S B Z H F := by
  intro a ha b hb
  let A := S.filter (H.Adj a)
  let C := S.filter (H.Adj b)
  have ha' : A.card ≤ D := hdeg a ha
  have hb' : C.card ≤ D := hdeg b hb
  have hlt : (Z ∪ A ∪ C).card < (F ∩ B).card := by
    have h₁ := card_union_le Z A
    have h₂ := card_union_le (Z ∪ A) C
    omega
  obtain ⟨w, hw, hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hwF, hwB⟩ := mem_inter.mp hw
  simp only [mem_union, not_or] at hn
  exact ⟨w, hwF, hwB, hn.1.1, fun h ↦ hn.1.2 (mem_filter.mpr ⟨hB hwB, h⟩),
    fun h ↦ hn.2 (mem_filter.mpr ⟨hB hwB, h⟩)⟩

/-- Descend towards `x`. Keep the current vertex off the forbidden neighbors
of `x`, even in later layers: then the final edge in layer zero is safe. -/
private lemma walk_to_root {B Z : Finset V} {H : SimpleGraph V} (hx : x ∈ S) (i : ℕ)
    (hpick : ∀ F ∈ tests G S d x i, CanPick S B Z H F)
    {w : V} (hw : w ∈ layer G S d x i) (hwB : w ∈ B) (hwZ : w ∉ Z) (hsafe : ¬H.Adj x w) :
    ∃ p : G.Walk w x, p.length ≤ i + 1 ∧
      (∀ u ∈ p.support, u ≠ x → u ∈ B ∧ u ∉ Z) ∧ (∀ e ∈ p.edges, e ∉ H.edgeSet) := by
  induction i generalizing w with
  | zero =>
    have h : G.Adj w x := (mem_filter.mp hw).2.symm
    refine ⟨h.toWalk, by simp, ?_, ?_⟩
    · intro u hu hux
      have huv : u = w := by simpa [Adj.support_toWalk, hux] using hu
      exact huv ▸ ⟨hwB, hwZ⟩
    · intro e he
      obtain rfl : e = s(w,x) := by simpa [Adj.edges_toWalk] using he
      exact fun he' ↦ hsafe (H.mem_edgeSet.mp he').symm
  | succ i ih =>
    have hprev : ∀ F ∈ tests G S d x i, CanPick S B Z H F :=
      fun F hF ↦ hpick F (mem_union_left _ hF)
    obtain hold | hnew := mem_union.mp hw
    · obtain ⟨p, hl, hv, he⟩ := ih hprev hold hwB hwZ hsafe
      exact ⟨p, hl.trans (by omega), hv, he⟩
    · let F := (layer G S d x i).filter (G.Adj w)
      have hF : F ∈ tests G S d x (i+1) := mem_union_right _ (mem_image_of_mem _ hnew)
      have hwS : w ∈ S := (mem_sdiff.mp (additions_sub hnew)).1
      obtain ⟨v, hv, hvB, hvZ, hxv, hwv⟩ := hpick F hF x hx w hwS
      obtain ⟨hvR, hadj⟩ := mem_filter.mp hv
      obtain ⟨q, hl, hsup, he⟩ := ih hprev hvR hvB hvZ hxv
      refine ⟨q.cons hadj, by simpa only [Walk.length_cons] using Nat.add_le_add_right hl 1,
        ?_, ?_⟩
      · intro u hu hux
        obtain rfl | hu := List.mem_cons.mp hu
        · exact ⟨hwB, hwZ⟩
        · exact hsup _ hu hux
      · intro e hem
        obtain rfl | hem := List.mem_cons.mp hem
        · exact hwv
        · exact he _ hem

private lemma route_of_pick {B Z : Finset V} {H : SimpleGraph V}
    (hpick : ∀ F ∈ pools G S d, CanPick S B Z H F) (hx : x ∈ S) {y : V} (hy : y ∈ S) :
    HasPoolPath G H B Z d x y := by
  let L := ⌈8 / d⌉₊
  have hm : middle G S d x y ∈ pools G S d :=
    mem_union_right _ (mem_image_of_mem (fun p : V × V ↦ middle G S d p.1 p.2)
      (mem_product.mpr ⟨hx, hy⟩ : (x,y) ∈ S ×ˢ S))
  obtain ⟨w, hw, hwB, hwZ, hxw, hyw⟩ := hpick _ hm x hx y hy
  obtain ⟨p, hpl, hps, hpe⟩ := walk_to_root hx L (fun F hF ↦ hpick F (root_tests_sub_pools hx hF))
    (mem_inter.mp hw).1 hwB hwZ hxw
  obtain ⟨q, hql, hqs, hqe⟩ := walk_to_root hy L (fun F hF ↦ hpick F (root_tests_sub_pools hy hF))
    (mem_inter.mp hw).2 hwB hwZ hyw
  let W := p.reverse.append q
  refine ⟨W.bypass, W.bypass_isPath, W.length_bypass_le_length.trans ?_, ?_, Set.disjoint_left.mpr ?_⟩
  · change (p.reverse.append q).length ≤ 2 * L + 2
    rw [Walk.length_append, Walk.length_reverse]
    omega
  · intro u hu hux huy
    obtain hp | hq := (Walk.mem_support_append_iff _ _).mp (W.support_bypass_subset_support hu)
    · exact hps _ (by simpa using hp) hux
    · exact hqs _ hq huy
  · intro e he
    have he' := W.edges_bypass_subset_edges he
    have hor : e ∈ p.edges ∨ e ∈ q.edges := by simpa [W] using he'
    exact hor.elim (hpe _) (hqe _)

variable (G S d) in
/-- Pools for robust routing in a cut-dense set. A single family works for
*all* reservoirs, endpoints, forbidden vertex sets and forbidden graphs. The
degree bound on `H` need only hold on `S`, counting neighbors in `S`. -/
theorem poolRouter (hdense : CutDense G S d) (hd : 0 < d) (hd1 : d ≤ 1) (hs : 2 ≤ S.card) :
    ∃ Fs : Finset (Finset V), Fs.card ≤ 2 * S.card^2 ∧
      (∀ F ∈ Fs, F ⊆ S ∧ d^2 * (S.card : ℝ) / 4 ≤ F.card) ∧
      (∀ x ∈ S, S.filter (G.Adj x) ∈ Fs) ∧
      ∀ B ⊆ S, ∀ h : ℕ, (∀ F ∈ Fs, h ≤ (F ∩ B).card) →
        ∀ (Z : Finset V) (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ),
          (∀ v ∈ S, degreeOn H S v ≤ D) → Z.card + 2 * D < h →
          ∀ x ∈ S, ∀ y ∈ S, HasPoolPath G H B Z d x y := by
  refine ⟨pools G S d, pools_card hdense hd hs, pools_good hdense hd hd1 hs,
    fun x hx ↦ root_tests_sub_pools hx (seed_test _), ?_⟩
  intro B hB h hhit Z H instH D hdeg hroom x hx y hy
  exact route_of_pick (fun F hF ↦ pick_of_card hB hdeg (hroom.trans_le (hhit F hF))) hx hy

variable (G S d) in
/-- Deterministic routing with no test/hitting assumptions: the entire set
is available as reservoir. Endpoints may lie in `Z`, and may coincide. -/
theorem cutDense_shortPath (hdense : CutDense G S d) (hd : 0 < d) (hd1 : d ≤ 1)
    (hs : 2 ≤ S.card) (Z : Finset V) (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ)
    (hdeg : ∀ v ∈ S, degreeOn H S v ≤ D)
    (hroom : ((Z.card + 2 * D : ℕ) : ℝ) < d^2 * S.card / 4)
    (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) : HasPoolPath G H S Z d x y := by
  obtain ⟨Fs, _, hgood, _, hroute⟩ := poolRouter G S d hdense hd hd1 hs
  apply hroute S Subset.rfl ⌈d^2 * S.card / 4⌉₊ _ Z H D hdeg (Nat.lt_ceil.mpr hroom) x hx y hy
  intro F hF
  rw [inter_eq_left.mpr (hgood F hF).1]
  exact Nat.ceil_le.mpr (hgood F hF).2

end
end EG
