import FormalConjecturesUtil
/-! # Dense block routing through a small hitting set of vertices

A cut-density hypothesis produces a polynomial-sized family of large sets of
vertices. Every reservoir that meets each of these test sets many times can
support short paths: only the endpoints need be outside the reservoir.
-/
namespace EGRes
open SimpleGraph Finset
open scoped Classical
variable {V : Type*}

/-- The possible predecessors of `z` in a vertex set. -/
noncomputable def pred (G : SimpleGraph V) (s : Finset V) (z : V) : Finset V :=
  s.filter (G.Adj z)

private lemma cut_sum_le (G : SimpleGraph V) (S T : Finset V) :
    (Rel.interedges G.Adj S T).card ≤ ∑ z ∈ T, (pred G S z).card := by
  classical
  let _ := G.symm
  rw [Rel.card_interedges_comm (r := G.Adj) (s := S) (t := T), Rel.interedges_eq_biUnion]
  exact (Finset.card_biUnion_le).trans_eq (by simp [pred])

/-- Vertices newly reachable by taking one step with at least `τ` predecessor options. -/
noncomputable def fresh (G : SimpleGraph V) (B S : Finset V) (τ : ℕ) : Finset V :=
  (B \ S).filter fun z ↦ τ ≤ (pred G S z).card

noncomputable def layers (G : SimpleGraph V) (B : Finset V) (τ : ℕ) (a : V) : ℕ → Finset V
  | 0 => pred G B a
  | i+1 => layers G B τ a i ∪ fresh G B (layers G B τ a i) τ

private lemma layer_mono (G : SimpleGraph V) (B : Finset V) (τ : ℕ) (a : V) :
    Monotone (layers G B τ a) :=
  monotone_nat_of_le_succ fun _ ↦ Finset.subset_union_left

private lemma layer_sub (G : SimpleGraph V) (B : Finset V) (τ : ℕ) (a : V) (i) :
    layers G B τ a i ⊆ B := by
  induction i with
  | zero => exact Finset.filter_subset _ _
  | succ i ih =>
    apply Finset.union_subset ih
    exact (Finset.filter_subset ..).trans Finset.sdiff_subset

/-- The cut density formulation shared with the block decomposition. -/
abbrev Dense (G : SimpleGraph V) (B : Finset V) (k : ℕ) :=
  ∀ S ⊆ B, S.card * (B\S).card ≤ k * (Rel.interedges G.Adj S (B\S)).card

private lemma layer_zero_deg {G : SimpleGraph V} {B : Finset V} {k : ℕ}
    (hG : Dense G B k) (hB : 2 ≤ B.card) {a : V} (ha : a ∈ B) :
    B.card ≤ 2*k*(pred G B a).card := by
  have hsub : {a} ⊆ B := Finset.singleton_subset_iff.mpr ha
  have h := hG {a} hsub
  rw [Finset.card_singleton, one_mul] at h
  have hi : (Rel.interedges G.Adj {a} (B\{a})).card ≤ (pred G B a).card := by
    rw [Rel.interedges_eq_biUnion]
    simp only [Finset.singleton_biUnion, Finset.card_map]
    exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  have hc := h.trans (Nat.mul_le_mul_left k hi)
  have hc' := Finset.card_sdiff_add_card_eq_card hsub
  simp at hc'
  rw [mul_assoc]
  omega

private lemma count_frontier (G : SimpleGraph V) (B S : Finset V) (τ : ℕ) :
    (Rel.interedges G.Adj S (B\S)).card ≤
      S.card * (fresh G B S τ).card + τ * (B\S).card := by
  classical
  let N := fresh G B S τ
  have hsub : N ⊆ B\S := Finset.filter_subset ..
  apply (cut_sum_le ..).trans
  rw [← Finset.sum_sdiff hsub]
  calc
    _ ≤ (((B\S)\N).card * τ) + N.card*S.card := by
      gcongr
      · apply Finset.sum_le_card_nsmul
        intro z hz
        have hn := (Finset.mem_sdiff.mp hz).2
        have hb := (Finset.mem_sdiff.mp hz).1
        simp [N, fresh, hb] at hn
        exact hn.le
      · apply Finset.sum_le_card_nsmul
        exact fun _ _ ↦ Finset.card_filter_le ..
    _ ≤ _ := by
      rw [add_comm, Nat.mul_comm N.card, Nat.mul_comm _ τ]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_card Finset.sdiff_subset)) _

private lemma frontier_progress {G : SimpleGraph V} {B S : Finset V} {τ k : ℕ}
    (hG : Dense G B k) (hS : S ⊆ B) (hτ : 16*k*k*τ ≤ B.card)
    (hB : 0 < B.card) (hk : 0 < k) (hbig : B.card ≤ 2*k*S.card)
    (hsmall : B.card ≤ 4*(B\S).card) :
    B.card ≤ 8*k*(fresh G B S τ).card := by
  let n := B.card
  let a := S.card
  let b := (B\S).card
  let d := (fresh G B S τ).card
  have h : a*b ≤ k*(a*d+τ*b) := (hG S hS).trans (Nat.mul_le_mul_left k (count_frontier ..))
  have h1 : 2*k*τ ≤ a := by
    apply Nat.le_of_mul_le_mul_left (c := 2*k)
    · change _ ≤ 2*k*S.card
      nlinarith [show 0 ≤ k*k*τ from Nat.zero_le _, show 16*k*k*τ ≤ 2*k*S.card from hτ.trans hbig]
    · omega
  have h2 : b ≤ 2*k*d := by
    apply Nat.le_of_mul_le_mul_left (c := a)
    · nlinarith only [h, Nat.mul_le_mul_right b h1]
    · change 0 < S.card; by_contra! hz; simp_all
  exact hsmall.trans (by change 4*b ≤ 8*k*d; nlinarith)

private lemma large_final {G : SimpleGraph V} {B : Finset V} {τ k : ℕ}
    (hG : Dense G B k) (hτ : 16*k*k*τ ≤ B.card) (hB : 2 ≤ B.card) (hk : 0 < k)
    {a : V} (ha : a ∈ B) :
    3*B.card ≤ 4*(layers G B τ a (8*k)).card := by
  let X := layers G B τ a
  have inv (i) : 3*B.card ≤ 4*(X i).card ∨ i*B.card ≤ 8*k*(X i).card := by
    induction i with
    | zero => exact Or.inr (by simp)
    | succ i ih =>
      let S := X i
      have hle : S ⊆ X (i+1) := layer_mono G B τ a (Nat.le_succ i)
      rcases ih with hi | hi
      · exact Or.inl (hi.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hle)))
      · by_cases h0 : 3*B.card ≤ 4*S.card
        · exact Or.inl (h0.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hle)))
        · have hsb := layer_sub G B τ a i
          have hs := Finset.card_sdiff_add_card_eq_card hsb
          have hbig : B.card ≤ 2*k*S.card := by
            apply (layer_zero_deg hG hB ha).trans
            exact Nat.mul_le_mul_left _ (Finset.card_le_card (layer_mono G B τ a (Nat.zero_le i)))
          have hsm : B.card ≤ 4*(B\S).card := by change (B\S).card + S.card = B.card at hs; omega
          have hg := frontier_progress hG hsb hτ (by omega) hk hbig hsm
          have hd : Disjoint S (fresh G B S τ) := Finset.disjoint_left.mpr fun x hx hy ↦
            (Finset.mem_sdiff.mp <| (Finset.mem_filter.mp hy).1).2 hx
          right
          change (i+1)*B.card ≤ 8*k*(S ∪ fresh G B S τ).card
          rw [Finset.card_union_of_disjoint hd, add_mul, Nat.mul_add]
          exact Nat.add_le_add hi (by simpa using hg)
  rcases inv (8*k) with h | h
  · exact h
  · have h' := Nat.le_of_mul_le_mul_left h (by positivity)
    change 3*B.card ≤ 4*(X (8*k)).card
    omega
/-- The predecessor sets and the intersections of terminal frontiers. -/
noncomputable def testFamily (G : SimpleGraph V) (B : Finset V) (τ k : ℕ) :
    Finset (Finset V) :=
  ((((B ×ˢ B) ×ˢ Finset.range (8*k)).image
      (fun v ↦ pred G (layers G B τ v.1.1 v.2) v.1.2)) ∪
    ((B ×ˢ B).image fun v ↦ (layers G B τ v.1 (8*k)) ∩ (layers G B τ v.2 (8*k)))).filter
      (fun t ↦ τ ≤ t.card)

lemma testFamily_size (G : SimpleGraph V) (B : Finset V) (τ k : ℕ) :
    (testFamily G B τ k).card ≤ (8*k+1) * B.card^2 := by
  unfold testFamily
  refine (Finset.card_filter_le ..).trans ((Finset.card_union_le ..).trans (le_trans
    (add_le_add Finset.card_image_le Finset.card_image_le) ?_))
  simp only [Finset.card_product, Finset.card_range]; ring_nf; rfl

lemma testFamily_prop {G : SimpleGraph V} {B s : Finset V} {τ k : ℕ}
    (hs : s ∈ testFamily G B τ k) : s ⊆ B ∧ τ ≤ s.card := by
  obtain ⟨hs,hτ⟩ := Finset.mem_filter.mp hs
  refine ⟨?_, hτ⟩
  rcases Finset.mem_union.mp hs with hs | hs
  · obtain ⟨⟨⟨a,z⟩,i⟩,_,rfl⟩ := Finset.mem_image.mp hs
    exact (Finset.filter_subset _ _).trans (layer_sub ..)
  · obtain ⟨⟨a,z⟩,_,rfl⟩ := Finset.mem_image.mp hs
    exact Finset.inter_subset_left.trans (layer_sub ..)

private lemma pred_mem {G : SimpleGraph V} {B : Finset V} {τ k i : ℕ} {a z : V}
    (ha : a ∈ B) (hz : z ∈ B) (hi : i < 8*k) (ht : τ ≤ (pred G (layers G B τ a i) z).card) :
    pred G (layers G B τ a i) z ∈ testFamily G B τ k := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((a,z),i),?_,rfl⟩), ht⟩
  simp [ha, hz, hi]

private lemma meet_mem {G : SimpleGraph V} {B : Finset V} {τ k : ℕ}
    (hG : Dense G B k) (hτ : 16*k*k*τ ≤ B.card) (hB : 2 ≤ B.card) (hk : 0 < k)
    {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    (layers G B τ a (8*k) ∩ layers G B τ b (8*k)) ∈ testFamily G B τ k := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,b), by simp [ha, hb],rfl⟩),?_⟩
  let A := layers G B τ a (8*k); let C := layers G B τ b (8*k)
  have hA : 3*B.card ≤ 4*A.card := large_final hG hτ hB hk ha
  have hC : 3*B.card ≤ 4*C.card := large_final hG hτ hB hk hb
  have hu : (A∪C).card ≤ B.card :=
    Finset.card_le_card (Finset.union_subset (layer_sub ..) (layer_sub ..))
  have he := Finset.card_union_add_card_inter A C
  have hl : 2*τ ≤ B.card := (Nat.mul_le_mul_right τ (by nlinarith : 2 ≤ 16*k*k)).trans hτ
  change τ ≤ (A ∩ C).card; omega

/-- Edges inside the block with at least one endpoint in its reservoir. -/
def band (G : SimpleGraph V) (B U : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ B ∧ y ∈ B ∧ (x ∈ U ∨ y ∈ U)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

lemma band_le {G : SimpleGraph V} {B U : Finset V} : band G B U ≤ G := fun _ _ h ↦ h.1

/-- If `U` hits each member of the layer family often enough, any two vertices of
`B` are linked by a simple path with internal vertices in `U ∩ B`, avoiding
`F` and the edges of `T`, of length at most `16*k+2`. The graph `T` need not
be a subgraph of `G`. Only its degree inside the block matters. -/
theorem path_using_hits {G T : SimpleGraph V} {B U F : Finset V} {τ k r : ℕ}
    (hG : Dense G B k) (hk : 0 < k) (hB : 2 ≤ B.card) (hτ : 16*k*k*τ ≤ B.card)
    (hU : ∀ s ∈ testFamily G B τ k, F.card + 3*r < (U ∩ s).card)
    (hT : ∀ z ∈ B, (pred T B z).card ≤ r) {a b : V}
    (ha : a ∈ B) (hb : b ∈ B) (haf : a ∉ F) (hbf : b ∉ F) :
    ∃ p : ((band G B U) \ T).Walk a b, p.IsPath ∧ p.length ≤ 16*k+2 ∧
      ∀ z ∈ p.support, z ∉ F ∧ (z = a ∨ z = b ∨ z ∈ U ∩ B) := by
  classical
  let bad := F ∪ pred T B a ∪ pred T B b
  have hbad : bad.card ≤ F.card + 2*r := by
    apply (Finset.card_union_le _ _).trans
    grw [Finset.card_union_le, hT _ ha, hT _ hb]; omega
  have hF : F ⊆ bad := Finset.subset_union_left.trans Finset.subset_union_left
  have hban {c : V} (hc : c = a ∨ c = b) : pred T B c ⊆ bad := by
    rcases hc with rfl | rfl
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    · exact Finset.subset_union_right
  have hbnd {c : V} (hc : c = a ∨ c = b) (hcB : c ∈ B) : ∀ i ≤ 8*k,
      ∀ z ∈ layers G B τ c i, z ∈ U → z ∉ bad →
        ∃ p : ((band G B U) \ T).Walk z c, p.length ≤ i+1 ∧
          ∀ x ∈ p.support, x = c ∨ x ∈ U ∩ B ∧ x ∉ F := by
    intro i
    induction i with
    | zero =>
      rintro _ z hz huz hbadz
      obtain ⟨hzB, hcz⟩ := Finset.mem_filter.mp hz
      have hzt : ¬T.Adj c z := fun h ↦ hbadz (hban hc (Finset.mem_filter.mpr ⟨hzB,h⟩))
      have hz' : ((band G B U) \ T).Adj c z := ⟨⟨hcz,hcB,hzB,Or.inr huz⟩,hzt⟩
      refine ⟨hz'.symm.toWalk, by simp, ?_⟩
      intro x hx
      have : x = z ∨ x = c := by simpa using hx
      rcases this with rfl | rfl
      · exact Or.inr ⟨Finset.mem_inter.mpr ⟨huz,hzB⟩, fun hxF ↦ hbadz (hF hxF)⟩
      · exact Or.inl rfl
    | succ i ih =>
      rintro hi z hz huz hbz
      have hzB := layer_sub G B τ c (i+1) hz
      rcases Finset.mem_union.mp hz with hold | hnew
      · obtain ⟨p, hp, hs⟩ := ih (by omega) z hold huz hbz
        exact ⟨p, by omega, hs⟩
      obtain ⟨_, hτz⟩ := Finset.mem_filter.mp hnew
      have hh := hU _ (pred_mem hcB hzB (by omega) hτz)
      have hsmall : (bad ∪ pred T B z).card < (U ∩ pred G (layers G B τ c i) z).card := by
        have := Finset.card_union_le bad (pred T B z); have := hT z hzB; omega
      obtain ⟨y,hy,hclean⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
      obtain ⟨hyU,hyG⟩ := Finset.mem_inter.mp hy
      obtain ⟨hyl,hzy⟩ := Finset.mem_filter.mp hyG
      have hyB := layer_sub G B τ c i hyl
      have hTzy : ¬T.Adj z y := fun h ↦ hclean
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyB,h⟩))
      have hadj : ((band G B U) \ T).Adj z y := ⟨⟨hzy,hzB,hyB,Or.inl huz⟩, hTzy⟩
      obtain ⟨p,hp,hs⟩ := ih (by omega) y hyl hyU (fun hybad ↦ hclean (Finset.mem_union_left _ hybad))
      refine ⟨p.cons hadj, by simp; omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr ⟨Finset.mem_inter.mpr ⟨huz,hzB⟩, fun hxF ↦ hbz (hF hxF)⟩
      · exact hs _ hx
  let M := layers G B τ a (8*k) ∩ layers G B τ b (8*k)
  have hM := hU M (meet_mem hG hτ hB hk ha hb)
  obtain ⟨w,hw,hwbad⟩ := Finset.exists_mem_notMem_of_card_lt_card (show bad.card < (U ∩ M).card by omega)
  obtain ⟨hwu,hwm⟩ := Finset.mem_inter.mp hw
  obtain ⟨hwa,hwb⟩ := Finset.mem_inter.mp hwm
  obtain ⟨p,hp,sp⟩ := hbnd (Or.inl rfl) ha _ le_rfl w hwa hwu hwbad
  obtain ⟨q,hq,sq⟩ := hbnd (Or.inr rfl) hb _ le_rfl w hwb hwu hwbad
  let walk := p.reverse.append q
  refine ⟨walk.bypass, walk.bypass_isPath, ?_, ?_⟩
  · refine walk.length_bypass_le_length.trans ?_
    simp [walk]; omega
  · intro z hz
    have hz' := walk.support_bypass_subset_support hz
    rcases (Walk.mem_support_append_iff ..).mp hz' with hzp | hzq
    · rw [Walk.support_reverse, List.mem_reverse] at hzp
      rcases sp _ hzp with rfl | ⟨h,hf⟩
      · exact ⟨haf, Or.inl rfl⟩
      · exact ⟨hf, Or.inr (Or.inr h)⟩
    · rcases sq _ hzq with rfl | ⟨h,hf⟩
      · exact ⟨hbf, Or.inr (Or.inl rfl)⟩
      · exact ⟨hf, Or.inr (Or.inr h)⟩
end EGRes
