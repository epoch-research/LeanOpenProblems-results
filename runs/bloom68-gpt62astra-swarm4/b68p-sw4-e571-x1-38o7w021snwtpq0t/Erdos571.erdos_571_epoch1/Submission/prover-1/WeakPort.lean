import Submission.PortBase

/-!
# Finite weak ports

Test the dense-subgraph bundle hypothesis on edges directed out of bad anchors.
Sampling a common vertex set lets each such anchor avoid its own forbidden set.
All density estimates are cross-multiplied inequalities of natural numbers.
-/

namespace Erdos571.Port

open Finset SimpleGraph Function

variable {X V : Type*}

/-- A bundle anchored at `v`, with *exactly* the off-anchor footprint `W` and the
port images `Y`. The footprint includes images of other pinned labels, if any. -/
def Block (T : SimpleGraph X) (P : Part X) (G : SimpleGraph V) (s : X → Bool) (c : V → Bool)
    (b y : P.verts) (v : V) (M : ℕ) (W Y : Finset V) : Prop :=
  ∃ g : Bundle T P G s c M, (∀ i, (g.lay i).val b = v) ∧
    (∀ w, w ∈ W ↔ ∃ i x, x ≠ b ∧ (g.lay i).val x = w) ∧
    (∀ w, w ∈ Y ↔ ∃ i, (g.lay i).val y = w)

/-- Enough neighbors remain after discarding the at most `Fmax` forbidden ones. -/
def weakPortD₀ (L Fmax : ℕ) : ℕ := 2 * L * Fmax + 1

/-- Reciprocal density of the sampled test subgraph. -/
def weakPortQ (L Z Fmax : ℕ) : ℕ := Z * (2 * L) * 2 ^ (Fmax + 2)

private abbrev Stem (V : Type*) := Σ _ : V, V

/-- Count the directed stems after removing forbidden leaves. -/
private lemma count_stems (S : Finset V) (U F : V → Finset V) {D L Fmax : ℕ}
    (hD : weakPortD₀ L Fmax ≤ D) (hd : ∀ v ∈ S, D ≤ L * (U v).card)
    (hf : ∀ v ∈ S, (F v).card ≤ Fmax) :
    open Classical in S.card * D ≤ (2 * L) * (S.sigma (fun v ↦ U v \ F v)).card := by
  classical
  rw [card_sigma, mul_sum]
  calc
    S.card * D = ∑ _ ∈ S, D := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro v hv
      have hrem : (U v).card ≤ (U v \ F v).card + (F v).card := by
        have := le_card_sdiff (F v) (U v)
        omega
      have hscaled := Nat.mul_le_mul_left L hrem
      have hforbid := Nat.mul_le_mul_left L (hf v hv)
      unfold weakPortD₀ at hD
      nlinarith only [hd v hv, hD, hscaled, hforbid]

/-- A common sample retains both ends of many stems, while for *each retained stem*
its anchor is the only possibly retained member of its own forbidden set. -/
private lemma sample_stems [Fintype V] (E : Finset (Stem V)) (F : V → Finset V) {Fmax : ℕ}
    (hF : ∀ e ∈ E, (F e.1).card ≤ Fmax) (hclean : ∀ e ∈ E, e.2 ∉ F e.1) :
    ∃ (A : Finset V) (R : Finset (Stem V)), E.card ≤ 2 ^ (Fmax + 2) * R.card ∧
      ∀ e ∈ R, e ∈ E ∧ e.1 ∈ A ∧ e.2 ∈ A ∧ ∀ z ∈ A, z ∈ F e.1 → z = e.1 := by
  classical
  let lo (e : Stem V) : Finset V := {e.1, e.2}
  let forbidden (e : Stem V) := (F e.1).erase e.1
  let r (e : Stem V) (A : Finset V) := A ∈ Icc (lo e) (forbidden e)ᶜ
  let T : Finset (Finset V) := univ
  let k := 2 ^ (Fmax + 2)
  -- Good samples for `e` form a Boolean interval; at most `Fmax + 2` bits are fixed.
  have hgood (e : Stem V) (he : e ∈ E) : T.card ≤ k * (T.bipartiteAbove r e).card := by
    have hsub : lo e ⊆ (forbidden e)ᶜ := by
      intro z hz
      apply mem_compl.mpr
      rcases (mem_insert.mp hz) with hz | hz
      · simp [hz, forbidden]
      · obtain rfl := mem_singleton.mp hz
        exact fun h ↦ hclean e he (mem_of_mem_erase h)
    have hEq : T.bipartiteAbove r e = Icc (lo e) (forbidden e)ᶜ := by
      ext; simp [T, r]
    have hb : (forbidden e).card ≤ Fmax := card_erase_le.trans (hF e he)
    have hl : (lo e).card ≤ 2 := card_le_two
    rw [hEq, card_Icc_finset hsub, card_compl, show T.card = 2 ^ Fintype.card V by simp [T]]
    change 2 ^ Fintype.card V ≤ 2 ^ (Fmax + 2) * 2 ^ _
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  -- Double count incidences of stems with samples, and take a maximizing sample.
  let kept (A : Finset V) := E.bipartiteBelow r A
  obtain ⟨A, _, hmax⟩ := T.exists_max_image (fun B ↦ (kept B).card) univ_nonempty
  have hbound : T.card * E.card ≤ T.card * (k * (kept A).card) := calc
    T.card * E.card = ∑ _ ∈ E, T.card := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ E, k * (T.bipartiteAbove r e).card := sum_le_sum hgood
    _ = k * ∑ B ∈ T, (kept B).card := by
      rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ k * (T.card * (kept A).card) :=
      Nat.mul_le_mul_left k (T.sum_le_card_nsmul _ _ hmax)
    _ = _ := by ring
  refine ⟨A, kept A, Nat.le_of_mul_le_mul_left hbound (card_pos.mpr univ_nonempty), ?_⟩
  intro e he
  obtain ⟨heE, heA⟩ := mem_filter.mp he
  obtain ⟨hl, hu⟩ := mem_Icc.mp (show A ∈ Icc (lo e) (forbidden e)ᶜ from heA)
  refine ⟨heE, hl (by simp [lo]), hl (by simp [lo]), ?_⟩
  intro z hz hzF
  by_contra hn
  exact mem_compl.mp (hu hz) (mem_erase.mpr ⟨hn, hzF⟩)

/-- Forget the directions on retained stems. Since all sources have the same color,
no two of the directed stems become the same unoriented edge. -/
private lemma graph_of_stems [Fintype V] (G : SimpleGraph V) (c : V → Bool) (a : Bool)
    (hc : ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w) (A : Finset V) (R : Finset (Stem V))
    (hr : ∀ e ∈ R, G.Adj e.1 e.2 ∧ c e.1 = a ∧ e.1 ∈ A ∧ e.2 ∈ A) :
    open Classical in ∃ H : SimpleGraph V, H ≤ G ∧ R.card ≤ H.edgeFinset.card ∧
      (∀ ⦃v w⦄, H.Adj v w → v ∈ A) ∧
      ∀ ⦃v w⦄, H.Adj v w → c v = a → (⟨v, w⟩ : Stem V) ∈ R := by
  classical
  let r (v w : V) := (⟨v, w⟩ : Stem V) ∈ R
  let H := fromRel r
  let : DecidableRel H.Adj := fun _ _ ↦ Classical.propDecidable _
  have other {v w} (h : r v w) : c w ≠ a := fun hwa ↦
    hc (hr ⟨v, w⟩ h).1 ((hr ⟨v, w⟩ h).2.1.trans hwa.symm)
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro v w hvw
    rcases ((fromRel_adj r v w).mp hvw).2 with h | h
    · exact (hr ⟨v, w⟩ h).1
    · exact (hr ⟨w, v⟩ h).1.symm
  · apply card_le_card_of_injOn (fun e : Stem V ↦ s(e.1, e.2))
    · intro e he
      exact mem_edgeFinset.mpr ((H.mem_edgeSet).mpr ((fromRel_adj r _ _).mpr
        ⟨(hr e he).1.ne, Or.inl he⟩))
    · rintro ⟨v, w⟩ h₁ ⟨v', w'⟩ h₂ he
      change s(v, w) = s(v', w') at he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (other h₂ (hr ⟨v, w⟩ h₁).2.1).elim
  · intro v w hvw
    rcases ((fromRel_adj r v w).mp hvw).2 with h | h
    · exact (hr ⟨v, w⟩ h).2.2.1
    · exact (hr ⟨w, v⟩ h).2.2.2
  · intro v w hvw hv
    exact ((fromRel_adj r v w).mp hvw).2.resolve_right (fun h ↦ other h hv)

private def BlockIn (T : SimpleGraph X) (P : Part X) (G : SimpleGraph V) (s : X → Bool)
    (c : V → Bool) (b y : P.verts) (v : V) (M : ℕ) (U F : Finset V) : Prop :=
  ∃ W Y : Finset V, Block T P G s c b y v M W Y ∧ Disjoint W F ∧
    W.card ≤ M * P.verts.card ∧ Y ⊆ W ∧ Y ⊆ U ∧ M ≤ Y.card

/-- Package a placed bundle as an oracle answer. Freeness of the port makes its
images distinct, while the whole footprint needs only an upper bound. -/
private lemma make_block {T : SimpleGraph X} {P : Part X} {G : SimpleGraph V}
    {s : X → Bool} {c : V → Bool} {b y : P.verts} {v : V} {M : ℕ} {U F : Finset V}
    (g : Bundle T P G s c M) (hb : b.val ∈ P.roots) (hy : y.val ∉ P.roots)
    (hanchor : ∀ i, (g.lay i).val b = v) (hport : ∀ i, (g.lay i).val y ∈ U)
    (hoff : ∀ i x, x ≠ b → (g.lay i).val x ∉ F) :
    BlockIn T P G s c b y v M U F := by
  classical
  let tags := (univ : Finset (Fin M × P.verts)).filter fun e ↦ e.2 ≠ b
  let W := tags.image fun e ↦ (g.lay e.1).val e.2
  let Y := univ.image fun i ↦ (g.lay i).val y
  have hW (w : V) : w ∈ W ↔ ∃ i x, x ≠ b ∧ (g.lay i).val x = w := by
    constructor
    · intro hw
      obtain ⟨⟨i, x⟩, h, e⟩ := mem_image.mp hw
      exact ⟨i, x, (mem_filter.mp h).2, e⟩
    · rintro ⟨i, x, hx, rfl⟩
      exact mem_image.mpr ⟨(i, x), mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  have hY (w : V) : w ∈ Y ↔ ∃ i, (g.lay i).val y = w := by simp [Y]
  refine ⟨W, Y, ⟨g, hanchor, hW, hY⟩, disjoint_left.mpr ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨i, x, hx, rfl⟩ := (hW w).mp hw
    exact hoff i x hx
  · calc
      W.card ≤ tags.card := card_image_le
      _ ≤ (univ : Finset (Fin M × P.verts)).card := card_filter_le ..
      _ = _ := by simp
  · intro w hw
    obtain ⟨i, rfl⟩ := (hY w).mp hw
    exact (hW _).mpr ⟨i, y, fun h ↦ hy (h ▸ hb), rfl⟩
  · intro w hw
    obtain ⟨i, rfl⟩ := (hY w).mp hw
    exact hport i
  · have hi : Injective (fun i : Fin M ↦ (g.lay i).val y) := fun i j h ↦
      ((g.ker i j y y).mp h).2.resolve_right hy
    simp [Y, card_image_of_injective _ hi]

/-- Every oriented bundle in the test graph contradicts one bad anchor. Here we
use the no-isolates assumption for *all* labels, not just the two port labels. -/
private lemma block_of_test_bundle {T : SimpleGraph X} {P : Part X} {H G : SimpleGraph V}
    {s : X → Bool} {c : V → Bool} {b y : P.verts} {M : ℕ} {A S : Finset V}
    {U F : V → Finset V} (g : Bundle T P H s c M) (hM : 0 < M) (hHG : H ≤ G)
    (hb : b.val ∈ P.roots) (hy : y.val ∉ P.roots) (hby : T.Adj b.val y.val)
    (hni : ∀ x ∈ P.verts, ∃ x' ∈ P.verts, T.Adj x x')
    (hinside : ∀ ⦃v w⦄, H.Adj v w → v ∈ A)
    (hstem : ∀ ⦃v w⦄, H.Adj v w → c v = s b →
      v ∈ S ∧ w ∈ U v ∧ ∀ z ∈ A, z ∈ F v → z = v) :
    ∃ v ∈ S, BlockIn T P G s c b y v M (U v) (F v) := by
  let i₀ : Fin M := ⟨0, hM⟩
  let v := (g.lay i₀).val b
  have hv (i : Fin M) : (g.lay i).val b = v := (g.ker i i₀ b b).mpr ⟨rfl, Or.inr hb⟩
  have hs (i : Fin M) : v ∈ S ∧ (g.lay i).val y ∈ U v ∧ ∀ z ∈ A, z ∈ F v → z = v := by
    rw [← hv i]
    exact hstem ((g.lay i).val.toHom.map_adj (show (Shape P T).Adj b y from hby))
      ((g.lay i).prop b)
  let lift : Bundle T P G s c M := {
    lay := fun i ↦ ⟨(Copy.ofLE H G hHG).comp (g.lay i).val, (g.lay i).prop⟩
    ker := g.ker }
  refine ⟨v, (hs i₀).1, make_block lift hb hy hv (fun i ↦ (hs i).2.1) ?_⟩
  intro i x hxb hw
  obtain ⟨x', hx', he⟩ := hni x x.prop
  have ha : (Shape P T).Adj x ⟨x', hx'⟩ := he
  have hxA := hinside ((g.lay i).val.toHom.map_adj ha)
  have eq : (g.lay i).val x = v := (hs i₀).2.2 _ hxA hw
  exact hxb ((g.lay i).val.injective (eq.trans (hv i).symm))

/-- Finite weak-port lemma. The constants are uniform in the piece, the host, the
orientation, and the witnesses. Outside fewer than `|V| / Z` bad vertices (in
cross-multiplied form), the conclusion is a block oracle in the order used by
`PortRows.exists_grid`. The anchor itself need not avoid `F`. -/
theorem weak_port [Fintype V] [Nonempty V] (T : SimpleGraph X) (P : Part X)
    (G : SimpleGraph V) (s : X → Bool) (c : V → Bool) (b y : P.verts)
    (hb : b.val ∈ P.roots) (hy : y.val ∉ P.roots) (hby : T.Adj b.val y.val)
    (hni : ∀ x ∈ P.verts, ∃ x' ∈ P.verts, T.Adj x x')
    (hc : ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w) {M L Z Fmax D : ℕ}
    (hM : 0 < M) (_hL : 0 < L) (_hZ : 0 < Z) (hD : weakPortD₀ L Fmax ≤ D)
    (hdense : open Classical in ∀ H : SimpleGraph V, H ≤ G →
      Fintype.card V * D ≤ weakPortQ L Z Fmax * H.edgeFinset.card →
      Nonempty (Bundle T P H s c M)) :
    open Classical in ∃ S : Finset V, Z * S.card < Fintype.card V ∧
      ∀ v ∉ S, c v = s b → ∀ X' : Finset V, X' ⊆ G.neighborFinset v →
        D ≤ L * X'.card → ∀ F : Finset V, F.card ≤ Fmax →
          ∃ W Y : Finset V, Block T P G s c b y v M W Y ∧ Disjoint W F ∧
            W.card ≤ M * P.verts.card ∧ Y ⊆ W ∧ Y ⊆ X' ∧ M ≤ Y.card := by
  classical
  let bad (v : V) := ∃ U F : Finset V, U ⊆ G.neighborFinset v ∧ D ≤ L * U.card ∧
    F.card ≤ Fmax ∧ ¬ BlockIn T P G s c b y v M U F
  let S := univ.filter fun v ↦ c v = s b ∧ bad v
  have hS (v : V) (hv : v ∈ S) : c v = s b ∧ bad v := (mem_filter.mp hv).2
  refine ⟨S, ?_, ?_⟩
  · by_contra! hmany
    -- Choose the failures before sampling, with no uniformity assumed of their forbidden sets.
    have witnesses (v : V) : ∃ U F : Finset V, v ∈ S →
        U ⊆ G.neighborFinset v ∧ D ≤ L * U.card ∧ F.card ≤ Fmax ∧
          ¬ BlockIn T P G s c b y v M U F := by
      by_cases hv : v ∈ S
      · obtain ⟨U, F, h⟩ := (hS v hv).2
        exact ⟨U, F, fun _ ↦ h⟩
      · exact ⟨∅, ∅, fun h ↦ (hv h).elim⟩
    choose U F hUF using witnesses
    let E : Finset (Stem V) := S.sigma fun v ↦ U v \ F v
    have hE (e : Stem V) (he : e ∈ E) : e.1 ∈ S ∧ e.2 ∈ U e.1 ∧ e.2 ∉ F e.1 :=
      ⟨(mem_sigma.mp he).1, mem_sdiff.mp (mem_sigma.mp he).2⟩
    have hcount : S.card * D ≤ (2 * L) * E.card := count_stems S U F hD
      (fun v hv ↦ (hUF v hv).2.1) (fun v hv ↦ (hUF v hv).2.2.1)
    obtain ⟨A, R, hsample, hR⟩ := sample_stems E F
      (fun e he ↦ (hUF _ (hE e he).1).2.2.1) (fun e he ↦ (hE e he).2.2)
    have hr (e : Stem V) (he : e ∈ R) :
        G.Adj e.1 e.2 ∧ c e.1 = s b ∧ e.1 ∈ A ∧ e.2 ∈ A := by
      obtain ⟨heE, ha, hw, _⟩ := hR e he
      obtain ⟨hv, hx, _⟩ := hE e heE
      exact ⟨(G.mem_neighborFinset _ _).mp ((hUF _ hv).1 hx), (hS _ hv).1, ha, hw⟩
    obtain ⟨H, hHG, hcard, hinside, horient⟩ := graph_of_stems G c (s b) hc A R hr
    have hdH : Fintype.card V * D ≤ weakPortQ L Z Fmax * H.edgeFinset.card := calc
      Fintype.card V * D ≤ (Z * S.card) * D := Nat.mul_le_mul_right D hmany
      _ = Z * (S.card * D) := Nat.mul_assoc ..
      _ ≤ Z * ((2 * L) * E.card) := Nat.mul_le_mul_left _ hcount
      _ ≤ Z * ((2 * L) * (2 ^ (Fmax + 2) * R.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsample)
      _ = weakPortQ L Z Fmax * R.card := by simp [weakPortQ, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ hcard
    obtain ⟨g⟩ := hdense H hHG hdH
    have hstem ⦃v w⦄ (he : H.Adj v w) (hv : c v = s b) :
        v ∈ S ∧ w ∈ U v ∧ ∀ z ∈ A, z ∈ F v → z = v := by
      obtain ⟨heE, _, _, hf⟩ := hR ⟨v, w⟩ (horient he hv)
      obtain ⟨hbad, hx, _⟩ := hE _ heE
      exact ⟨hbad, hx, hf⟩
    obtain ⟨v, hv, hblock⟩ := block_of_test_bundle g hM hHG hb hy hby hni hinside hstem
    exact (hUF v hv).2.2.2 hblock
  · intro v hv hc' U hU hd F hf
    by_contra hno
    exact hv (mem_filter.mpr ⟨mem_univ _, hc', U, F, hU, hd, hf, hno⟩)

universe u v

/-- Quantifiers with the constants first, allowing any integer forbidden-set bound.
For nonnegative bounds this is `weak_port`; a negative bound admits no forbidden set. -/
theorem exists_weak_port (M L Z : ℕ) (Fmax : ℤ) (hM : 0 < M) (hL : 0 < L) (hZ : 0 < Z) :
    open Classical in ∃ D₀ Q : ℕ, 0 < D₀ ∧ 0 < Q ∧
      ∀ {X : Type u} {V : Type v} [Fintype V] [Nonempty V] (T : SimpleGraph X) (P : Part X)
        (G : SimpleGraph V) (s : X → Bool) (c : V → Bool) (b y : P.verts),
        b.val ∈ P.roots → y.val ∉ P.roots → T.Adj b.val y.val →
        (∀ x ∈ P.verts, ∃ x' ∈ P.verts, T.Adj x x') →
        (∀ ⦃v w⦄, G.Adj v w → c v ≠ c w) → ∀ D : ℕ, D₀ ≤ D →
        (∀ H : SimpleGraph V, H ≤ G → Fintype.card V * D ≤ Q * H.edgeFinset.card →
          Nonempty (Bundle T P H s c M)) →
        ∃ S : Finset V, Z * S.card < Fintype.card V ∧
          ∀ v ∉ S, c v = s b → ∀ X' : Finset V, X' ⊆ G.neighborFinset v →
            D ≤ L * X'.card → ∀ F : Finset V, (F.card : ℤ) ≤ Fmax →
              ∃ W Y : Finset V, Block T P G s c b y v M W Y ∧ Disjoint W F ∧
                W.card ≤ M * P.verts.card ∧ Y ⊆ W ∧ Y ⊆ X' ∧ M ≤ Y.card := by
  refine ⟨weakPortD₀ L Fmax.toNat, weakPortQ L Z Fmax.toNat, ?_, ?_, ?_⟩
  · exact Nat.zero_lt_succ _
  · unfold weakPortQ; positivity
  · intro X V _ _ T P G s c b y hb hy hby hni hc D hD hdense
    obtain ⟨S, hs, hgood⟩ := weak_port T P G s c b y hb hy hby hni hc hM hL hZ hD hdense
    refine ⟨S, hs, ?_⟩
    intro v hv hcv X' hX hd F hf
    exact hgood v hv hcv X' hX hd F (by omega)

end Erdos571.Port
