import Submission.BuildTargetsHit

/-! Clear the body at the chosen middles and retain the unduplicated, low
body-degree terminals. Count each possible cause for a band vertex to be missed. -/

namespace EG.TargetsProof

variable {S : VS} {E : ES} {q A : ℝ} {W : Window S E q}

def initial (st : Stage W A) : ES := W.lower ∪ exposed st

def body (st : Stage W A) (Z : VS) : ES := initial st \ Thin.atV (initial st) Z

/-- Lower edges contribute no incidences anywhere in the footprint. -/
lemma initial_degree (st : Stage W A) {x : ℕ} (hx : x ∈ W.T) :
    deg (initial st) x ≤ deg (exposed st) x := by
  apply Finset.card_le_card
  intro e he
  obtain ⟨he, hxe⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨?_, hxe⟩
  exact (Finset.mem_union.mp he).resolve_left fun hl ↦ Finset.disjoint_left.mp W.lower_clear
    (Finset.mem_biUnion.mpr ⟨e, hl, Sym2.mem_toFinset.mpr hxe⟩) hx

lemma body_clear (st : Stage W A) (Z : VS) : Disjoint (verts (body st Z)) Z := by
  apply Finset.disjoint_left.mpr
  intro x hx hz
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hk, hnot⟩ := Finset.mem_sdiff.mp he
  exact hnot (Finset.mem_filter.mpr ⟨hk, x, hz, Sym2.mem_toFinset.mp hxe⟩)

noncomputable def heavy (st : Stage W A) : VS :=
  W.B.filter fun x ↦ ⌈q^260⌉₊ < deg (exposed st) x

noncomputable def terminals (st : Stage W A) (Z : VS) : VS :=
  W.B \ (Z ∪ overlapVerts W.bags ∪ heavy st)

lemma terminal_spec {st : Stage W A} {Z : VS} {x : ℕ} (hx : x ∈ terminals st Z) :
    x ∈ W.B \ (Z ∪ overlapVerts W.bags) ∧ deg (exposed st) x ≤ ⌈q^260⌉₊ := by
  obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hx
  exact ⟨Finset.mem_sdiff.mpr ⟨hb, fun h ↦ hn (Finset.mem_union_left _ h)⟩,
    le_of_not_gt fun h ↦ hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, h⟩))⟩

lemma terminal_bounded {st : Stage W A} {Z : VS} {x : ℕ} (hx : x ∈ terminals st Z) :
    deg (body st Z) x ≤ ⌈q^260⌉₊ := by
  obtain ⟨he, hd⟩ := terminal_spec hx
  exact (deg_mono Finset.sdiff_subset x).trans ((initial_degree st (W.b_sub (Finset.mem_sdiff.mp he).1)).trans hd)

/-- Even the weaker count `|heavy| * q ≤ |T|` suffices for the retirement budget. -/
private lemma heavy_small (st : Stage W A) (hq : 1000 ≤ q) :
    ((heavy st).card : ℝ) * q ≤ W.T.card := by
  have h₁ : 1 ≤ q := (by norm_num : (1 : ℝ) ≤ 1000).trans hq
  have hp := zero_lt_one.trans_le h₁
  have hinc : ((heavy st).card : ℝ)*q^260 ≤ 2*(exposed st).card := calc
    _ = ∑ _x ∈ heavy st, q^260 := by simp
    _ ≤ ∑ x ∈ heavy st, (deg (exposed st) x : ℝ) := Finset.sum_le_sum fun x hx ↦
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_of_lt (Finset.mem_filter.mp hx).2))
    _ ≤ _ := by exact_mod_cast Thin.degree_sum (heavy st) (exposed st)
  have hpow : 4*q^4 ≤ q^260 := calc
    _ ≤ q*q^4 := mul_le_mul_of_nonneg_right ((by norm_num : (4 : ℝ) ≤ 1000).trans hq) (pow_nonneg hp.le _)
    _ = q^5 := (pow_succ' q 4).symm
    _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < 4*q^3)).mp
  calc
    _ = ((heavy st).card : ℝ) * (4*q^4) := by ring
    _ ≤ ((heavy st).card : ℝ) * q^260 := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ ≤ 2 * (exposed st).card := hinc
    _ ≤ _ := by linarith only [exposed_small st h₁]

/-- Overlap, middles, and heavy vertices each cost at most `|T|/q` vertices;
the factor `12*bandC` converts their union to the required quarter of the band. -/
theorem terminal_missed (st : Stage W A) {Z : VS} (hq : 1000 ≤ q) (hqB : 12*bandC ≤ q)
    (bill : (∑ z ∈ Z, weight (exposed st) z) * q^2 ≤ W.T.card) :
    4 * (W.B \ terminals st Z).card ≤ W.B.card := by
  have h₁ : 1 ≤ q := (by norm_num : (1 : ℝ) ≤ 1000).trans hq
  have hp := zero_lt_one.trans_le h₁
  have hw : (Z.card : ℝ) ≤ ∑ z ∈ Z, weight (exposed st) z := by
    rw [weight_sum]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hz : (Z.card : ℝ)*q ≤ W.T.card := (mul_le_mul hw (le_self_pow₀ h₁ (by decide : 2 ≠ 0))
    hp.le ((Nat.cast_nonneg _).trans hw)).trans bill
  have hsub : W.B \ terminals st Z ⊆ Z ∪ overlapVerts W.bags ∪ heavy st := by
    intro x hx
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hx
    exact by_contra fun hh ↦ hn (Finset.mem_sdiff.mpr ⟨hb, hh⟩)
  have hcnt : (W.B \ terminals st Z).card ≤ Z.card + (overlapVerts W.bags).card + (heavy st).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _))
  have hmiss : ((W.B \ terminals st Z).card : ℝ)*q ≤ 3*W.T.card := calc
    _ ≤ ((Z.card : ℝ) + (overlapVerts W.bags).card + (heavy st).card)*q :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) hp.le
    _ ≤ _ := by linarith only [hz, W.overlap_small, heavy_small st hq]
  have htail : 12*(W.T.card : ℝ) ≤ W.B.card*q := calc
    _ ≤ 12*(bandC*W.B.card) := mul_le_mul_of_nonneg_left W.tail (by norm_num)
    _ = W.B.card*(12*bandC) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hqB (Nat.cast_nonneg _)
  have h : 4*((W.B \ terminals st Z).card : ℝ) ≤ W.B.card :=
    (mul_le_mul_iff_left₀ hp).mp (by linarith only [hmiss, htail])
  exact_mod_cast h

private lemma terminal_demand {st : Stage W A} {Z : VS} {x : ℕ} (hx : x ∈ terminals st Z)
    (hq : 1000 ≤ q) : x ∈ demands W := by
  obtain ⟨he, hdeg⟩ := terminal_spec hx
  obtain ⟨hB, hnot⟩ := Finset.mem_sdiff.mp he
  have h₁ : 1 ≤ q := (by norm_num : (1 : ℝ) ≤ 1000).trans hq
  have h₀ := zero_le_one.trans h₁
  have hd := (deg_mono (show W.cross ⊆ exposed st from Finset.subset_union_left) x).trans hdeg
  have hpow : 4*q^260 ≤ q^1000 := calc
    _ ≤ q*q^260 := mul_le_mul_of_nonneg_right ((by norm_num : (4 : ℝ) ≤ 1000).trans hq) (pow_nonneg h₀ _)
    _ = q^261 := (pow_succ' q 260).symm
    _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
  apply Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hB, fun ho ↦ hnot (Finset.mem_union_right _ ho)⟩, ?_⟩
  exact (Nat.cast_le.mpr hd).trans (by
    linarith only [hpow, one_le_pow₀ h₁ (n := 260), Nat.ceil_lt_add_one (pow_nonneg h₀ 260)])

/-- Every hit of a retained terminal lives in its unique bag, even when the
middle itself belongs to several bags. -/
theorem local_neighbors {st : Stage W A} {Z : VS} (hq : 1000 ≤ q)
    (hit : ∀ x ∈ demands W, q^980 ≤ ((Thin.nb st.R x Z).card : ℝ)) :
    ∀ g ∈ W.bags, ∀ x ∈ terminals st Z ∩ g.1,
      q^980 ≤ ((Thin.nb st.R x (Z ∩ g.1)).card : ℝ) := by
  intro g hg x hx
  obtain ⟨hx, hxg⟩ := Finset.mem_inter.mp hx
  have hd := terminal_demand hx hq
  obtain ⟨hxb, ho⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1
  obtain ⟨b, _, _, hu, hstar⟩ := W.div.whole_star (W.b_sub hxb) ho
  obtain rfl := hu g hg hxg
  apply (hit x hd).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro z hz
  obtain ⟨hzZ, hr⟩ := Finset.mem_filter.mp hz
  have hed := hstar s(x,z) (st.subR hr) (Sym2.mem_mk_left ..)
  exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hzZ, Thin.ends (W.div.valid g hg) hed (by simp)⟩, hr⟩

end EG.TargetsProof
