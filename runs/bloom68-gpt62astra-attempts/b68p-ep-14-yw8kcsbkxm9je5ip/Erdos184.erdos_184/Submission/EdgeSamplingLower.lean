import Submission.EdgeSamplingModel

/-! # Hue-specific lower tails

Within each test, the candidates ask for the hue's label on pairwise disjoint
blocks of at most two edges. Different tests are allowed to inspect the same
edges. In a bank the candidates are the words *already monochromatic* before
any edge labels are drawn.
-/

namespace EG184.Local.EdgeSampling

open MeasureTheory Sampling

noncomputable section

set_option exponentiation.threshold 1024

variable {t : ℕ} [NeZero t] {A S : Finset ℕ} {E : Edges}

private lemma block_iff {P : Edges} (hP : P ⊆ E) (ω : Draw t E) (l : Hue) :
    ω ∈ blockEvent (coords E P) (fun _ => {key t l}) ↔ P ⊆ part ω l := by
  change (∀ e ∈ coords E P, ω e = key t l) ↔ _
  constructor
  · intro h e he
    exact (mem_select ω _ (hP he)).mpr (h ⟨e, hP he⟩ (Finset.mem_subtype.mpr he))
  · intro h e he
    exact (mem_select ω _ e.property).mp (h (Finset.mem_subtype.mp he))

/-- Chernoff bound for a family of small disjoint edge sets. A target `t^d`
needs only `t^(d+3)` original candidates since each succeeds with probability
at least `(3*t)⁻²`. -/
private lemma block_shortfall {ι : Type*} (ht : 72 ≤ t) (T : Finset ι) (V : ι → Edges)
    (hd : (T : Set ι).PairwiseDisjoint V) (hhost : ∀ i ∈ T, V i ⊆ E)
    (hsize : ∀ i ∈ T, (V i).card ≤ 2) (d : ℕ) (hT : t^(d+3) ≤ T.card) (l : Hue) :
    (law t E).real {ω | (T.filter fun i => V i ⊆ part ω l).card < t^d} ≤
      Real.exp (-((t : ℝ)^d)) := by
  classical
  let r := (3*(t : ℝ))⁻¹
  let H (i : ι) : Set (Draw t E) := blockEvent (coords E (V i)) (fun _ => {key t l})
  have ht' : (72 : ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ : (0 : ℝ) < t := by linarith only [ht']
  have hr : r ∈ Set.Icc 0 1 := ⟨by dsimp [r]; positivity,
    inv_le_one_of_one_le₀ (by linarith only [ht'])⟩
  have hd' : (T : Set ι).PairwiseDisjoint (fun i => coords E (V i)) :=
    fun _ hi _ hj hij => coords_disjoint E (hd hi hj hij)
  have hm : 8*(t : ℝ)^d ≤ r^2*T.card := calc
    _ ≤ (t : ℝ)^d * (t / 9 : ℝ) := by
      rw [mul_comm (8:ℝ)]; exact mul_le_mul_of_nonneg_left (by linarith only [ht']) (by positivity)
    _ = r^2 * (t : ℝ)^(d+3) := by rw [pow_add]; dsimp only [r]; field_simp; ring
    _ ≤ r^2*T.card := mul_le_mul_of_nonneg_left (by exact_mod_cast hT) (sq_nonneg r)
  have hcount (ω : Draw t E) : count T H ω = (T.filter fun i => V i ⊆ part ω l).card := by
    unfold count
    exact congrArg Finset.card (Finset.filter_congr fun i hi => block_iff (hhost i hi) ω l)
  have hsub : {ω : Draw t E | (T.filter fun i => V i ⊆ part ω l).card < t^d} ⊆
      {ω | (count T H ω : ℝ) ≤ r^2*T.card/2} := by
    intro ω hω
    have hlt : count T H ω < t^d := (hcount ω).trans_lt hω
    have hlt' : (count T H ω : ℝ) < (t : ℝ)^d := by exact_mod_cast hlt
    change (count T H ω : ℝ) ≤ _
    linarith only [hlt', hm, pow_nonneg ht₀.le d]
  have htail : (law t E).real {ω | (count T H ω : ℝ) ≤ r^2*T.card/2} ≤
      Real.exp (-(r^2*T.card)/8) := prob_bounded_block_count_le_half
    (fun _ : E => labelMeasure t) T hd' (S := fun _ _ => {key t l})
    (fun _ _ _ _ => measurableSet_singleton _) (fun i hi => (coords_card_le ..).trans (hsize i hi))
    hr (fun _ _ _ _ => (key_mass t l).ge)
  exact ((measureReal_mono hsub (measure_ne_top _ _)).trans htail).trans
    (Real.exp_le_exp.mpr (by linarith only [hm]))

def commonBad (A : Finset ℕ) (E : Edges) (col : ℕ → Hue) (x y : ℕ) (l : Hue) : Set (Draw t E) :=
  {ω | ((common A (part ω l) x y).filter fun z => col z = l).card < t^989}

def bankBad (E : Edges) (col : ℕ → Hue) (B : Finset Word) (l : Hue) : Set (Draw t E) :=
  {ω | (B.filter fun w => (∀ z ∈ w, col z = l) ∧ edgeSet w ⊆ part ω l).card < t^1021}

private def fork (x y z : ℕ) : Edges := {s(x,z), s(y,z)}

private lemma fork_disjoint {x y z v : ℕ} (hzx : z ≠ x) (hzy : z ≠ y) (hzv : z ≠ v) :
    Disjoint (fork x y z) (fork x y v) := by
  refine Finset.disjoint_left.mpr fun e he he' => ?_
  have hz : z ∈ e := by
    simp only [fork, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact Sym2.mem_mk_right ..
  simp only [fork, Finset.mem_insert, Finset.mem_singleton] at he'
  rcases he' with rfl | rfl <;> simp [hzx, hzy, hzv] at hz

/-- Every colored common candidate tests the edges to `x` and `y`. Looplessness
keeps a candidate different from both endpoints, hence the blocks are disjoint. -/
theorem common_lower_tail (ht : 72 ≤ t) (hl : Loopless E) {C : Classes t A S E}
    {D : Stocks t A S E C} {col : ℕ → Hue} (hc : ColorsOK C D col) {x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : AdjC t A E x y) (l : Hue) :
    (law t E).real (commonBad A E col x y l) ≤ Real.exp (-((t : ℝ)^989)) := by
  classical
  let T := (common A E x y).filter fun z => col z = l
  have edges {z} (hz : z ∈ T) : s(x,z) ∈ E ∧ s(y,z) ∈ E :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
  have hd : (T : Set ℕ).PairwiseDisjoint (fork x y) := by
    intro z hz v _ hzv
    apply fork_disjoint _ _ hzv
    · rintro rfl; exact hl z (edges hz).1
    · rintro rfl; exact hl z (edges hz).2
  have hhost (z) (hz : z ∈ T) : fork x y z ⊆ E :=
    Finset.insert_subset_iff.mpr ⟨(edges hz).1, Finset.singleton_subset_iff.mpr (edges hz).2⟩
  have hT : t^(989+3) ≤ T.card :=
    (Nat.pow_le_pow_right (by omega) (by decide : 989+3 ≤ 993)).trans (hc.common x hx y hy hxy l)
  have htail := block_shortfall ht T (fork x y) hd hhost (fun _ _ => Finset.card_le_two) 989 hT l
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans htail
  intro ω hω
  change (T.filter fun z => fork x y z ⊆ part ω l).card < t^989
  change ((common A (part ω l) x y).filter fun z => col z = l).card < t^989 at hω
  apply lt_of_le_of_lt _ hω
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzT, hP⟩ := Finset.mem_filter.mp hz
  obtain ⟨hzC, hzl⟩ := Finset.mem_filter.mp hzT
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzC).1,
    hP (Finset.mem_insert_self ..), hP (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩, hzl⟩

private lemma word_edges_le_two {w : Word} (h : w.length ≤ 3) : (edgeSet w).card ≤ 2 := by
  refine (List.toFinset_card_le (wordEdges w)).trans ?_
  rw [wordEdges, Lovasz.edges, List.length_zipWith, List.length_tail]
  omega

/-- In a linked bank, test just the words of the requested vertex hue. Their
edge sets inherit the bank's pairwise disjointness and have size at most two. -/
theorem bank_lower_tail (ht : 72 ≤ t) {C : Classes t A S E} {D : Stocks t A S E C}
    {col : ℕ → Hue} (hc : ColorsOK C D col) {i j : ℕ} (hij : D.link i j) (l : Hue) :
    (law t E).real (bankBad E col (D.bank i j) l) ≤ Real.exp (-((t : ℝ)^1021)) := by
  classical
  let T := (D.bank i j).filter fun w => ∀ z ∈ w, col z = l
  have hB := D.ok hij
  have hsub : T ⊆ D.bank i j := Finset.filter_subset ..
  have hd : (T : Set Word).PairwiseDisjoint edgeSet := fun _ hu _ hv huv =>
    hB.disj (hsub hu) (hsub hv) huv
  have hT : t^(1021+3) ≤ T.card := hc.stock hij l
  have htail := block_shortfall ht T edgeSet hd (fun w hw => (hB.valid w (hsub hw)).2.2.2.1)
    (fun w hw => word_edges_le_two (hB.valid w (hsub hw)).1.2) 1021 hT l
  simpa only [T, bankBad, Finset.filter_filter] using htail

/-- All of the common-neighbor and bank tests pass on this draw. -/
def Rich {C : Classes t A S E} (D : Stocks t A S E C) (col : ℕ → Hue) (ω : Draw t E) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, AdjC t A E x y → ∀ l, ω ∉ commonBad A E col x y l) ∧
  ∀ i j, D.link i j → ∀ l, ω ∉ bankBad E col (D.bank i j) l

private def tests (U : Finset ℕ) (P : ℕ → ℕ → Prop) : Finset ((ℕ × ℕ) × Hue) := by
  classical exact ((U ×ˢ U).filter fun q => P q.1 q.2) ×ˢ Finset.univ

private lemma mem_tests (U : Finset ℕ) (P : ℕ → ℕ → Prop) (q : (ℕ × ℕ) × Hue) :
    q ∈ tests U P ↔ q.1.1 ∈ U ∧ q.1.2 ∈ U ∧ P q.1.1 q.1.2 := by
  simp [tests, and_assoc]

private lemma tests_card (U : Finset ℕ) (P : ℕ → ℕ → Prop) :
    (tests U P).card ≤ U.card^2*3 := by
  classical
  rw [tests, Finset.card_product, Finset.card_univ, Fintype.card_fin, sq, ← Finset.card_product]
  exact Nat.mul_le_mul_right _ (Finset.card_filter_le ..)

private lemma union_const {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Finset ι) (b : ι → Set Ω) (p : ℝ) (h : ∀ i ∈ T, P.real (b i) ≤ p) :
    P.real (⋃ i ∈ T, b i) ≤ T.card*p := by simpa using prob_any_bad_le P T b h
private lemma union_arith (x : ℝ) (hx : 1000 ≤ x) :
    (15*x^2000)*Real.exp (-(x^989)) ≤ 1/5 := by
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  have he : Real.exp (-(x^989)) ≤ 6/x^2967 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    have hh := Real.pow_div_factorial_le_exp (x^989) (by positivity) 3
    norm_num only [Nat.factorial, Nat.reduceMul, Nat.cast_ofNat, ← pow_mul] at hh
    linarith only [hh]
  calc
    _ ≤ (15*x^2000)*(6/x^2967) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = 90/x^967 := by field_simp; ring
    _ ≤ 1/5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hpow : x ≤ x^967 := by simpa only [pow_one] using pow_le_pow_right₀ hx₁ (by decide : 1 ≤ 967)
      linarith only [hpow, hx]

/-- All lower-tail tests together cost at most `1/5` failure probability.
There are at most `3|A|²` common tests and `3*t^4` bank tests, counting hues. -/
theorem prob_not_rich {C : Classes t A S E} {D : Stocks t A S E C} {col : ℕ → Hue}
    (ht : 1000 ≤ t) (hhi : A.card ≤ 2*t^1000) (hl : Loopless E) (hc : ColorsOK C D col) :
    (law t E).real {ω | ¬Rich D col ω} ≤ 1/5 := by
  classical
  let I := tests A (AdjC t A E)
  let J := tests (Finset.range (t^2)) D.link
  let b₁ (q : (ℕ × ℕ) × Hue) := commonBad A E col q.1.1 q.1.2 q.2 (t := t)
  let b₂ (q : (ℕ × ℕ) × Hue) := bankBad E col (D.bank q.1.1 q.1.2) q.2 (t := t)
  let p := Real.exp (-((t : ℝ)^989))
  have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have h₁ (q) (hq : q ∈ I) : (law t E).real (b₁ q) ≤ p := by
    obtain ⟨hx,hy,hxy⟩ := (mem_tests _ _ _).mp hq
    exact common_lower_tail (by omega) hl hc hx hy hxy q.2
  have h₂ (q) (hq : q ∈ J) : (law t E).real (b₂ q) ≤ p :=
    (bank_lower_tail (by omega) hc ((mem_tests _ _ _).mp hq).2.2 q.2).trans
      (Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ ht₁ (by decide : 989 ≤ 1021))))
  have hsize : I.card + J.card ≤ 15*t^2000 := calc
    _ ≤ A.card^2*3 + (t^2)^2*3 := Nat.add_le_add (tests_card ..) (by simpa [J] using tests_card (Finset.range (t^2)) D.link)
    _ ≤ (2*t^1000)^2*3 + (t^1000)^2*3 := by
      have hscale := Nat.pow_le_pow_right (show 0 < t by omega) (by decide : 2 ≤ 1000)
      gcongr
    _ = _ := by ring
  have hsub : {ω | ¬Rich D col ω} ⊆ (⋃ q ∈ I, b₁ q) ∪ ⋃ q ∈ J, b₂ q := by
    intro ω hn
    by_contra hout
    simp only [Set.mem_union, not_or] at hout
    apply hn
    constructor
    · intro x hx y hy hxy l hb
      have hq : ((x,y),l) ∈ I := (mem_tests _ _ _).mpr ⟨hx,hy,hxy⟩
      exact hout.1 (Set.mem_iUnion.mpr ⟨((x,y),l), Set.mem_iUnion.mpr ⟨hq,hb⟩⟩)
    · intro i j hij l hb
      obtain ⟨hi,hj⟩ := D.link_lt hij
      have hq : ((i,j),l) ∈ J := (mem_tests _ _ _).mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj, hij⟩
      exact hout.2 (Set.mem_iUnion.mpr ⟨((i,j),l), Set.mem_iUnion.mpr ⟨hq,hb⟩⟩)
  calc
    _ ≤ (law t E).real ((⋃ q ∈ I, b₁ q) ∪ ⋃ q ∈ J, b₂ q) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (law t E).real (⋃ q ∈ I, b₁ q) + (law t E).real (⋃ q ∈ J, b₂ q) := measureReal_union_le ..
    _ ≤ I.card*p + J.card*p := add_le_add (union_const _ I b₁ p h₁) (union_const _ J b₂ p h₂)
    _ = ((I.card + J.card : ℕ) : ℝ)*p := by rw [Nat.cast_add, add_mul]
    _ ≤ (15*(t : ℝ)^2000)*p := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (Real.exp_nonneg _)
    _ ≤ _ := union_arith _ (by exact_mod_cast ht)

end
end EG184.Local.EdgeSampling
