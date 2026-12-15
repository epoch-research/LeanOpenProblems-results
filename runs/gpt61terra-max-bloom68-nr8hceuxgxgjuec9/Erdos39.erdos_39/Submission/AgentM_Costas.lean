import Submission.AgentF_Differences

/-!
# Finite Costas packing and digit rectangles

All theorems in this file are independent of `Submission.Spec`. The central
finite inequality says that a Costas graph whose values respect one modulus
cannot put too many points in a rectangle. It is a restricted-model
obstruction, not a disproof of Erdős 39.
-/

namespace AgentM

open Finset

/-- Distinct positive-horizontal difference vectors for a graph. -/
def CostasOn (S : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a < b → c < d → b - a = d - c →
    f b + f c = f d + f a → a = c ∧ b = d

/-- Sidonicity of the graph implies uniqueness of its positive-horizontal
oriented differences, including collisions from three-term progressions. -/
theorem costas_of_sidon_graph {S : Finset ℕ} {f : ℕ → ℕ}
    (h : IsSidon ((S.image (fun n => (n, f n)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :
    CostasOn S f := by
  intro a ha b hb c hc d hd hab hcd hx hy
  have hsum : (b, f b) + (c, f c) = (d, f d) + (a, f a) := by
    apply Prod.ext
    · simp only [Prod.fst_add]
      omega
    · simpa using hy
  have ha' : (a, f a) ∈ S.image (fun n => (n, f n)) := Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hb' : (b, f b) ∈ S.image (fun n => (n, f n)) := Finset.mem_image.mpr ⟨b, hb, rfl⟩
  have hc' : (c, f c) ∈ S.image (fun n => (n, f n)) := Finset.mem_image.mpr ⟨c, hc, rfl⟩
  have hd' : (d, f d) ∈ S.image (fun n => (n, f n)) := Finset.mem_image.mpr ⟨d, hd, rfl⟩
  rcases h (b, f b) hb' (d, f d) hd' (c, f c) hc' (a, f a) ha' hsum with he | he
  · exact ⟨(congrArg Prod.fst he.2).symm, congrArg Prod.fst he.1⟩
  · have hh := congrArg Prod.fst he.1
    simp only at hh
    omega

/-- Conversely, uniqueness of positive-horizontal differences is exactly
Sidonicity of the finite graph (the first coordinate is injective). -/
theorem sidon_graph_of_costas {S : Finset ℕ} {f : ℕ → ℕ}
    (h : CostasOn S f) :
    IsSidon ((S.image (fun n => (n, f n)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro p hp q hq r hr s hs hsum
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
  have hx : a + c = b + d := by
    simpa using congrArg Prod.fst hsum
  have hy : f a + f c = f b + f d := by
    simpa using congrArg Prod.snd hsum
  by_cases hab : a = b
  · have hcd : c = d := by omega
    left
    subst b; subst d
    exact ⟨rfl, rfl⟩
  · rcases Nat.lt_or_gt_of_ne hab with hab' | hab'
    · have hdc : d < c := by omega
      have hdiff : b - a = c - d := by omega
      have hdy : f b + f d = f c + f a := by omega
      obtain ⟨had, hbc⟩ := h a ha b hb d hd c hc hab' hdc hdiff hdy
      right
      subst d; subst c
      exact ⟨rfl, rfl⟩
    · have hcd : c < d := by omega
      have hdiff : a - b = d - c := by omega
      have hdy : f a + f c = f d + f b := by omega
      obtain ⟨hbc, had⟩ := h b hb a ha c hc d hd hab' hcd hdiff hdy
      right
      subst c; subst d
      exact ⟨rfl, rfl⟩

/-- If equal-length disjoint secants strictly increase from left to right,
then every difference vector of the graph is unique. A polygonal chain with
strictly increasing edge slopes satisfies this hypothesis. -/
theorem costas_of_increasing_secants (S : Finset ℕ) (f : ℕ → ℕ)
    (hsec : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a < b → b ≤ c → c < d → b - a = d - c →
      f b + f c < f a + f d) : CostasOn S f := by
  intro a ha b hb c hc d hd hab hcd hdiff hy
  by_cases hac : a = c
  · constructor
    · exact hac
    · omega
  · rcases Nat.lt_or_gt_of_ne hac with hac' | hac'
    · have hbd : b < d := by omega
      by_cases hbc : b ≤ c
      · have hh := hsec a ha b hb c hc d hd hab hbc hcd hdiff
        omega
      · have hcb : c < b := by omega
        have hother : c - a = d - b := by omega
        have hh := hsec a ha c hc b hb d hd hac' hcb.le hbd hother
        omega
    · have hdb : d < b := by omega
      by_cases hda : d ≤ a
      · have hh := hsec c hc d hd a ha b hb hcd hda hab hdiff.symm
        omega
      · have had : a < d := by omega
        have hother : a - c = b - d := by omega
        have hh := hsec c hc a ha d hd b hb hac' had.le hdb hother
        omega

/-- Ordered index pairs in the same class. -/
def sameClassPairs (S : Finset ℕ) (g : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (S.product S).filter fun ab => ab.1 < ab.2 ∧ g ab.1 = g ab.2

/-- Global Cauchy--Schwarz capacity for pairs confined to common classes. -/
theorem class_pair_capacity (S U : Finset ℕ) (g : ℕ → ℕ)
    (hg : ∀ a ∈ S, g a ∈ U) :
    S.card ^ 2 ≤ U.card * (S.card + 2 * (sameClassPairs S g).card) := by
  let B : ℕ → Finset ℕ := fun r => S.filter fun x => g x = r
  let T : ℕ → Finset (ℕ × ℕ) := fun r => (B r ×ˢ B r).filter fun p => p.1 < p.2
  have hdisB : (U : Set ℕ).PairwiseDisjoint B := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have hxi' := (Finset.mem_filter.mp hxi).2
    have hxj' := (Finset.mem_filter.mp hxj).2
    exact hij (hxi'.symm.trans hxj')
  have hunionB : U.biUnion B = S := by
    ext x
    simp only [Finset.mem_biUnion, B, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, hx, hxi⟩
      exact hx
    · intro hx
      exact ⟨g x, hg x hx, hx, rfl⟩
  have hdisT : (U : Set ℕ).PairwiseDisjoint T := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hpi : p.1 ∈ B i := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hpj : p.1 ∈ B j := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
    exact (Finset.disjoint_left.mp (hdisB hi hj hij) hpi) hpj
  have hunionT : U.biUnion T = sameClassPairs S g := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hpB, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpB
      obtain ⟨hp1S, hp1g⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hp2S, hp2g⟩ := Finset.mem_filter.mp hp2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1S, hp2S⟩,
        hlt, hp1g.trans hp2g.symm⟩
    · intro hp
      obtain ⟨hpS, hlt, heq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpS
      apply Finset.mem_biUnion.mpr
      refine ⟨g p.1, hg p.1 hp1, ?_⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, rfl⟩,
        Finset.mem_filter.mpr ⟨hp2, heq.symm⟩⟩, hlt⟩
  have hsumB : (∑ i ∈ U, (B i).card) = S.card := by
    rw [← Finset.card_biUnion hdisB, hunionB]
  have hsumT : (∑ i ∈ U, ((B i).card.choose 2)) = (sameClassPairs S g).card := by
    have hc := Finset.card_biUnion hdisT
    rw [hunionT] at hc
    have he : ∀ i, (T i).card = (B i).card.choose 2 := by
      intro i
      exact Finset.card_product_filter_lt
    simpa only [he] using hc.symm
  have hidentity (i : ℕ) : ((B i).card : ℝ) ^ 2 =
      (B i).card + 2 * ((B i).card.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    ring
  have hsum : (∑ i ∈ U, ((B i).card : ℝ) ^ 2) =
      (S.card : ℝ) + 2 * ((sameClassPairs S g).card : ℝ) := by
    calc
      _ = ∑ i ∈ U, (((B i).card : ℝ) + 2 * ((B i).card.choose 2 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hidentity i
      _ = (S.card : ℝ) + 2 * ((sameClassPairs S g).card : ℝ) := by
        have hB : (∑ i ∈ U, ((B i).card : ℝ)) = (S.card : ℝ) := by exact_mod_cast hsumB
        have hT : (∑ i ∈ U, ((B i).card.choose 2 : ℝ)) =
            ((sameClassPairs S g).card : ℝ) := by exact_mod_cast hsumT
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hB, hT]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ))
    (fun i => ((B i).card : ℝ))
  have hc' : (S.card : ℝ) ^ 2 ≤ (U.card : ℝ) *
      ∑ i ∈ U, ((B i).card : ℝ) ^ 2 := by
    simpa [← Nat.cast_sum, hsumB] using hc
  rw [hsum] at hc'
  exact_mod_cast hc'

/-- Encode a signed difference by its magnitude and a sign bit. -/
def signedDifference (a b : ℕ) : ℕ × Bool :=
  if a ≤ b then (b - a, true) else (a - b, false)

/-- Equality of signed-difference codes is exactly equality of differences. -/
lemma signedDifference_eq {a b c d : ℕ}
    (h : signedDifference a b = signedDifference c d) : b + c = d + a := by
  by_cases h1 : a ≤ b <;> by_cases h2 : c ≤ d
  all_goals simp [signedDifference, h1, h2] at h
  all_goals omega

/-- Zero and the positive multiples of `m` at most `H`. -/
def boundedMultiples (m H : ℕ) : Finset ℕ := insert 0 (AgentF.shortMultiples m H)

lemma boundedMultiples_card_le {m H : ℕ} (hm : 0 < m) :
    (boundedMultiples m H).card ≤ H / m + 1 := by
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (AgentF.shortMultiples_card_le m H hm) 1)

lemma boundedMultiples_mem {m H d : ℕ} (hd : d ≤ H) (hdiv : m ∣ d) :
    d ∈ boundedMultiples m H := by
  by_cases hz : d = 0
  · simp [boundedMultiples, hz]
  · have hdpos : 1 ≤ d := by omega
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hdpos, hd⟩, hdiv⟩)

/-- A finite p-adic (or mixed-radix causal) packing inequality.
The hypothesis `hmod` is only imposed on the selected domain `S`.
The displayed count permits zero vertical difference and both signs. -/
theorem congruence_costas_capacity (S : Finset ℕ) (f : ℕ → ℕ)
    (N H m : ℕ) (hm : 0 < m) (hcost : CostasOn S f)
    (hx : ∀ a ∈ S, a ≤ N) (hy : ∀ a ∈ S, f a ≤ H)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, a % m = b % m → f a % m = f b % m) :
    S.card ^ 2 ≤ m * (S.card + 4 * (N / m) * (H / m + 1)) := by
  let P := sameClassPairs S (fun a => a % m)
  let D := AgentF.shortMultiples m N ×ˢ (boundedMultiples m H ×ˢ (Finset.univ : Finset Bool))
  let code : ℕ × ℕ → ℕ × (ℕ × Bool) := fun ab =>
    (ab.2 - ab.1, signedDifference (f ab.1) (f ab.2))
  have hmap : Set.MapsTo code (P : Set (ℕ × ℕ)) D := by
    rintro ⟨a, b⟩ hp
    obtain ⟨habS, hab, hmodx⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp habS
    have hdm : m ∣ b - a := (Nat.modEq_iff_dvd' hab.le).mp hmodx
    have hbd : b - a ≤ N := by have hh := hx b hb; omega
    have hdx : b - a ∈ AgentF.shortMultiples m N :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hbd⟩, hdm⟩
    have hmf : f a % m = f b % m := hmod a ha b hb hmodx
    have hfa := hy a ha
    have hfb := hy b hb
    change (b - a, signedDifference (f a) (f b)) ∈ D
    apply Finset.mem_product.mpr
    refine ⟨hdx, ?_⟩
    by_cases hle : f a ≤ f b
    · simp only [signedDifference, if_pos hle, Finset.mem_product, Finset.mem_univ, and_true]
      apply boundedMultiples_mem (by omega)
      exact (Nat.modEq_iff_dvd' hle).mp hmf
    · have hle' : f b ≤ f a := by omega
      simp only [signedDifference, if_neg hle, Finset.mem_product, Finset.mem_univ, and_true]
      apply boundedMultiples_mem (by omega)
      exact (Nat.modEq_iff_dvd' hle').mp hmf.symm
  have hinj : Set.InjOn code (P : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq heq
    obtain ⟨habS, hab, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hcdS, hcd, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp habS
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcdS
    have hdx : b - a = d - c := congrArg Prod.fst heq
    have hdy : signedDifference (f a) (f b) = signedDifference (f c) (f d) :=
      congrArg Prod.snd heq
    obtain ⟨hac, hbd⟩ := hcost a ha b hb c hc d hd hab hcd hdx (signedDifference_eq hdy)
    exact Prod.ext hac hbd
  have hP : P.card ≤ D.card := Finset.card_le_card_of_injOn code hmap hinj
  have hD : D.card ≤ (N / m) * ((H / m + 1) * 2) := by
    dsimp [D]
    simp only [Finset.card_product]
    exact Nat.mul_le_mul (AgentF.shortMultiples_card_le m N hm)
      (Nat.mul_le_mul_right 2 (boundedMultiples_card_le hm))
  have hP' : P.card ≤ (N / m) * ((H / m + 1) * 2) := hP.trans hD
  have hc := class_pair_capacity S (Finset.range m) (fun a => a % m)
    (by intro a ha; exact Finset.mem_range.mpr (Nat.mod_lt _ hm))
  simp only [Finset.card_range] at hc
  have hbound := Nat.mul_le_mul_left m (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hP') S.card)
  calc
    S.card ^ 2 ≤ m * (S.card + 2 * P.card) := hc
    _ ≤ m * (S.card + 2 * ((N / m) * ((H / m + 1) * 2))) := hbound
    _ = m * (S.card + 4 * (N / m) * (H / m + 1)) := by ring

/-- The division-free coarser version of the congruence packing estimate. -/
theorem congruence_costas_capacity_coarse (S : Finset ℕ) (f : ℕ → ℕ)
    (N H m : ℕ) (hm : 0 < m) (hcost : CostasOn S f)
    (hx : ∀ a ∈ S, a ≤ N) (hy : ∀ a ∈ S, f a ≤ H)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, a % m = b % m → f a % m = f b % m) :
    S.card ^ 2 ≤ m * S.card + 4 * N * (H / m + 1) := by
  calc
    S.card ^ 2 ≤ m * (S.card + 4 * (N / m) * (H / m + 1)) :=
      congruence_costas_capacity S f N H m hm hcost hx hy hmod
    _ = m * S.card + 4 * (m * (N / m)) * (H / m + 1) := by ring
    _ ≤ m * S.card + 4 * N * (H / m + 1) := by
      gcongr
      exact Nat.mul_div_le N m

/-- If a permissible modulus is comparable to the number of selected points,
then their number obeys the cubic packing law `|S|³ ≤ 8 C N H`.
For p-adic compatibility one may take such an `m` to be a power of `p`, with
`C=4p`, whenever the cardinality is sufficiently large. -/
theorem congruence_costas_cubic (S : Finset ℕ) (f : ℕ → ℕ)
    (N H m C : ℕ) (hm : 0 < m) (hcost : CostasOn S f)
    (hx : ∀ a ∈ S, a ≤ N) (hy : ∀ a ∈ S, f a ≤ H)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, a % m = b % m → f a % m = f b % m)
    (hsmall : 4 * m ≤ S.card) (hnear : S.card ≤ C * m)
    (hlarge : 16 * N ≤ S.card ^ 2) :
    S.card ^ 3 ≤ 8 * C * N * H := by
  let M := S.card
  have hbase : M ^ 2 ≤ m * M + 4 * N * (H / m + 1) :=
    congruence_costas_capacity_coarse S f N H m hm hcost hx hy hmod
  have hmul := Nat.mul_le_mul_left m hbase
  have hdiv : m * (H / m) ≤ H := Nat.mul_div_le H m
  have hdiv' := Nat.mul_le_mul_left (4 * N) hdiv
  have hmM := Nat.mul_le_mul_left (m * M) hsmall
  have hmN := Nat.mul_le_mul_left m hlarge
  have hcentral : m * M ^ 2 ≤ 8 * N * H := by
    dsimp [M] at hbase hmul hmM hmN ⊢
    nlinarith
  have hnear' := Nat.mul_le_mul_right (M ^ 2) hnear
  calc
    S.card ^ 3 = M * M ^ 2 := by dsimp [M]; ring
    _ ≤ (C * m) * M ^ 2 := hnear'
    _ = C * (m * M ^ 2) := by ring
    _ ≤ C * (8 * N * H) := Nat.mul_le_mul_left C hcentral
    _ = 8 * C * N * H := by ring

/-- A power of any base `p ≥ 2` lies within a factor `p` of `M/4`. -/
lemma exists_comparable_power {p M : ℕ} (hp : 2 ≤ p) (hM : 4 ≤ M) :
    ∃ t, 4 * p ^ t ≤ M ∧ M ≤ (4 * p) * p ^ t := by
  have hex : ∃ j : ℕ, M < 4 * p ^ j := by
    refine ⟨M, ?_⟩
    have hh := Nat.lt_pow_self (by omega : 1 < p) (n := M)
    nlinarith
  let j := Nat.find hex
  have hj : M < 4 * p ^ j := Nat.find_spec hex
  have hjpos : 0 < j := by
    by_contra hh
    have h0 : j = 0 := by omega
    rw [h0] at hj
    norm_num at hj
    omega
  let t := j - 1
  have htj : t + 1 = j := by dsimp [t]; omega
  have htlt : t < j := by dsimp [t]; omega
  have htmin := Nat.find_min hex htlt
  have hlo : 4 * p ^ t ≤ M := by omega
  have hhi : M ≤ (4 * p) * p ^ t := by
    rw [← htj, pow_succ] at hj
    nlinarith
  exact ⟨t, hlo, hhi⟩

/-- A Costas graph compatible with every `p`-power has at most cubic-root
size in any rectangle, apart from the harmless `O(sqrt N)` case. -/
theorem power_compatible_costas_cubic (S : Finset ℕ) (f : ℕ → ℕ)
    (N H p : ℕ) (hp : 2 ≤ p) (hcost : CostasOn S f)
    (hx : ∀ a ∈ S, a ≤ N) (hy : ∀ a ∈ S, f a ≤ H)
    (hmod : ∀ t, ∀ a ∈ S, ∀ b ∈ S,
      a % (p ^ t) = b % (p ^ t) → f a % (p ^ t) = f b % (p ^ t))
    (hcard : 4 ≤ S.card) (hlarge : 16 * N ≤ S.card ^ 2) :
    S.card ^ 3 ≤ 32 * p * N * H := by
  obtain ⟨t, hsmall, hnear⟩ := exists_comparable_power hp hcard
  have hm : 0 < p ^ t := Nat.pow_pos (by omega)
  have hc := congruence_costas_cubic S f N H (p ^ t) (4 * p) hm hcost hx hy
    (hmod t) hsmall hnear hlarge
  nlinarith

/-- Four points from two independent digital coordinates are a parallelogram,
regardless of what the two local functions are. -/
def independentDigitPoints (q r : ℕ) (u v : ℕ → ℕ) : Set (ℕ × ℕ) :=
  Set.range (fun ij : ℕ × ℕ => (ij.1 + q * ij.2, u ij.1 + r * v ij.2))

theorem independent_digits_not_sidon {q r : ℕ} (hq : 2 ≤ q) (u v : ℕ → ℕ) :
    ¬ IsSidon (independentDigitPoints q r u v) := by
  intro h
  let P : ℕ → ℕ → ℕ × ℕ := fun i j => (i + q * j, u i + r * v j)
  have hmem (i j : ℕ) : P i j ∈ independentDigitPoints q r u v := ⟨(i,j), rfl⟩
  have hsum : P 0 0 + P 1 1 = P 1 0 + P 0 1 := by
    apply Prod.ext
    · simp [P]
    · simp only [P, Prod.snd_add]
      ring
  rcases h (P 0 0) (hmem 0 0) (P 1 0) (hmem 1 0)
      (P 1 1) (hmem 1 1) (P 0 1) (hmem 0 1) hsum with he | he
  · have h01 := congrArg Prod.fst he.1
    simp [P] at h01
  · have h01 := congrArg Prod.fst he.1
    simp [P] at h01
    omega

/-- One guarded mixed-radix position: equality of total sums reflects the
low and high component sums. Iterating this gives the interleaving argument. -/
theorem guarded_place_sum_reflects {b x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℕ}
    (hb : 0 < b) (hleft : x₁ + x₂ < b) (hright : x₃ + x₄ < b)
    (hs : (x₁ + b * y₁) + (x₂ + b * y₂) =
      (x₃ + b * y₃) + (x₄ + b * y₄)) :
    x₁ + x₂ = x₃ + x₄ ∧ y₁ + y₂ = y₃ + y₄ := by
  have hdecompL : (x₁ + b * y₁) + (x₂ + b * y₂) =
      (x₁ + x₂) + b * (y₁ + y₂) := by ring
  have hdecompR : (x₃ + b * y₃) + (x₄ + b * y₄) =
      (x₃ + x₄) + b * (y₃ + y₄) := by ring
  rw [hdecompL, hdecompR] at hs
  have hlow : x₁ + x₂ = x₃ + x₄ := by
    have hh := congrArg (fun z : ℕ => z % b) hs
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hleft,
      Nat.mod_eq_of_lt hright] using hh
  have hmul : b * (y₁ + y₂) = b * (y₃ + y₄) := by omega
  exact ⟨hlow, Nat.eq_of_mul_eq_mul_left hb hmul⟩

/-- A finite-support, variable-radix guarded digit word, low digit first. -/
def guardPack : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ
  | 0, _, _ => 0
  | n + 1, q, d => d 0 + (2 * q 0) *
      guardPack n (fun i => q (i + 1)) (fun i => d (i + 1))

/-- Equality of packed two-sums reflects the sum of the two digits at every
place, for arbitrary changing radices. There is no hidden infinite carry. -/
theorem guardPack_sum_reflects (n : ℕ) (q d₁ d₂ d₃ d₄ : ℕ → ℕ)
    (hq : ∀ i < n, 0 < q i)
    (h₁ : ∀ i < n, d₁ i < q i) (h₂ : ∀ i < n, d₂ i < q i)
    (h₃ : ∀ i < n, d₃ i < q i) (h₄ : ∀ i < n, d₄ i < q i)
    (hs : guardPack n q d₁ + guardPack n q d₂ = guardPack n q d₃ + guardPack n q d₄) :
    ∀ i < n, d₁ i + d₂ i = d₃ i + d₄ i := by
  induction n generalizing q d₁ d₂ d₃ d₄ with
  | zero => simp
  | succ n ih =>
    have hq0 := hq 0 (by omega)
    have h10 := h₁ 0 (by omega)
    have h20 := h₂ 0 (by omega)
    have h30 := h₃ 0 (by omega)
    have h40 := h₄ 0 (by omega)
    have hb : 0 < 2 * q 0 := by omega
    have hL : d₁ 0 + d₂ 0 < 2 * q 0 := by omega
    have hR : d₃ 0 + d₄ 0 < 2 * q 0 := by omega
    have hp := guarded_place_sum_reflects hb hL hR (by simpa [guardPack] using hs)
    have ht := ih (fun i => q (i + 1)) (fun i => d₁ (i + 1))
      (fun i => d₂ (i + 1)) (fun i => d₃ (i + 1)) (fun i => d₄ (i + 1))
      (by intro i hi; exact hq (i + 1) (by omega))
      (by intro i hi; exact h₁ (i + 1) (by omega))
      (by intro i hi; exact h₂ (i + 1) (by omega))
      (by intro i hi; exact h₃ (i + 1) (by omega))
      (by intro i hi; exact h₄ (i + 1) (by omega)) hp.2
    intro i hi
    cases i with
    | zero => exact hp.1
    | succ i => simpa using ht i (by omega)

/-- Reflected digit sums also reflect any (not necessarily radix) weighted
sum. In particular the same finite lemma applies in both directions of the
digit interleaving/de-interleaving reduction. -/
theorem guardPack_reflects_weighted_sum (n : ℕ) (q d₁ d₂ d₃ d₄ w : ℕ → ℕ)
    (hq : ∀ i < n, 0 < q i)
    (h₁ : ∀ i < n, d₁ i < q i) (h₂ : ∀ i < n, d₂ i < q i)
    (h₃ : ∀ i < n, d₃ i < q i) (h₄ : ∀ i < n, d₄ i < q i)
    (hs : guardPack n q d₁ + guardPack n q d₂ = guardPack n q d₃ + guardPack n q d₄) :
    (∑ i ∈ Finset.range n, w i * d₁ i) + (∑ i ∈ Finset.range n, w i * d₂ i) =
      (∑ i ∈ Finset.range n, w i * d₃ i) + (∑ i ∈ Finset.range n, w i * d₄ i) := by
  have hd := guardPack_sum_reflects n q d₁ d₂ d₃ d₄ hq h₁ h₂ h₃ h₄ hs
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := hd i (Finset.mem_range.mp hi)
  nlinarith

/-- Encode a bounded planar point by a two-digit no-carry code. -/
def boxCode (H : ℕ) (p : ℕ × ℕ) : ℕ := (2 * H + 1) * p.1 + p.2

lemma boxCode_mod {H : ℕ} {p : ℕ × ℕ} (hp : p.2 ≤ H) :
    boxCode H p % (2 * H + 1) = p.2 := by
  have hlt : p.2 < 2 * H + 1 := by omega
  simp [boxCode, Nat.add_mod, Nat.mod_eq_of_lt hlt]

lemma boxCode_div {H : ℕ} {p : ℕ × ℕ} (hp : p.2 ≤ H) :
    boxCode H p / (2 * H + 1) = p.1 := by
  have hlt : p.2 < 2 * H + 1 := by omega
  rw [boxCode, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, Nat.add_zero]

lemma boxCode_injOn (P : Finset (ℕ × ℕ)) (H : ℕ)
    (hH : ∀ p ∈ P, p.2 ≤ H) : Set.InjOn (boxCode H) (P : Set (ℕ × ℕ)) := by
  intro p hp q hq heq
  have h1 := congrArg (fun z : ℕ => z / (2 * H + 1)) heq
  have h2 := congrArg (fun z : ℕ => z % (2 * H + 1)) heq
  have hx : p.1 = q.1 := by simpa [boxCode_div (hH p hp), boxCode_div (hH q hq)] using h1
  have hy : p.2 = q.2 := by simpa [boxCode_mod (hH p hp), boxCode_mod (hH q hq)] using h2
  exact Prod.ext hx hy

lemma boxCode_sum_mod {H : ℕ} {p q : ℕ × ℕ} (hp : p.2 ≤ H) (hq : q.2 ≤ H) :
    (boxCode H p + boxCode H q) % (2 * H + 1) = p.2 + q.2 := by
  have hlt : p.2 + q.2 < 2 * H + 1 := by omega
  have he : boxCode H p + boxCode H q =
      (p.2 + q.2) + (2 * H + 1) * (p.1 + q.1) := by simp [boxCode]; ring
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- No-carry encoding preserves Sidonicity of any bounded planar set. -/
theorem boxCode_sidon {P : Finset (ℕ × ℕ)} {H : ℕ}
    (hH : ∀ p ∈ P, p.2 ≤ H) (hSid : IsSidon (P : Set (ℕ × ℕ))) :
    IsSidon ((P.image (boxCode H) : Finset ℕ) : Set ℕ) := by
  intro a ha b hb c hc d hd hsum
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
  have hy : p.2 + r.2 = q.2 + s.2 := by
    have hh := congrArg (fun z : ℕ => z % (2 * H + 1)) hsum
    simpa only [boxCode_sum_mod (hH p hp) (hH r hr),
      boxCode_sum_mod (hH q hq) (hH s hs)] using hh
  have hL : boxCode H p + boxCode H r =
      (p.2 + r.2) + (2 * H + 1) * (p.1 + r.1) := by simp [boxCode]; ring
  have hR : boxCode H q + boxCode H s =
      (q.2 + s.2) + (2 * H + 1) * (q.1 + s.1) := by simp [boxCode]; ring
  rw [hL, hR] at hsum
  have hmul : (2 * H + 1) * (p.1 + r.1) = (2 * H + 1) * (q.1 + s.1) := by omega
  have hx : p.1 + r.1 = q.1 + s.1 := Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hv : p + r = q + s := Prod.ext hx hy
  rcases hSid p hp q hq r hr s hs hv with ⟨hpq, hrs⟩ | ⟨hps, hrq⟩
  · exact Or.inl ⟨congrArg (boxCode H) hpq, congrArg (boxCode H) hrs⟩
  · exact Or.inr ⟨congrArg (boxCode H) hps, congrArg (boxCode H) hrq⟩

/-- Every dense planar Sidon set has many occupied columns. The bound uses
only vertical differences and allows an arbitrary number of points per column. -/
theorem sidon_planar_projection_capacity (P : Finset (ℕ × ℕ)) (H : ℕ)
    (hH : ∀ p ∈ P, p.2 ≤ H) (hSid : IsSidon (P : Set (ℕ × ℕ))) :
    P.card ^ 2 ≤ (P.image Prod.fst).card * (P.card + 2 * H) := by
  let K := 2 * H + 1
  let S := P.image (boxCode H)
  let U := P.image Prod.fst
  let B : ℕ → Finset ℕ := fun i => S.filter fun a => a / K = i
  have hK : 0 < K := by dsimp [K]; omega
  have hS : S.card = P.card := Finset.card_image_of_injOn (boxCode_injOn P H hH)
  have hsidS : IsSidon (S : Set ℕ) := boxCode_sidon hH hSid
  have hunion : U.biUnion B = S := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi, ha⟩ := Finset.mem_biUnion.mp ha
      exact (Finset.mem_filter.mp ha).1
    · intro ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      have hdiv : boxCode H p / K = p.1 := boxCode_div (hH p hp)
      apply Finset.mem_biUnion.mpr
      refine ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, hdiv⟩
  have hdis : (U : Set ℕ).PairwiseDisjoint B := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hia := (Finset.mem_filter.mp ha).2
    have hja := (Finset.mem_filter.mp hb).2
    exact hij (hia.symm.trans hja)
  have hrem : ∀ a ∈ S, a % K ≤ H := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    simpa [K, boxCode_mod (hH p hp)] using hH p hp
  have hD : ∀ i ∈ U, ∀ a ∈ B i, ∀ b ∈ B i, a < b → b - a ∈ Finset.Icc 1 H := by
    intro i hi a ha b hb hab
    obtain ⟨haS, hai⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbS, hbi⟩ := Finset.mem_filter.mp hb
    have har := hrem a haS
    have hbr := hrem b hbS
    have haeq := Nat.mod_add_div a K
    have hbeq := Nat.mod_add_div b K
    have hq : a / K = b / K := hai.trans hbi.symm
    rw [hq] at haeq
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsidU : IsSidon ((U.biUnion B : Finset ℕ) : Set ℕ) := by simpa [hunion] using hsidS
  have hc := AgentF.common_difference_capacity U B (Finset.Icc 1 H) hdis hsidU hD
  have hsum : (∑ i ∈ U, (B i).card) = P.card := by
    rw [← Finset.card_biUnion hdis, hunion, hS]
  rw [hsum] at hc
  simpa [U, Nat.card_Icc] using hc

/-- Exchanging the coordinates of a finite planar Sidon set preserves Sidonicity. -/
theorem swap_sidon {P : Finset (ℕ × ℕ)} (h : IsSidon (P : Set (ℕ × ℕ))) :
    IsSidon ((P.image Prod.swap : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro a ha b hb c hc d hd hsum
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
  have hsrc : p + r = q + s := by
    have hh := congrArg Prod.swap hsum
    simpa [← Prod.swap_add] using hh
  rcases h p hp q hq r hr s hs hsrc with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl ⟨congrArg Prod.swap h1, congrArg Prod.swap h2⟩
  · exact Or.inr ⟨congrArg Prod.swap h1, congrArg Prod.swap h2⟩

/-- If `C` rows and `C` columns cover a Sidon set in a square of side `T`,
then `|P|² ≤ 4C(|P|+2T)`. In particular this applies to the endpoints
of any maximal matching. -/
theorem sidon_planar_vertex_cover_capacity (P : Finset (ℕ × ℕ)) (U V : Finset ℕ)
    (T C : ℕ) (hU : U.card ≤ C) (hV : V.card ≤ C)
    (hbox : ∀ p ∈ P, p.1 ≤ T ∧ p.2 ≤ T)
    (hcover : ∀ p ∈ P, p.1 ∈ U ∨ p.2 ∈ V)
    (hSid : IsSidon (P : Set (ℕ × ℕ))) :
    P.card ^ 2 ≤ 4 * C * (P.card + 2 * T) := by
  let A := P.filter fun p => p.1 ∈ U
  let B := P.filter fun p => p.1 ∉ U
  let BS := B.image Prod.swap
  have hAinc : A ⊆ P := Finset.filter_subset _ _
  have hBinc : B ⊆ P := Finset.filter_subset _ _
  have hAcard : A.card ≤ P.card := Finset.card_le_card hAinc
  have hBcard : B.card ≤ P.card := Finset.card_le_card hBinc
  have hsum : A.card + B.card = P.card := Finset.card_filter_add_card_filter_not _
  have hAproj : (A.image Prod.fst).card ≤ C := by
    apply (Finset.card_le_card ?_).trans hU
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hp).2
  have hASid : IsSidon (A : Set (ℕ × ℕ)) := Set.IsSidon.subset hSid hAinc
  have hAbound : ∀ p ∈ A, p.2 ≤ T := by
    intro p hp
    exact (hbox p (hAinc hp)).2
  have hAcap := sidon_planar_projection_capacity A T hAbound hASid
  have hA' : A.card ^ 2 ≤ C * (P.card + 2 * T) := by
    calc
      _ ≤ (A.image Prod.fst).card * (A.card + 2 * T) := hAcap
      _ ≤ C * (P.card + 2 * T) := Nat.mul_le_mul hAproj (by omega)
  have hBSid : IsSidon (B : Set (ℕ × ℕ)) := Set.IsSidon.subset hSid hBinc
  have hBSSid : IsSidon (BS : Set (ℕ × ℕ)) := swap_sidon hBSid
  have hBScard : BS.card = B.card := Finset.card_image_of_injective B Prod.swap_injective
  have hBSproj : (BS.image Prod.fst).card ≤ C := by
    apply (Finset.card_le_card ?_).trans hV
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hqP : q ∈ P := hBinc hq
    have hqnot : q.1 ∉ U := (Finset.mem_filter.mp hq).2
    have hqV : q.2 ∈ V := (hcover q hqP).resolve_left hqnot
    exact hqV
  have hBSbound : ∀ p ∈ BS, p.2 ≤ T := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact (hbox q (hBinc hq)).1
  have hBScap := sidon_planar_projection_capacity BS T hBSbound hBSSid
  have hB' : B.card ^ 2 ≤ C * (P.card + 2 * T) := by
    calc
      _ = BS.card ^ 2 := by rw [hBScard]
      _ ≤ (BS.image Prod.fst).card * (BS.card + 2 * T) := hBScap
      _ ≤ C * (P.card + 2 * T) := Nat.mul_le_mul hBSproj (by rw [hBScard]; omega)
  have haR : (A.card : ℝ) ^ 2 ≤ (C : ℝ) * ((P.card : ℝ) + 2 * T) := by exact_mod_cast hA'
  have hbR : (B.card : ℝ) ^ 2 ≤ (C : ℝ) * ((P.card : ℝ) + 2 * T) := by exact_mod_cast hB'
  have hsR : (A.card : ℝ) + B.card = P.card := by exact_mod_cast hsum
  have hres : (P.card : ℝ) ^ 2 ≤ 4 * C * ((P.card : ℝ) + 2 * T) := by
    nlinarith [sq_nonneg ((A.card : ℝ) - B.card)]
  exact_mod_cast hres

/-- A shear is an additive injection, and ensures the vertical coordinate
never exceeds the horizontal coordinate. -/
def shear (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + p.2, p.2)

lemma shear_injective : Function.Injective shear := by
  intro p q heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  dsimp [shear] at h1 h2
  exact Prod.ext (by omega) h2

lemma shear_height_le (p : ℕ × ℕ) : (shear p).2 ≤ (shear p).1 := by
  simp [shear]

lemma shear_sidon {P : Set (ℕ × ℕ)} (hSid : IsSidon P) :
    IsSidon (shear '' P) := by
  intro a ha b hb c hc d hd hsum
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := hb
  obtain ⟨r, hr, rfl⟩ := hc
  obtain ⟨s, hs, rfl⟩ := hd
  have h1 := congrArg Prod.fst hsum
  have h2 := congrArg Prod.snd hsum
  dsimp [shear] at h1 h2
  have hsrc : p + r = q + s := Prod.ext (by simp only [Prod.fst_add]; omega)
    (by simpa using h2)
  rcases hSid p hp q hq r hr s hs hsrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨congrArg shear h1, congrArg shear h2⟩
  · exact Or.inr ⟨congrArg shear h1, congrArg shear h2⟩

/-- Arbitrarily large moduli cannot hide a nonzero fixed integer difference. -/
lemma eq_of_arbitrarily_large_moduli {a b : ℕ}
    (h : ∀ M, ∃ p, M < p ∧ a % p = b % p) : a = b := by
  obtain ⟨p, hp, he⟩ := h (max a b)
  have ha : a < p := (le_max_left a b).trans_lt hp
  have hb : b < p := (le_max_right a b).trans_lt hp
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using he

/-- Stabilized prefixes of modular geometric (Welch) sequences have an
integer geometric recurrence. Moduli and generators may vary with the
horizon; they need not be prime for this necessary condition. -/
theorem welch_coherent_recurrence (f : ℕ → ℕ)
    (h : ∀ n M, ∃ p g a : ℕ, M < p ∧
      f 0 % p = a % p ∧ f 1 % p = (a * g) % p ∧
      f n % p = (a * g ^ n) % p ∧
      f (n + 1) % p = (a * g ^ (n + 1)) % p) :
    ∀ n, f 0 * f (n + 1) = f 1 * f n := by
  intro n
  apply eq_of_arbitrarily_large_moduli
  intro M
  obtain ⟨p, g, a, hp, h0, h1, hn, hn1⟩ := h n M
  refine ⟨p, hp, ?_⟩
  calc
    (f 0 * f (n + 1)) % p = ((f 0 % p) * (f (n + 1) % p)) % p := Nat.mul_mod _ _ _
    _ = ((a % p) * ((a * g ^ (n + 1)) % p)) % p := by rw [h0, hn1]
    _ = (a * (a * g ^ (n + 1))) % p := (Nat.mul_mod _ _ _).symm
    _ = ((a * g) * (a * g ^ n)) % p := by
      rw [pow_succ]
      congr 1
      ring
    _ = (((a * g) % p) * ((a * g ^ n) % p)) % p := Nat.mul_mod _ _ _
    _ = ((f 1 % p) * (f n % p)) % p := by rw [h1, hn]
    _ = (f 1 * f n) % p := (Nat.mul_mod _ _ _).symm

/-- Two translated finite Welch blocks with different moduli can already
repeat a displacement. Their horizontal intervals are separated here. -/
theorem translated_welch_blocks_collide (x y X Y : ℕ) (hsep : x + 4 ≤ X) :
    ¬ IsSidon ({(x + 2, y + 4), (x + 3, y + 3),
      (X + 1, Y + 3), (X + 2, Y + 2)} : Set (ℕ × ℕ)) := by
  intro h
  let a : ℕ × ℕ := (x + 2, y + 4)
  let b : ℕ × ℕ := (x + 3, y + 3)
  let c : ℕ × ℕ := (X + 1, Y + 3)
  let d : ℕ × ℕ := (X + 2, Y + 2)
  have ha : a ∈ ({(x + 2, y + 4), (x + 3, y + 3),
      (X + 1, Y + 3), (X + 2, Y + 2)} : Set (ℕ × ℕ)) := by simp [a]
  have hb : b ∈ ({(x + 2, y + 4), (x + 3, y + 3),
      (X + 1, Y + 3), (X + 2, Y + 2)} : Set (ℕ × ℕ)) := by simp [b]
  have hc : c ∈ ({(x + 2, y + 4), (x + 3, y + 3),
      (X + 1, Y + 3), (X + 2, Y + 2)} : Set (ℕ × ℕ)) := by simp [c]
  have hd : d ∈ ({(x + 2, y + 4), (x + 3, y + 3),
      (X + 1, Y + 3), (X + 2, Y + 2)} : Set (ℕ × ℕ)) := by simp [d]
  have hsum : b + c = d + a := by
    apply Prod.ext <;> simp [a,b,c,d] <;> omega
  rcases h b hb d hd c hc a ha hsum with he | he
  · have hh := congrArg Prod.fst he.1
    simp [b,d] at hh
    omega
  · have hh := congrArg Prod.fst he.1
    simp [a,b] at hh

/-- Finite graceful does not imply Costas: Walecki's order-five path. -/
theorem graceful_not_costas :
    let f : ℕ → ℕ := fun n =>
      if n = 0 then 0 else if n = 1 then 4 else if n = 2 then 1 else if n = 3 then 3 else 2
    (∀ n < 4, Nat.dist (f n) (f (n + 1)) ∈ Finset.Icc 1 4) ∧
    (Finset.image (fun n => Nat.dist (f n) (f (n + 1))) (Finset.range 4)).card = 4 ∧
    ¬ CostasOn (Finset.range 5) f := by
  dsimp only
  constructor
  · intro n hn
    interval_cases n <;> decide
  constructor
  · decide
  · intro h
    have hh := h 0 (by decide) 2 (by decide) 2 (by decide) 4 (by decide)
      (by decide) (by decide) (by decide) (by decide)
    omega

#print axioms costas_of_sidon_graph
#print axioms sidon_graph_of_costas
#print axioms costas_of_increasing_secants
#print axioms class_pair_capacity
#print axioms congruence_costas_capacity
#print axioms congruence_costas_capacity_coarse
#print axioms congruence_costas_cubic
#print axioms exists_comparable_power
#print axioms power_compatible_costas_cubic
#print axioms independent_digits_not_sidon
#print axioms guarded_place_sum_reflects
#print axioms guardPack_sum_reflects
#print axioms guardPack_reflects_weighted_sum
#print axioms boxCode_sidon
#print axioms sidon_planar_projection_capacity
#print axioms swap_sidon
#print axioms sidon_planar_vertex_cover_capacity
#print axioms shear_injective
#print axioms shear_sidon
#print axioms welch_coherent_recurrence
#print axioms translated_welch_blocks_collide
#print axioms graceful_not_costas

end AgentM
