import FormalConjecturesUtil

/-!
# Turning a packing of differences into an infinite Sidon set

The entries in each finite layer are words over a common sequence of alphabets.
Only differences of two words of the **same** layer have to be considered:
they must be unique even when compared to differences from other layers.
A tag and a carry guard at each position take care of all the other comparisons.
-/

namespace Erdos39
open Filter Finset

/-- The value of a word in mixed radix, with position zero the least significant. -/
def value (b w : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, (∏ j ∈ range i, b j) * w i

theorem value_lt {b w : ℕ → ℕ} (hw : ∀ i, w i < b i) (k : ℕ) :
    value b w k < ∏ j ∈ range k, b j := by
  induction k with
  | zero => simp [value]
  | succ k ih =>
    unfold value at *
    rw [sum_range_succ, prod_range_succ]
    exact (Nat.add_lt_add_right ih _).trans_le <| by
      rw [Nat.add_comm, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (hw k)

theorem value_unique {b w z : ℕ → ℕ} (hw : ∀ i, w i < b i) (hz : ∀ i, z i < b i)
    {k : ℕ} (h : value b w k = value b z k) : ∀ i < k, w i = z i := by
  induction k with
  | zero => omega
  | succ k ih =>
    let a := ∏ j ∈ range k, b j
    have hw' : value b w k < a := value_lt hw k
    have hz' : value b z k < a := value_lt hz k
    have ha : 0 < a := Nat.zero_lt_of_lt hw'
    unfold value at h
    rw [sum_range_succ, sum_range_succ] at h
    change value b w k + a * w k = value b z k + a * z k at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | rfl
    · apply ih _ i hil
      have e := congrArg (· % a) h
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw', Nat.mod_eq_of_lt hz'] using e
    · have e := congrArg (· / a) h
      simpa only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hw', Nat.div_eq_of_lt hz',
        zero_add] using e

theorem value_add (b w z : ℕ → ℕ) (k : ℕ) :
    value b (fun i ↦ w i + z i) k = value b w k + value b z k := by
  simp only [value, mul_add, sum_add_distrib]

/-- `layer n` consists of the labels for words of length `n+1`.  The words
are padded with zeros.  `pack` says a nonzero directed difference between
words from a layer specifies both the layer and the ordered pair. -/
structure Packing where
  base : ℕ → ℕ
  pos : ∀ i, 0 < base i
  layer : ℕ → Finset ℕ
  word : ℕ → ℕ → ℕ → ℕ
  small : ∀ {n a}, a ∈ layer n → ∀ i, word n a i < base i
  pad : ∀ {n a}, a ∈ layer n → ∀ i, n < i → word n a i = 0
  pack : ∀ {n m a b c d}, a ∈ layer n → b ∈ layer n → c ∈ layer m → d ∈ layer m →
    (∀ i, word n a i + word m c i = word n b i + word m d i) →
    (a = b ∧ c = d) ∨ (n = m ∧ a = d ∧ c = b)

namespace Packing
variable (P : Packing)

def radix (i : ℕ) := 6 * P.base i

def size (k : ℕ) := ∏ j ∈ range k, P.radix j

theorem size_pos (k : ℕ) : 0 < P.size k :=
  prod_pos fun i _ ↦ Nat.mul_pos (by decide) (P.pos i)

theorem mono : StrictMono P.size := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hp := P.pos i
  unfold size
  rw [prod_range_succ]
  exact lt_mul_of_one_lt_right (P.size_pos i) (by unfold radix; omega)

def digit (n a i : ℕ) := 3 * P.word n a i + if n = i then 1 else 0

def code (n a : ℕ) := value P.radix (P.digit n a) (n+1)

def result : Set ℕ := {x | ∃ n a, a ∈ P.layer n ∧ x = P.code n a}

variable {P} {n m k l a b c d : ℕ}

theorem digit_pad (ha : a ∈ P.layer n) {i : ℕ} (hi : n < i) : P.digit n a i = 0 := by
  simp [digit, P.pad ha i hi, ne_of_lt hi]

theorem code_eq (ha : a ∈ P.layer n) (hk : n < k) :
    P.code n a = value P.radix (P.digit n a) k := by
  unfold code value
  apply sum_subset (range_mono (Nat.succ_le_of_lt hk))
  intro i _ hi
  rw [mem_range] at hi
  rw [digit_pad ha (by omega : n < i), mul_zero]

theorem code_bounds (ha : a ∈ P.layer n) : P.size n ≤ P.code n a ∧ P.code n a < P.size (n+1) := by
  constructor
  · unfold code value
    rw [sum_range_succ]
    have hd : 1 ≤ P.digit n a n := by simp [digit]
    exact (Nat.le_mul_of_pos_right (P.size n) hd).trans (Nat.le_add_left _ _)
  · apply value_lt
    intro i
    have := P.small ha i
    unfold radix digit
    split <;> omega

theorem code_sum (ha : a ∈ P.layer n) (hb : b ∈ P.layer k)
    (hc : c ∈ P.layer m) (hd : d ∈ P.layer l)
    (e : P.code n a + P.code m c = P.code k b + P.code l d) (i : ℕ) :
    P.word n a i + P.word m c i = P.word k b i + P.word l d i ∧
    (if n = i then 1 else 0 : ℕ) + (if m = i then 1 else 0) =
      (if k = i then 1 else 0) + (if l = i then 1 else 0) := by
  let r := n + m + k + l + i + 1
  rw [code_eq ha (by dsimp [r]; omega : n < r), code_eq hc (by dsimp [r]; omega : m < r),
    code_eq hb (by dsimp [r]; omega : k < r), code_eq hd (by dsimp [r]; omega : l < r),
    ← value_add, ← value_add] at e
  have hs : ∀ {u v x y}, x ∈ P.layer u → y ∈ P.layer v →
      ∀ j, P.digit u x j + P.digit v y j < P.radix j := by
    intro u v x y hx hy j
    have h1 := P.small hx j
    have h2 := P.small hy j
    unfold digit radix
    split_ifs <;> omega
  have h := value_unique (hs ha hc) (hs hb hd) e i (by dsimp [r]; omega)
  simp only [digit] at h
  split_ifs at * <;> omega

theorem code_injective (n : ℕ) (P : Packing) : Set.InjOn (P.code n) ↑(P.layer n) := by
  intro a ha b hb he
  have h := P.pack ha hb ha hb fun i ↦ (code_sum ha hb ha hb (by rw [he]) i).1
  exact h.elim And.left (fun h ↦ h.2.1)

theorem sidon (P : Packing) : IsSidon P.result := by
  rintro _ ⟨n,a,ha,rfl⟩ _ ⟨k,b,hb,rfl⟩ _ ⟨m,c,hc,rfl⟩ _ ⟨l,d,hd,rfl⟩ e
  have h := code_sum ha hb hc hd e
  have htag : n = k ∧ m = l ∨ n = l ∧ m = k := by
    have h1 := (h n).2
    have h2 := (h m).2
    split_ifs at h1 h2 <;> omega
  rcases htag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases P.pack ha hb hc hd (fun i ↦ (h i).1) with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  · rcases P.pack ha hd hc hb (fun i ↦ (h i).1.trans (add_comm _ _)) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩

/-- At the threshold for the next layer, we may still have to rely on
this layer alone. -/
def Dense (P : Packing) : Prop := ∀ δ : ℝ, 0 < δ →
  ∀ᶠ n : ℕ in atTop, (P.size (n+2) : ℝ) ^ (1 / 2 - δ) ≤ ((P.layer n).card : ℝ)

theorem infinite (hP : P.Dense) : P.result.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b,hb⟩
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop b).and (hP 1 one_pos)).exists
  have hp : 0 < (P.layer n).card := by
    apply (Nat.cast_pos (α := ℝ)).mp
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (P.size_pos _)) _).trans_le h
  obtain ⟨a,ha⟩ := card_pos.mp hp
  exact ((hn.trans_le (P.mono.id_le n)).trans_le (code_bounds ha).1).not_ge
    (hb (show P.code n a ∈ P.result from ⟨n,a,ha,rfl⟩))

theorem card_bound {N : ℕ} (h : P.size (n+1) ≤ N) :
    (P.layer n).card ≤ (Set.Icc 1 N ∩ P.result).ncard := by
  rw [← Set.ncard_coe_finset, ← Set.InjOn.ncard_image (code_injective n P)]
  refine Set.ncard_le_ncard ?_ ((Set.finite_Icc 1 N).inter_of_left _)
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨⟨(P.size_pos n).trans_le (code_bounds ha).1, (code_bounds ha).2.le.trans h⟩,
    n, a, ha, rfl⟩

theorem threshold (P : Packing) (k : ℕ) {N : ℕ} (h : P.size (k+1) ≤ N) :
    ∃ n ≥ k, P.size (n+1) ≤ N ∧ N < P.size (n+2) := by
  have hkn : k+1 ≤ N := (P.mono.id_le (k+1)).trans h
  let n := Nat.findGreatest (fun j ↦ P.size (j+1) ≤ N) N
  refine ⟨n, Nat.le_findGreatest (Nat.le_of_succ_le hkn) h,
    Nat.findGreatest_spec (P := fun j ↦ P.size (j+1) ≤ N) (Nat.le_of_succ_le hkn) h, ?_⟩
  by_contra! h'
  have : n+2 ≤ N := (P.mono.id_le (n+2)).trans h'
  exact Nat.findGreatest_is_greatest (P := fun j ↦ P.size (j+1) ≤ N)
    (show n < n+1 from Nat.lt_succ_self n) (show n+1 ≤ N by omega) h'

theorem growth (hP : P.Dense) {ε : ℝ} (hε : 0 < ε) :
    (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[atTop] fun N =>
      (((Set.Icc 1 N) ∩ P.result).ncard : ℝ) := by
  let δ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hd : δ ≤ ε := min_le_left _ _
  have he : 0 ≤ 1 / 2 - δ := sub_nonneg.mpr (min_le_right _ _)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hP δ hδ)
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (P.size (k+1))] with N hN
  obtain ⟨n,hn,hlo,hhi⟩ := P.threshold k hN
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast (P.size_pos (k+1)).trans_le hN
  simp only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (Real.rpow_le_rpow_of_exponent_le hN' (sub_le_sub_left hd _)).trans
    ((Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr hhi.le) he).trans
      ((hk n hn).trans (Nat.cast_le.mpr (card_bound hlo))))

end Packing

/-- Capacity of the first `k` positions without any separators. -/
def slots (b : ℕ → ℕ) (k : ℕ) : ℕ := ∏ i ∈ range k, b i

def chunk (b : ℕ → ℕ) (x i : ℕ) := (x / slots b i) % b i

lemma slots_mono {b : ℕ → ℕ} (hb : ∀ i, 0 < b i) : Monotone (slots b) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold slots
  rw [prod_range_succ]
  exact Nat.le_mul_of_pos_right _ (hb n)

lemma value_chunk (b : ℕ → ℕ) (x n : ℕ) :
    value b (chunk b x) n + slots b n * (x / slots b n) = x := by
  induction n with
  | zero => simp [value, slots]
  | succ n ih =>
    have hs : slots b (n+1) = slots b n * b n := prod_range_succ b n
    unfold value
    rw [sum_range_succ, hs, ← Nat.div_div_eq_div_mul, add_assoc, mul_assoc]
    change value b (chunk b x) n + (slots b n * ((x / slots b n) % b n) +
      slots b n * (b n * (x / slots b n / b n))) = x
    rw [← mul_add, Nat.mod_add_div]
    exact ih

lemma recover {b : ℕ → ℕ} {x n : ℕ} (h : x < slots b n) : value b (chunk b x) n = x := by
  simpa only [Nat.div_eq_of_lt h, mul_zero, add_zero] using value_chunk b x n

/-- Finite packing problem. Only the layers through `k` are required in an
instance; in particular no compatibility of solutions as `k` varies is assumed. -/
def FinitePacks (b w : ℕ → ℕ) : Prop := ∀ k : ℕ, ∃ S : ℕ → Finset ℕ,
  (∀ n ≤ k, S n ⊆ range (slots b (n+1)) ∧ w n ≤ (S n).card) ∧
  ∀ n ≤ k, ∀ m ≤ k, ∀ a ∈ S n, ∀ a' ∈ S n, ∀ c ∈ S m, ∀ c' ∈ S m,
    a + c = a' + c' → (a = a' ∧ c = c') ∨ (n = m ∧ a = c' ∧ c = a')

/-- Compactness and the digit conversion: a solution of each finite
packing problem suffices. -/
theorem packing_of_finite {b w : ℕ → ℕ} (hb : ∀ i, 0 < b i) (h : FinitePacks b w)
    (hw : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ((6^(n+2) * slots b (n+2) : ℕ) : ℝ) ^ (1 / 2 - δ) ≤ (w n : ℝ)) :
    ∃ P : Packing, P.Dense := by
  classical
  unfold FinitePacks at h
  choose S hs hu using h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have ge (n : ℕ) : ∀ᶠ k in U, n ≤ k :=
    (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)
  have chooseLayer (n : ℕ) : ∃ s : Finset ℕ, ∀ᶠ k in U, S k n = s := by
    have ex : ∀ᶠ k in U, ∃ s ∈ ((range (slots b (n+1))).powerset : Set (Finset ℕ)), S k n = s := by
      filter_upwards [ge n] with k hk
      exact ⟨_, mem_powerset.mpr (hs k n hk).1, rfl⟩
    obtain ⟨s,_,hs'⟩ := (Ultrafilter.eventually_exists_mem_iff
      ((range (slots b (n+1))).powerset.finite_toSet)).mp ex
    exact ⟨s,hs'⟩
  choose s he using chooseLayer
  have bounds (n : ℕ) : s n ⊆ range (slots b (n+1)) ∧ w n ≤ (s n).card := by
    obtain ⟨k,hk,heq⟩ := ((ge n).and (he n)).exists
    rw [← heq]
    exact hs k n hk
  have valid {x n i : ℕ} (hx : x ∈ s n) (hi : n < i) : x < slots b i :=
    (mem_range.mp ((bounds n).1 hx)).trans_le (slots_mono hb (Nat.succ_le_of_lt hi))
  have hh {n m x y z t : ℕ} (hx : x ∈ s n) (hy : y ∈ s n) (hz : z ∈ s m) (ht : t ∈ s m)
      (e : ∀ i, chunk b x i + chunk b z i = chunk b y i + chunk b t i) :
      (x = y ∧ z = t) ∨ (n = m ∧ x = t ∧ z = y) := by
    obtain ⟨k,⟨hn,hm⟩,h1,h2⟩ := (((ge n).and (ge m)).and ((he n).and (he m))).exists
    have h' := hu k n hn m hm
    rw [h1,h2] at h'
    apply h' x hx y hy z hz t ht
    let l := n + m + 1
    have hl : n < l := by dsimp [l]; omega
    have hl' : m < l := by dsimp [l]; omega
    have e' := congrArg (fun f ↦ value b f l) (funext e)
    simpa only [value_add, recover (valid hx hl), recover (valid hy hl),
      recover (valid hz hl'), recover (valid ht hl')] using e'
  let P : Packing := {
    base := b
    pos := hb
    layer := s
    word := fun _ x ↦ chunk b x
    small := fun _ i ↦ Nat.mod_lt _ (hb i)
    pad := fun hx i hi ↦ by simp [chunk, Nat.div_eq_of_lt (valid hx hi)]
    pack := hh }
  refine ⟨P, fun δ hδ ↦ ?_⟩
  filter_upwards [hw δ hδ] with n hn
  have hsize : P.size (n+2) = 6^(n+2) * slots b (n+2) := by
    simp [Packing.size, Packing.radix, prod_mul_distrib, P, slots]
  rw [hsize]
  exact hn.trans (Nat.cast_le.mpr (bounds n).2)

end Erdos39
