import FormalConjecturesUtil

/-!
# Counting representations with simultaneous restrictions on mixed-radix digits

A cyclic upper bound for each physical digit implies an upper bound for any collection of
representations in an integer shell, including when one summand is restricted to a selector key.
- The target is an ordinary natural number; no carry pattern is fixed in advance.
- The second summand need not be below the product modulus.
- The first summand may have any **fixed** high quotient, not necessarily zero.
-/

namespace Erdos66.WindowCounts

open Finset

/-- A pair of one-digit masks. The first and second masks may differ. -/
structure Mask where
  b : ℕ
  base_pos : 0 < b
  l : Finset ℕ
  r : Finset ℕ
  left_bounded : ∀ x ∈ l, x < b
  right_bounded : ∀ y ∈ r, y < b

/-- Ordered digit pairs summing to the given residue. -/
def Mask.cyclic (M : Mask) (n : ℕ) : Finset (ℕ × ℕ) :=
  (M.l ×ˢ M.r).filter (fun z => (z.1 + z.2) % M.b = n % M.b)

/-- The restrictions `l` and `r` must hold on their corresponding digits, low digit first. -/
def Fits : List Mask → ℕ → ℕ → Prop
  | [], _, _ => True
  | M :: ms, x, y => x % M.b ∈ M.l ∧ y % M.b ∈ M.r ∧ Fits ms (x / M.b) (y / M.b)

/-- Product modulus of a string of physical digits. -/
def period (ms : List Mask) := (ms.map Mask.b).prod

@[simp] theorem period_nil : period [] = 1 := rfl
@[simp] theorem period_cons (m : Mask) (ms : List Mask) : period (m :: ms) = m.b * period ms := rfl

theorem period_pos (ms : List Mask) : 0 < period ms := by
  induction ms with
  | nil => exact Nat.one_pos
  | cons m ms ih => exact Nat.mul_pos m.base_pos ih

private def low (b : ℕ) (z : ℕ × ℕ) : ℕ × ℕ := (z.1 % b, z.2 % b)
private def high (b : ℕ) (z : ℕ × ℕ) : ℕ × ℕ := (z.1 / b, z.2 / b)

private theorem high_injective_fiber (b : ℕ) (s : Finset (ℕ × ℕ)) (v : ℕ × ℕ) :
    Set.InjOn (high b) ↑(s.filter fun z => low b z = v) := by
  intro a ha c hc herr
  have hsame := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm
  apply Prod.ext
  · have hh := congrArg Prod.fst herr
    have hl := congrArg Prod.fst hsame
    change a.1 / b = c.1 / b at hh
    change a.1 % b = c.1 % b at hl
    calc
      _ = a.1 % b + b * (a.1 / b) := (Nat.mod_add_div ..).symm
      _ = c.1 % b + b * (c.1 / b) := by rw [hh,hl]
      _ = c.1 := Nat.mod_add_div ..
  · have hh := congrArg Prod.snd herr
    have hl := congrArg Prod.snd hsame
    change a.2 / b = c.2 / b at hh
    change a.2 % b = c.2 % b at hl
    calc
      _ = a.2 % b + b * (a.2 / b) := (Nat.mod_add_div ..).symm
      _ = c.2 % b + b * (c.2 / b) := by rw [hh,hl]
      _ = c.2 := Nat.mod_add_div ..

/-- A uniform product bound for ordinary (not cyclic) representations. `s` may be a
subcollection of all representations, e.g. the edges incident to a selected key. -/
theorem card_le_prod_cyclic (ms : List Mask) (u : Mask → ℕ)
    (hcyc : ∀ M ∈ ms, ∀ t, (M.cyclic t).card ≤ u M)
    (n w : ℕ) (s : Finset (ℕ × ℕ))
    (hs : ∀ z ∈ s, z.1 + z.2 = n ∧ z.1 / period ms = w ∧ Fits ms z.1 z.2) :
    s.card ≤ (ms.map u).prod := by
  classical
  induction ms generalizing n w s with
  | nil =>
    change s.card ≤ 1
    apply Finset.card_le_one.mpr
    intro a ha c hc
    obtain ⟨han, haw, _⟩ := hs a ha
    obtain ⟨hcn, hcw, _⟩ := hs c hc
    simp only [period_nil, Nat.div_one] at haw hcw
    exact Prod.ext (by omega) (by omega)
  | cons M ms ih =>
    have hmap : Set.MapsTo (low M.b) (↑s) (↑(M.cyclic n)) := by
      intro z hz
      obtain ⟨hz', _, hl, hr, _⟩ := hs z hz
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨hl,hr⟩, ?_⟩
      simp only [low, ← Nat.add_mod, hz']
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    calc
      _ ≤ ∑ v ∈ M.cyclic n, (ms.map u).prod := by
        apply Finset.sum_le_sum
        intro v _
        rw [← Finset.card_image_of_injOn (high_injective_fiber M.b s v)]
        apply ih (fun m hm => hcyc m (List.mem_cons_of_mem _ hm))
          ((n - (v.1 + v.2)) / M.b) w
        intro h hmem
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hmem
        obtain ⟨hzin,hzv⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzn,hzw,_,_,hzf⟩ := hs z hzin
        change z.1 / M.b + z.2 / M.b = _ ∧ _
        have h1 := congrArg Prod.fst hzv
        have h2 := congrArg Prod.snd hzv
        change z.1 % M.b = v.1 at h1
        change z.2 % M.b = v.2 at h2
        have hsplit : n = (v.1 + v.2) + M.b * (z.1 / M.b + z.2 / M.b) := by
          rw [← hzn, ←h1, ←h2, Nat.mul_add]
          have := Nat.mod_add_div z.1 M.b
          have := Nat.mod_add_div z.2 M.b
          omega
        rw [hsplit, Nat.add_sub_cancel_left, Nat.mul_div_right _ M.base_pos]
        refine ⟨rfl, ?_, hzf⟩
        change z.1 / M.b / period ms = _
        rwa [Nat.div_div_eq_div_mul]
      _ = (M.cyclic n).card * (ms.map u).prod := by simp
      _ ≤ u M * (ms.map u).prod := Nat.mul_le_mul_right _ (hcyc M (by simp) n)
      _ = _ := rfl

/-- Equal residues of a sum with one summand fixed force equal other digits. -/
theorem Mask.cyclic_card_le_left (M : Mask) (n : ℕ) :
    (M.cyclic n).card ≤ M.l.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro z hz
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  · intro z hz w hw e
    obtain ⟨hz', hzsum⟩ := Finset.mem_filter.mp hz
    obtain ⟨hw', hwsum⟩ := Finset.mem_filter.mp hw
    obtain ⟨_, hzr⟩ := Finset.mem_product.mp hz'
    obtain ⟨_, hwr⟩ := Finset.mem_product.mp hw'
    exact Prod.ext e <| (Nat.ModEq.add_left_cancel (n := M.b) (by rw [e])
      (hzsum.trans hwsum.symm)).eq_of_lt_of_lt (M.right_bounded _ hzr) (M.right_bounded _ hwr)

theorem Mask.cyclic_card_le_right (M : Mask) (n : ℕ) :
    (M.cyclic n).card ≤ M.r.card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro z hz
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
  · intro z hz w hw e
    obtain ⟨hz', hzsum⟩ := Finset.mem_filter.mp hz
    obtain ⟨hw', hwsum⟩ := Finset.mem_filter.mp hw
    obtain ⟨hzl, _⟩ := Finset.mem_product.mp hz'
    obtain ⟨hwl, _⟩ := Finset.mem_product.mp hw'
    exact Prod.ext ((Nat.ModEq.add_right_cancel (n := M.b) (by rw [e])
      (hzsum.trans hwsum.symm)).eq_of_lt_of_lt (M.left_bounded _ hzl) (M.left_bounded _ hwl)) e

/-- Number of possible low ordered pairs in the worst residue. -/
def Mask.cap (M : Mask) := (Finset.range M.b).sup (fun n => (M.cyclic n).card)

theorem Mask.cyclic_card_le_cap (M : Mask) (n : ℕ) : (M.cyclic n).card ≤ M.cap := by
  have h := @Finset.le_sup _ _ _ _ (range M.b) (fun n => (M.cyclic n).card) (n % M.b)
    (Finset.mem_range.mpr (Nat.mod_lt _ M.base_pos))
  simpa only [Mask.cap, Mask.cyclic, Nat.mod_mod] using h

theorem Mask.cap_le (M : Mask) (u : ℕ) (h : ∀ n, (M.cyclic n).card ≤ u) : M.cap ≤ u :=
  Finset.sup_le (fun t _ => h t)

/-- Prefix product: digit `j` is extracted using place value `place b j`. -/
def place (b : ℕ → ℕ) (k : ℕ) : ℕ := ∏ j ∈ Finset.range k, b j

def atDigit (b : ℕ → ℕ) (x j : ℕ) : ℕ := (x / place b j) % b j

@[simp] theorem place_zero (b : ℕ → ℕ) : place b 0 = 1 := by simp [place]
@[simp] theorem place_succ (b : ℕ → ℕ) (k : ℕ) : place b (k+1) = place b k * b k :=
  Finset.prod_range_succ _ _

theorem place_pos {b : ℕ → ℕ} (hb : ∀ j, 0 < b j) (k : ℕ) : 0 < place b k := by
  induction k with
  | zero => simp
  | succ k ih => simpa using Nat.mul_pos ih (hb k)

theorem place_tail (b : ℕ → ℕ) (k : ℕ) :
    place b (k+1) = b 0 * place (fun j => b (j+1)) k := by
  rw [place, Finset.prod_range_succ', mul_comm]; rfl

@[simp] theorem atDigit_zero (b : ℕ → ℕ) (x : ℕ) : atDigit b x 0 = x % b 0 := by
  simp [atDigit]

theorem atDigit_tail (b : ℕ → ℕ) (x j : ℕ) :
    atDigit (fun i => b (i+1)) (x / b 0) j = atDigit b x (j+1) := by
  simp only [atDigit, place_tail, Nat.div_div_eq_div_mul]

private theorem prod_map_range {β : Type*} [CommMonoid β] (f : ℕ → β) (k : ℕ) :
    ((List.range k).map f).prod = ∏ i ∈ range k, f i := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ, ih, Finset.prod_range_succ]

private theorem period_maskRange (M : ℕ → Mask) (k : ℕ) :
    period ((List.range k).map M) = place (fun j => (M j).b) k := by
  simpa only [period, List.map_map, place, Function.comp_def] using
    prod_map_range (fun j => (M j).b) k

private theorem fits_of_forall_digit (M : ℕ → Mask) (k x y : ℕ)
    (h : ∀ j < k, atDigit (fun i => (M i).b) x j ∈ (M j).l ∧
                  atDigit (fun i => (M i).b) y j ∈ (M j).r) : Fits ((List.range k).map M) x y := by
  induction k generalizing M x y with
  | zero => trivial
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨?_, ?_, ih (M ∘ Nat.succ) _ _ ?_⟩
    · simpa using (h 0 (by omega)).1
    · simpa using (h 0 (by omega)).2
    · intro j hj
      simpa [Function.comp_def, atDigit_tail (fun i => (M i).b)] using h (j+1) (by omega)

/-- Indexed interface: in a fixed place cell, the number of ordinary representations satisfying
restrictions on the first `k` mixed-radix digits is bounded by the product of uniform local bounds. -/
theorem card_le_digit_product (M : ℕ → Mask) (u : ℕ → ℕ) (k n w : ℕ)
    (s : Finset (ℕ × ℕ)) (hcyc : ∀ j < k, ∀ t, ((M j).cyclic t).card ≤ u j)
    (hs : ∀ z ∈ s, z.1 + z.2 = n ∧ z.1 / place (fun j => (M j).b) k = w ∧
      ∀ j < k, atDigit (fun i => (M i).b) z.1 j ∈ (M j).l ∧
               atDigit (fun i => (M i).b) z.2 j ∈ (M j).r) :
    s.card ≤ ∏ j ∈ Finset.range k, u j := by
  apply (card_le_prod_cyclic ((List.range k).map M) Mask.cap
    (fun X _ a => X.cyclic_card_le_cap a) n w s ?_).trans
  · simp only [List.map_map, prod_map_range]
    apply Finset.prod_le_prod'
    intro i hi
    exact (M i).cap_le _ (hcyc i (Finset.mem_range.mp hi))
  · intro z hz
    obtain ⟨ht,hq,hd⟩ := hs z hz
    exact ⟨ht, by simpa only [period_maskRange] using hq, fits_of_forall_digit M k _ _ hd⟩


/-- Fixed data for one physical digit of the common mixed-radix stream. `g` is the
loss in a squared square-root count, and also bounds the maximal cyclic pair count.
The bounds do not require any information about the later selector colors. -/
structure Block where
  b : ℕ
  pos : 0 < b
  pts : Finset ℕ
  bounded : ∀ x ∈ pts, x < b
  g : ℕ
  gpos : 0 < g
  size_bound : pts.card ^ 2 ≤ g ^ 2 * b
  rep_bound : ∀ t : ℕ, (((pts ×ˢ pts).filter fun z => (z.1 + z.2) % b = t % b).card) ≤ g

/-- Mode of a digit in a candidate count, possibly restricted to an endpoint key. -/
inductive Mode
  | raw
  | chart
  | fixed (z : ℕ)
  deriving Inhabited, DecidableEq

def Block.digs (P : Block) : Mode → Finset ℕ
  | .raw => Finset.range P.b
  | .chart => P.pts
  | .fixed z => {z % P.b}

theorem Block.mem_digs_lt (P : Block) (m : Mode) {x : ℕ} (hx : x ∈ P.digs m) : x < P.b := by
  cases m with
  | raw => exact Finset.mem_range.mp hx
  | chart => exact P.bounded _ hx
  | fixed z => exact (Finset.mem_singleton.mp hx) ▸ Nat.mod_lt _ P.pos

def Block.mask (P : Block) (a b : Mode) : Mask where
  b := P.b
  base_pos := P.pos
  l := P.digs a
  r := P.digs b
  left_bounded := fun _ => P.mem_digs_lt a
  right_bounded := fun _ => P.mem_digs_lt b

/-- Contribution of a free digit to the square of the count. When its partner is
fixed, the sum equation recovers its value uniquely, at zero cost. -/
def freeCost (b : ℕ) : Mode → Mode → ℕ
  | .raw, .raw | .raw, .chart => b
  | _, _ => 1

/-- Even a non-flat digit only costs the overhead if some chart is actually tested. -/
def overhead (g : ℕ) : Mode → Mode → ℕ
  | .chart, .chart | .chart, .raw | .raw, .chart => g
  | _, _ => 1

theorem Block.cap_sq_le (P : Block) (a b : Mode) :
    (P.mask a b).cap ^ 2 ≤ overhead P.g a b ^ 2 * freeCost P.b a b * freeCost P.b b a := by
  have left (a b) := Mask.cap_le (P.mask a b) _ (fun t => Mask.cyclic_card_le_left (P.mask a b) t)
  have right (a b) := Mask.cap_le (P.mask a b) _ (fun t => Mask.cyclic_card_le_right (P.mask a b) t)
  have L (a b) : (P.mask a b).cap ^ 2 ≤ (P.digs a).card ^ 2 := Nat.pow_le_pow_left (left a b) _
  have R (a b) : (P.mask a b).cap ^ 2 ≤ (P.digs b).card ^ 2 := Nat.pow_le_pow_left (right a b) _
  cases a <;> cases b
  · simpa [freeCost, overhead, digs, pow_two] using L .raw .raw
  · simpa [freeCost, overhead] using (R .raw .chart).trans P.size_bound
  · simpa [freeCost, overhead, digs] using R .raw (.fixed _)
  · simpa [freeCost, overhead, Nat.mul_comm] using (L .chart .raw).trans P.size_bound
  · have hcap : (P.mask .chart .chart).cap ≤ P.g := Mask.cap_le _ P.g P.rep_bound
    simpa [freeCost, overhead] using Nat.pow_le_pow_left hcap 2
  · simpa [freeCost, overhead, digs] using R .chart (.fixed _)
  · simpa [freeCost, overhead, digs] using L (.fixed _) .raw
  · simpa [freeCost, overhead, digs] using L (.fixed _) .chart
  · simpa [freeCost, overhead, digs] using L (.fixed _) (.fixed _)

/-- General square-root bound for a restricted representation collection. Local
capacities and free costs multiply independently even if carries between slots
are correlated. -/
theorem key_count_sq (P : ℕ → Block) (a b : ℕ → Mode) (k n w : ℕ)
    (s : Finset (ℕ × ℕ))
    (hs : ∀ z ∈ s, z.1 + z.2 = n ∧ z.1 / place (fun i => (P i).b) k = w ∧
      ∀ j < k, atDigit (fun i => (P i).b) z.1 j ∈ (P j).digs (a j) ∧
               atDigit (fun i => (P i).b) z.2 j ∈ (P j).digs (b j)) :
    s.card ^ 2 ≤ (∏ j ∈ range k, overhead (P j).g (a j) (b j)) ^ 2 *
      (∏ j ∈ range k, freeCost (P j).b (a j) (b j)) *
      (∏ j ∈ range k, freeCost (P j).b (b j) (a j)) := by
  let M := fun i => (P i).mask (a i) (b i)
  have h := card_le_digit_product M (fun i => (M i).cap) k n w s
    (fun i _ => (M i).cyclic_card_le_cap) hs
  have h' := Nat.pow_le_pow_left h 2
  rw [← Finset.prod_pow] at h'
  refine h'.trans ?_
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod' (fun j _ => (P j).cap_sq_le (a j) (b j))


/-- The physical chart is active on `[lo,hi)`. A key fixes all raw digits outside
that interval; it need not fix the individual field coordinates on active digits. -/
def mode (lo hi : ℕ) (key : Option (ℕ → ℕ)) (i : ℕ) : Mode :=
  if lo ≤ i ∧ i < hi then .chart else match key with | none => .raw | some f => .fixed (f i)

/-- Input interface for raw candidate counts and all single-key and double-key fiber counts. -/
def Supports (P : ℕ → Block) (lo hi : ℕ) (v : Option (ℕ → ℕ)) (x : ℕ) (i : ℕ) : Prop :=
  atDigit (fun j => (P j).b) x i ∈ (P i).digs (mode lo hi v i)

/-- Size of all potential algebraic losses above the common unrestricted prefix.
The old shell is below place value `k`. -/
def loss (P : ℕ → Block) (lo k : ℕ) : ℕ := ∏ i ∈ Finset.Ico lo k, (P i).g

private theorem prod_indicator_Ico (f : ℕ → ℕ) {a n : ℕ} :
    (∏ j ∈ range n, (if a ≤ j then f j else 1)) = ∏ j ∈ Finset.Ico a n, f j := by
  rw [← Finset.prod_filter]
  exact Finset.prod_congr (by ext; simp [and_comm]) fun _ _ => rfl

private theorem prod_indicator_lo_le {f : ℕ → ℕ} (hf : ∀ i, 0 < f i) (a k : ℕ) :
    (∏ j ∈ range k, (if j < a then f j else 1)) ≤ place f a := by
  rw [← Finset.prod_filter]
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · exact fun i _ _ => hf i

theorem tail_eq_div (f : ℕ → ℕ) (hf : ∀ i, 0 < f i) {a n : ℕ} (h : a ≤ n) :
    (∏ j ∈ Finset.Ico a n, f j) = place f n / place f a := by
  have hmul : place f a * (∏ j ∈ Finset.Ico a n, f j) = place f n :=
    Finset.prod_range_mul_prod_Ico f h
  rw [← hmul, Nat.mul_div_cancel_left _ (place_pos hf a)]

private theorem overhead_le_slot (P : ℕ → Block) {lo hi Lo Hi : ℕ} (hlo : lo ≤ Lo)
    (v w : Option (ℕ → ℕ)) (j : ℕ) :
    overhead (P j).g (mode lo hi v j) (mode Lo Hi w j) ≤ if lo ≤ j then (P j).g else 1 := by
  by_cases hj : lo ≤ j
  · simp only [hj, if_true]
    generalize mode lo hi v j = x
    generalize mode Lo Hi w j = y
    cases x <;> cases y <;> simp [overhead] <;> exact (P j).gpos
  · have hj' : ¬ Lo ≤ j := by omega
    cases v <;> cases w <;> simp [mode, overhead, hj, hj']

private theorem overhead_le_loss (P : ℕ → Block) {lo hi Lo Hi : ℕ} (hlo : lo ≤ Lo)
    (v w : Option (ℕ → ℕ)) (k : ℕ) :
    (∏ j ∈ range k, overhead (P j).g (mode lo hi v j) (mode Lo Hi w j)) ≤ loss P lo k :=
  (Finset.prod_le_prod' (fun j _ => overhead_le_slot P hlo v w j)).trans_eq
    (prod_indicator_Ico (fun j => (P j).g))

private theorem freeCost_le_base (b : ℕ) (hb : 0 < b) (a c : Mode) : freeCost b a c ≤ b := by
  cases a <;> cases c <;> simp [freeCost] <;> exact hb

private theorem freeCost_le_raw (P : ℕ → Block) {lo hi k : ℕ} (hhi : hi ≤ k)
    (v : Option (ℕ → ℕ)) (w : ℕ → Mode) :
    (∏ j ∈ range k, freeCost (P j).b (mode lo hi v j) (w j)) ≤
      place (fun j => (P j).b) lo * (place (fun j => (P j).b) k / place (fun j => (P j).b) hi) := by
  let b := fun j => (P j).b
  have each j : freeCost (P j).b (mode lo hi v j) (w j) ≤
      (if j < lo then b j else 1) * (if hi ≤ j then b j else 1) := by
    by_cases h1 : j < lo <;> by_cases h2 : hi ≤ j
    · simp only [h1,h2,if_true]
      exact (freeCost_le_base _ (P j).pos _ _).trans (Nat.le_mul_of_pos_right _ (P j).pos)
    · simpa [h1,h2,b] using freeCost_le_base _ (P j).pos (mode lo hi v j) (w j)
    · simpa [h1,h2,b] using freeCost_le_base _ (P j).pos (mode lo hi v j) (w j)
    · have h1' : lo ≤ j := by omega
      have h2' : j < hi := by omega
      cases h : w j <;> simp [mode, h1,h2,h1',h2',freeCost]
  apply (Finset.prod_le_prod' (fun j (_ : j ∈ range k) => each j)).trans
  rw [Finset.prod_mul_distrib, prod_indicator_Ico, tail_eq_div b (fun j => (P j).pos) hhi]
  exact Nat.mul_le_mul_right _ (prod_indicator_lo_le (fun j => (P j).pos) lo k)

private theorem freeCost_le_prefix (P : ℕ → Block) {lo hi k : ℕ} (hk : k ≤ hi)
    (v : Option (ℕ → ℕ)) (w : ℕ → Mode) :
    (∏ j ∈ range k, freeCost (P j).b (mode lo hi v j) (w j)) ≤ place (fun j => (P j).b) lo := by
  refine (Finset.prod_le_prod' (g := fun j => if j < lo then (P j).b else 1) ?_).trans
    (prod_indicator_lo_le (fun j => (P j).pos) lo k)
  intro j hj
  by_cases hjl : j < lo
  · simpa [hjl] using freeCost_le_base _ (P j).pos (mode lo hi v j) (w j)
  · have h1 : lo ≤ j := by omega
    have h2 : j < hi := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
    cases hh : w j <;> simp [mode, h1,h2,freeCost, h1.not_gt]

/-- FAR candidate-square bound. `k` is the old shell's upper digit cutoff, `hi ≤ k ≤ Hi`.
All active masks agree on shared digits, even though the active *bands* may not agree. -/
theorem far_card_sq (P : ℕ → Block) {lo hi Lo Hi k n : ℕ}
    (hl : lo ≤ Lo) (ha : hi ≤ k) (hb : k ≤ Hi)
    (s : Finset (ℕ × ℕ))
    (hs : ∀ z ∈ s, z.1 + z.2 = n ∧ z.1 < place (fun j => (P j).b) k ∧
      ∀ j < k, Supports P lo hi none z.1 j ∧ Supports P Lo Hi none z.2 j) :
    s.card ^ 2 ≤ (loss P lo k)^2 *
      (place (fun j => (P j).b) lo * (place (fun j => (P j).b) k / place (fun j => (P j).b) hi)) *
      place (fun j => (P j).b) Lo := by
  have h' := key_count_sq P (mode lo hi none) (mode Lo Hi none) k n 0 s (fun z hz =>
    ⟨(hs z hz).1, Nat.div_eq_of_lt (hs z hz).2.1, (hs z hz).2.2⟩)
  exact h'.trans (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left (overhead_le_loss P hl none none k) 2)
      (freeCost_le_raw P ha none _))
    (freeCost_le_prefix P hb none _))


private theorem freeCost_fixed_key (B : ℕ) (lo hi : ℕ) (f : ℕ → ℕ) (j : ℕ) (w : Mode) :
    freeCost B (mode lo hi (some f) j) w = 1 := by
  unfold mode
  split <;> cases w <;> rfl

private theorem freeCost_if_partner_key (B : ℕ) (hB : 0 < B) {lo hi Lo Hi : ℕ}
    (hHi : hi ≤ Hi) (f : ℕ → ℕ) (j : ℕ) :
    freeCost B (mode Lo Hi none j) (mode lo hi (some f) j) ≤ if j < Lo then B else 1 := by
  by_cases hj : j < Lo
  · rw [if_pos hj]; exact freeCost_le_base B hB _ _
  · rw [if_neg hj]
    by_cases hjh : j < Hi
    · simp only [mode, show Lo ≤ j by omega, hjh, true_and, if_true]; split <;> rfl
    · simp only [mode, hjh, show ¬ j < hi by omega, and_false, if_false]; rfl

/-- Conditional old-endpoint degree: unlike the total bound, only the inactive
low part on the *new* side is paid for. Applies in both the FAR and NEAR shells. -/
theorem left_key_card_sq (P : ℕ → Block) {lo hi Lo Hi k n : ℕ} (f : ℕ → ℕ)
    (hl : lo ≤ Lo) (hu : hi ≤ Hi) (s : Finset (ℕ × ℕ))
    (hs : ∀ z ∈ s, z.1 + z.2 = n ∧ z.1 < place (fun j => (P j).b) k ∧
      ∀ j < k, Supports P lo hi (some f) z.1 j ∧ Supports P Lo Hi none z.2 j) :
    s.card ^ 2 ≤ (loss P lo k)^2 * place (fun j => (P j).b) Lo := by
  have h' := key_count_sq P (mode lo hi (some f)) (mode Lo Hi none) k n 0 s (fun z hz =>
    ⟨(hs z hz).1, Nat.div_eq_of_lt (hs z hz).2.1, (hs z hz).2.2⟩)
  simp only [freeCost_fixed_key, prod_const_one, mul_one] at h'
  exact h'.trans <| Nat.mul_le_mul (Nat.pow_le_pow_left (overhead_le_loss P hl (some f) none k) 2)
    ((Finset.prod_le_prod' (fun j (_ : j ∈ range k) => freeCost_if_partner_key _ (P j).pos hu f j)).trans
      (prod_indicator_lo_le (fun j => (P j).pos) Lo k))

private theorem freeCost_if_other_key (B : ℕ) (hB : 0 < B) {lo hi Lo Hi : ℕ}
    (hlo : lo ≤ Lo) (f : ℕ → ℕ) (j : ℕ) :
    freeCost B (mode lo hi none j) (mode Lo Hi (some f) j) ≤ if hi ≤ j then B else 1 := by
  by_cases hj : hi ≤ j
  · rw [if_pos hj]; exact freeCost_le_base B hB _ _
  · rw [if_neg hj]
    by_cases hjl : lo ≤ j
    · simp only [mode,hjl,show j < hi by omega,true_and,if_true]; split <;> rfl
    · simp only [mode,hjl,show ¬ Lo ≤ j by omega,false_and,if_false]; rfl

/-- Conditional new-endpoint degree: the old high suffix is now paid for, but
not either free prefix. -/
theorem right_key_card_sq (P : ℕ → Block) {lo hi Lo Hi k n : ℕ} (f : ℕ → ℕ)
    (hl : lo ≤ Lo) (hu : hi ≤ k) (s : Finset (ℕ × ℕ))
    (hs : ∀ z ∈ s, z.1 + z.2 = n ∧ z.1 < place (fun j => (P j).b) k ∧
      ∀ j < k, Supports P lo hi none z.1 j ∧ Supports P Lo Hi (some f) z.2 j) :
    s.card ^ 2 ≤ (loss P lo k)^2 * (place (fun j => (P j).b) k / place (fun j => (P j).b) hi) := by
  have h' := key_count_sq P (mode lo hi none) (mode Lo Hi (some f)) k n 0 s (fun z hz =>
    ⟨(hs z hz).1, Nat.div_eq_of_lt (hs z hz).2.1, (hs z hz).2.2⟩)
  simp only [freeCost_fixed_key, prod_const_one, mul_one] at h'
  apply h'.trans <| Nat.mul_le_mul (Nat.pow_le_pow_left (overhead_le_loss P hl none (some f) k) 2) _
  calc
    _ ≤ _ := Finset.prod_le_prod' (fun j (_ : j ∈ range k) => freeCost_if_other_key _ (P j).pos hl f j)
    _ = _ := (prod_indicator_Ico (fun j => (P j).b)).trans <| tail_eq_div _ (fun j => (P j).pos) hu

/-- Parallel-edge weight bound (no independence assumptions). -/
theorem both_keys_card (P : ℕ → Block) {lo hi Lo Hi k n : ℕ} (f g : ℕ → ℕ)
    (hl : lo ≤ Lo) (s : Finset (ℕ × ℕ))
    (hs : ∀ z ∈ s, z.1 + z.2 = n ∧ z.1 < place (fun j => (P j).b) k ∧
      ∀ j < k, Supports P lo hi (some f) z.1 j ∧ Supports P Lo Hi (some g) z.2 j) :
    s.card ≤ loss P lo k := by
  have h' := key_count_sq P (mode lo hi (some f)) (mode Lo Hi (some g)) k n 0 s (fun z hz =>
    ⟨(hs z hz).1, Nat.div_eq_of_lt (hs z hz).2.1, (hs z hz).2.2⟩)
  simp only [freeCost_fixed_key, prod_const_one, mul_one] at h'
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (h'.trans (Nat.pow_le_pow_left (overhead_le_loss P hl (some f) (some g) k) 2))

/-- No repeated right endpoint key possible when the old shell lies entirely
in the raw-prefix region of the new stage. -/
theorem right_key_card_le_one (P : ℕ → Block) {lo hi Lo Hi k n : ℕ} (f : ℕ → ℕ)
    (hk : k ≤ Lo) (s : Finset (ℕ × ℕ))
    (hs : ∀ z ∈ s, z.1 + z.2 = n ∧ z.1 < place (fun j => (P j).b) k ∧
      ∀ j < k, Supports P lo hi none z.1 j ∧ Supports P Lo Hi (some f) z.2 j) :
    s.card ≤ 1 := by
  let M j := (P j).mask (mode lo hi none j) (mode Lo Hi (some f) j)
  have h := card_le_digit_product M (fun _ => 1) k n 0 s ?_ (fun z hz =>
    ⟨(hs z hz).1, Nat.div_eq_of_lt (hs z hz).2.1, (hs z hz).2.2⟩)
  · simpa using h
  · intro j hj t
    apply (Mask.cyclic_card_le_right _ _).trans
    change ((P j).digs (mode Lo Hi (some f) j)).card ≤ 1
    simp [mode, show ¬ Lo ≤ j by omega, Block.digs]

end Erdos66.WindowCounts
