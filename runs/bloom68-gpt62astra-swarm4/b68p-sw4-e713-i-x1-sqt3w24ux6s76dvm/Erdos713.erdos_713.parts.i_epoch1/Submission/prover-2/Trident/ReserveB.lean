import Submission.Trident.ReserveA

/-!
# A clean linear-size reserve from a positive density of heavy pairs

Under the square degree cap, each individual row has bounded total codegree (`≤ D²`). This
allows the selection lemma to exclude both neighbors and large-codegree partners of each new
red. After selection we delete the reds, their neighbors, and all neighbors of red-red joins.
The resulting red-blue join lists with different red indices are disjoint in the *ordinary*
host, without toggling sides or passing to a double cover.
-/

namespace Trident.Reserve
open SimpleGraph Finset

variable {V : Type*} [Fintype V]

theorem w_swap (G : SimpleGraph V) (x y : V) : w G x y = w G y x := by
  apply congrArg Finset.card
  ext; simp [and_comm]

open Classical in
/-- The same red-blue incidences counted by lines through the red instead of by blues. -/
theorem sum_w_eq_sum_trace (G : SimpleGraph V) (x : V) (T : Finset V) :
    ∑ y ∈ T, w G x y = ∑ l ∈ G.neighborFinset x, (T.filter (G.Adj l)).card := by
  classical
  have hw (y : V) : w G x y = ∑ l ∈ G.neighborFinset x, if G.Adj l y then 1 else 0 := by
    rw [w, cn, card_filter, G.neighborFinset_eq_filter, sum_filter]
    apply sum_congr rfl; intro l _
    by_cases h : G.Adj x l <;> simp [h, G.adj_comm y]
  simp_rw [hw, card_filter]
  exact sum_comm

open Classical in
theorem sum_w_row_le (G : SimpleGraph V) (D : ℕ) (hdeg : ∀ v, G.degree v ≤ D) (x : V) :
    (∑ y : V, w G x y) ≤ D^2 := by
  classical
  rw [sum_w_eq_sum_trace]
  calc
    _ ≤ ∑ _ ∈ G.neighborFinset x, D := by
      apply sum_le_sum; intro l _
      have heq : univ.filter (G.Adj l) = G.neighborFinset l := by ext; simp
      rw [heq]
      exact hdeg l
    _ ≤ D^2 := by simpa [pow_two] using Nat.mul_le_mul_right D (hdeg x)

open Classical in
/-- Uniform, per-red Markov bound for the exceptional codegree relation. -/
theorem card_large_row_le (G : SimpleGraph V) (C D : ℕ) (hdeg : ∀ v, G.degree v ≤ D) (x : V) :
    (univ.filter (fun y => C < w G x y)).card ≤ D^2 / (C+1) := by
  classical
  let H := univ.filter (fun y => C < w G x y)
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
  calc
    _ = ∑ _ ∈ H, (C+1) := by simp [H]
    _ ≤ ∑ y ∈ H, w G x y := sum_le_sum fun _ hy => (mem_filter.mp hy).2
    _ ≤ ∑ y : V, w G x y := sum_le_sum_of_subset (subset_univ H)
    _ ≤ _ := sum_w_row_le G D hdeg x

open Classical in
/-- Forbidden blue labels contributed by the pair of red slots `i,j`. Ignore the diagonal. -/
private noncomputable def pairBan (G : SimpleGraph V) {r : ℕ} (f : Fin r ↪ V) (ij : Fin r × Fin r) :
    Finset V := if ij.1 = ij.2 then ∅ else (cn G (f ij.1) (f ij.2)).biUnion (fun l => G.neighborFinset l)

open Classical in
private noncomputable def ban (G : SimpleGraph V) {r : ℕ} (f : Fin r ↪ V) : Finset V :=
  (univ.map f ∪ univ.biUnion (fun i => G.neighborFinset (f i))) ∪ univ.biUnion (pairBan G f)

/-- Upper bound for the total number of deleted blue labels, including the red images. -/
def pruneCost (r C D : ℕ) : ℕ := r + r*D + r^2*C*D

open Classical in
private theorem card_ban_le (G : SimpleGraph V) {r C D : ℕ} (f : Fin r ↪ V)
    (hdeg : ∀ v, G.degree v ≤ D) (hrr : ∀ i j, i ≠ j → w G (f i) (f j) ≤ C) :
    (ban G f).card ≤ pruneCost r C D := by
  classical
  have hpb (ij : Fin r × Fin r) : (pairBan G f ij).card ≤ C*D := by
    by_cases h : ij.1 = ij.2
    · simp [pairBan, h]
    · simp only [pairBan, if_neg h]
      exact (card_biUnion_le_card_mul _ _ D (fun l _ => hdeg l)).trans
        (Nat.mul_le_mul_right D (hrr _ _ h))
  have h1 := card_biUnion_le_card_mul univ (fun i => G.neighborFinset (f i)) D (fun i _ => hdeg (f i))
  have h2 := card_biUnion_le_card_mul univ (pairBan G f) (C*D) (fun ij _ => hpb ij)
  unfold ban
  have h3 := card_union_le (univ.map f) (univ.biUnion fun i => G.neighborFinset (f i))
  have h4 := card_union_le (univ.map f ∪ univ.biUnion fun i => G.neighborFinset (f i)) (univ.biUnion (pairBan G f))
  simp only [card_map, card_univ, Fintype.card_prod, Fintype.card_fin] at h1 h2 h3
  unfold pruneCost
  nlinarith only [h1, h2, h3, h4]

/-- Everything about the cleaned reserve except numerical size (stated separately). -/
structure CleanReserve (G : SimpleGraph V) {r : ℕ} (B C : ℕ) (f : Fin r ↪ V) (U : Finset V) : Prop where
  red_nonadj : ∀ i j, ¬G.Adj (f i) (f j)
  red_codeg : ∀ i j, i ≠ j → w G (f i) (f j) ≤ C
  red_out : ∀ i, f i ∉ U
  blue_nonadj : ∀ i u, u ∈ U → ¬G.Adj (f i) u
  cross : ∀ i u, u ∈ U → B ≤ w G (f i) u
  avoid_common : ∀ i j, i ≠ j → ∀ l ∈ cn G (f i) (f j), ∀ u ∈ U, ¬G.Adj l u

namespace CleanReserve
variable {r B C : ℕ} {G : SimpleGraph V} {f : Fin r ↪ V} {U : Finset V}

/-- Different red labels give disjoint join lists even for different blue labels. -/
theorem disjoint_joins (h : CleanReserve G B C f U) (i j : Fin r) (hij : i ≠ j)
    (u v : V) (hu : u ∈ U) : Disjoint (cn G (f i) u) (cn G (f j) v) := by
  apply Finset.disjoint_left.mpr
  intro l hil hjl
  obtain ⟨hil, hul⟩ := mem_cn.mp hil
  exact h.avoid_common i j hij l (mem_cn.mpr ⟨hil, (mem_cn.mp hjl).1⟩) u hu hul.symm

/-- No join can be another red, including when it belongs to the same ordinary vertex type. -/
theorem join_ne_red (h : CleanReserve G B C f U) (i : Fin r) {u l : V} (hl : l ∈ cn G (f i) u)
    (j : Fin r) : l ≠ f j := by
  rintro rfl; exact h.red_nonadj i j (mem_cn.mp hl).1

/-- No join can be a label in the cleaned blue pool. -/
theorem join_notMem_pool (h : CleanReserve G B C f U) (i : Fin r) {u l : V} (hl : l ∈ cn G (f i) u) :
    l ∉ U := fun hlU => h.blue_nonadj i l hlU (mem_cn.mp hl).1

end CleanReserve

open Classical in
/-- Deterministic blue pruning. All triangles/loops/overlaps are treated in the ordinary host. -/
theorem clean_pool (G : SimpleGraph V) {r B C D : ℕ} (f : Fin r ↪ V) (T : Finset V)
    (hdeg : ∀ v, G.degree v ≤ D) (ha : ∀ i j, ¬G.Adj (f i) (f j))
    (hw : ∀ i j, i ≠ j → w G (f i) (f j) ≤ C) (hc : ∀ i t, t ∈ T → B ≤ w G (f i) t) :
    ∃ U ⊆ T, T.card ≤ U.card + pruneCost r C D ∧ CleanReserve G B C f U := by
  classical
  refine ⟨T \ ban G f, sdiff_subset, card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left (card_ban_le G f hdeg hw) _), ha, hw, ?_, ?_, ?_, ?_⟩
  · intro i hi
    apply (mem_sdiff.mp hi).2
    exact mem_union_left _ (mem_union_left _ (mem_map.mpr ⟨i, mem_univ _, rfl⟩))
  · intro i u hu ha
    apply (mem_sdiff.mp hu).2
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, (G.mem_neighborFinset _ _).mpr ha⟩))
  · exact fun i t ht => hc i t (mem_sdiff.mp ht).1
  · intro i j hij l hl u hu hlu
    apply (mem_sdiff.mp hu).2
    apply mem_union_right _
    apply mem_biUnion.mpr
    refine ⟨(i,j), mem_univ _, ?_⟩
    simpa only [pairBan, if_neg hij] using mem_biUnion.mpr ⟨l, hl, (G.mem_neighborFinset _ _).mpr hlu⟩

private def Conflict (G : SimpleGraph V) (C : ℕ) (x y : V) : Prop := x = y ∨ G.Adj x y ∨ C < w G x y

open Classical in
private theorem conflict_row (G : SimpleGraph V) (C D : ℕ) (hd : ∀ v, G.degree v ≤ D) (x : V) :
    (univ.filter (Conflict G C x)).card ≤ 1+D+D^2/(C+1) := by
  classical
  let H := univ.filter (fun y => C < w G x y)
  have h : univ.filter (Conflict G C x) ⊆ ({x} ∪ G.neighborFinset x) ∪ H := by
    intro y hy
    rcases (mem_filter.mp hy).2 with h | h | h
    · subst y; simp
    · exact mem_union_left _ (mem_union_right _ ((G.mem_neighborFinset _ _).mpr h))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hH : H.card ≤ D^2/(C+1) := card_large_row_le G C D hd x
  have hN := card_union_le ({x} : Finset V) (G.neighborFinset x)
  simp only [card_singleton, card_neighborFinset_eq_degree] at hN
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (hN.trans (Nat.add_le_add_left (hd x) _)) hH))

/-- The red-red codegree ceiling depends only on density, number of labels, and the degree cap. -/
def codegB (r P K : ℕ) : ℕ := 8*P*r*K^2

/-- `n ≥ linearOrder t K` makes the fixed multiple `t*(D+1)` negligible in the needed sense. -/
def linearOrder (t K : ℕ) : ℕ := (2*t*(K+1)+1)^2

theorem mul_degree_succ_le (t : ℕ) {D K n : ℕ} (hcap : D^2 ≤ K^2*n)
    (hn : linearOrder t K ≤ n) : t*(D+1) ≤ n := by
  have h0 : (2*t*K)^2 ≤ n := (Nat.pow_le_pow_left (show 2*t*K ≤ 2*t*(K+1)+1 by nlinarith) 2).trans hn
  have h1 : 2*t ≤ n := by
    calc
      _ ≤ 2*t*(K+1)+1 := by nlinarith
      _ ≤ (2*t*(K+1)+1)^2 := by simp [pow_two]
      _ ≤ n := hn
  have h2 : 2*t*D ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = (2*t)^2 * D^2 := by ring
      _ ≤ (2*t)^2 * (K^2*n) := Nat.mul_le_mul_left _ hcap
      _ = (2*t*K)^2*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right _ h0
      _ = _ := by ring
  nlinarith only [h1,h2]

/-- Denominator for the cleaned pool relative to the entire ambient order. -/
def factorB (r P : ℕ) : ℕ := 2 * reserveFactor r P

/-- Order sufficient for both the row-wise conflict budget and the blue pruning budget. -/
def minOrderB (r P K : ℕ) : ℕ := max (linearOrder (8*P*r) K)
  (linearOrder (factorB r P * (r + r^2*codegB r P K)) K)

open Classical in
/-- Case B: positive ordered-pair density on all of `V` yields a *clean linear-sized reserve*.
Use `B = 26` for the trident (or `k+1` for a general cap). -/
theorem reserveB (G : SimpleGraph V) (r B P K D : ℕ) (hK : 0 < K)
    (hdeg : ∀ v, G.degree v ≤ D) (hcap : D^2 ≤ K^2 * Fintype.card V)
    (hn : minOrderB r P K ≤ Fintype.card V)
    (hdense : Fintype.card V ^ 2 ≤ P * (heavyPairs G B univ).card) :
    ∃ (f : Fin r ↪ V) (U : Finset V), CleanReserve G B (codegB r P K) f U ∧
      Fintype.card V ≤ factorB r P * U.card := by
  classical
  let C := codegB r P K
  let n := Fintype.card V
  have hn1 : linearOrder (8*P*r) K ≤ n := (le_max_left ..).trans hn
  have hn2 : linearOrder (factorB r P * (r + r^2*C)) K ≤ n := (le_max_right ..).trans hn
  have hpos : 0 < n := (show 0 < linearOrder (8*P*r) K by unfold linearOrder; positivity).trans_le hn1
  have hsmall := mul_degree_succ_le (8*P*r) hcap hn1
  have hbig : 8*P*r*(D^2/(C+1)) ≤ n := by
    apply Nat.le_of_mul_le_mul_left (c := K^2) _ (pow_pos hK _)
    calc
      _ = C * (D^2/(C+1)) := by dsimp only [C, codegB]; ring
      _ ≤ (C+1) * (D^2/(C+1)) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ D^2 := Nat.mul_div_le ..
      _ ≤ _ := hcap
  have hbudget : 4*P*r*(1+D+D^2/(C+1)) ≤ n := by nlinarith only [hsmall,hbig]
  have hsymm {x y} (h : Conflict G C x y) : Conflict G C y x := by
    rcases h with h|h|h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr ((w_swap G x y) ▸ h))
  obtain ⟨f,T,_,_,hT,hrr,hcross⟩ := common_reserve (Heavy G B) (Conflict G C) univ r P _
    (fun _ => Or.inl rfl) (@hsymm) (by simpa only [card_univ] using hpos)
    (by simpa only [card_univ, heavyPairs] using hdense) (fun x _ => conflict_row G C D hdeg x)
    (by simpa only [card_univ] using hbudget)
  have ha (i j : Fin r) : ¬G.Adj (f i) (f j) := by
    by_cases hij : i = j
    · simp [hij]
    · exact fun h => hrr i j hij (Or.inr (Or.inl h))
  have hw (i j : Fin r) (hij : i ≠ j) : w G (f i) (f j) ≤ C :=
    le_of_not_gt fun h => hrr i j hij (Or.inr (Or.inr h))
  obtain ⟨U,_,hcard,hclean⟩ := clean_pool G f T hdeg ha hw (fun i t ht => (hcross i t ht).2)
  refine ⟨f,U,hclean,?_⟩
  have hprune : pruneCost r C D ≤ (r+r^2*C)*(D+1) := by unfold pruneCost; nlinarith
  have hlose : 2*reserveFactor r P*pruneCost r C D ≤ n := by
    calc
      _ ≤ 2*reserveFactor r P*((r+r^2*C)*(D+1)) := Nat.mul_le_mul_left _ hprune
      _ = (factorB r P*(r+r^2*C))*(D+1) := by unfold factorB; ring
      _ ≤ _ := mul_degree_succ_le _ hcap hn2
  rw [card_univ] at hT
  have hh : n ≤ reserveFactor r P * (U.card + pruneCost r C D) :=
    hT.trans (Nat.mul_le_mul_left _ hcard)
  change n ≤ (2*reserveFactor r P)*U.card
  nlinarith only [hh,hlose]

/-- A version allowing the caller to request any fixed further budget in units of `D+1`,
e.g. for removing neighborhoods of previously assigned lines. -/
def readyOrderB (r P K M : ℕ) : ℕ :=
  max (minOrderB r P K) (linearOrder (factorB r P*(M+1)) K)

open Classical in
theorem reserveB_ready (G : SimpleGraph V) (r B P K D M : ℕ) (hP : 0 < P) (hK : 0 < K)
    (hdeg : ∀ v, G.degree v ≤ D) (hcap : D^2 ≤ K^2 * Fintype.card V)
    (hn : readyOrderB r P K M ≤ Fintype.card V)
    (hdense : Fintype.card V ^ 2 ≤ P * (heavyPairs G B univ).card) :
    ∃ (f : Fin r ↪ V) (U : Finset V), CleanReserve G B (codegB r P K) f U ∧
      Fintype.card V ≤ factorB r P * U.card ∧ M*(D+1) < U.card := by
  classical
  obtain ⟨f,U,h,hsize⟩ := reserveB G r B P K D hK hdeg hcap ((le_max_left ..).trans hn) hdense
  have hc := (mul_degree_succ_le (factorB r P*(M+1)) hcap ((le_max_right ..).trans hn)).trans hsize
  rw [mul_assoc] at hc
  have := Nat.le_of_mul_le_mul_left hc (by unfold factorB reserveFactor; positivity)
  exact ⟨f, U, h, hsize, by nlinarith⟩

end Trident.Reserve
