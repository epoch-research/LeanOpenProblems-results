import Submission.Wire713.CleanBase
import Submission.Wire713.WedgeBasics

/-! # Directed productive roots and fresh books

A strong edge supplies pages with its *prescribed* central neighbor. For a
productive root we instead choose the central neighbor, excluding both the
old vertices and every off-diagonal rich neighbor of an old vertex.
-/

open Finset SimpleGraph Filter
open scoped Classical
noncomputable section

namespace Wire713.Clean

variable {V : Type*} (G : SimpleGraph V)

/-- `FreshBook` with its central neighbor exposed. -/
def FreshBookAt (t : ℕ) (x y : V) (S : Finset V) : Prop :=
  y ∉ S ∧ G.Adj x y ∧ ∃ a b : Fin t → V,
    (∀ i, Page G x y (a i) (b i) ∧ a i ∉ S ∧ b i ∉ S) ∧
    Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j)

theorem FreshBookAt.freshBook {t : ℕ} {x y : V} {S : Finset V}
    (h : FreshBookAt G t x y S) : FreshBook G t x S := ⟨y, h⟩

namespace ProductiveBookAux

/-- Repeatedly ask for one page, inserting *both* interiors into the forbidden set. -/
private lemma strongPages {T : ℕ} {x y : V} (h : Strong G T x y) (t : ℕ) (S : Finset V)
    (hsize : S.card + 2 * t ≤ T) : ∃ f g : Fin t → V,
    (∀ i, Page G x y (f i) (g i) ∧ f i ∉ S ∧ g i ∉ S) ∧
    Function.Injective f ∧ Function.Injective g ∧ (∀ i j, f i ≠ g j) := by
  classical
  induction t generalizing S with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨a, ha, b, hb, hp⟩ := h S (by omega)
    let U := insert a (insert b S)
    have hU : U.card + 2 * k ≤ T := by
      dsimp [U]
      have := card_insert_le a (insert b S)
      have := card_insert_le b S
      omega
    obtain ⟨f, g, pages, hf, hg, hfg⟩ := ih U hU
    have fa (i) : f i ≠ a ∧ f i ≠ b ∧ f i ∉ S := by
      simpa only [U, mem_insert, not_or] using (pages i).2.1
    have gb (i) : g i ≠ a ∧ g i ≠ b ∧ g i ∉ S := by
      simpa only [U, mem_insert, not_or] using (pages i).2.2
    refine ⟨Fin.cons a f, Fin.cons b g, ?_, ?_, ?_, ?_⟩
    · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      exact ⟨⟨hp, ha, hb⟩, fun i ↦ ⟨(pages i).1, (fa i).2.2, (gb i).2.2⟩⟩
    · exact Fin.cons_injective_of_injective (fun ⟨i, hi⟩ ↦ (fa i).1 hi) hf
    · exact Fin.cons_injective_of_injective (fun ⟨i, hi⟩ ↦ (gb i).2.1 hi) hg
    · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      exact ⟨⟨hp.2.1.ne, fun j ↦ (gb j).1.symm⟩, fun i ↦ ⟨(fa i).2.1, hfg i⟩⟩

end ProductiveBookAux

/-- Attach a book on the given edge `x,y`; it is not necessary to change `y`.
Only the old set and two additional places per page are charged. -/
theorem freshBookAt_of_strong {T b t : ℕ} {x y : V} {S : Finset V}
    (h : Strong G T x y) (hxy : G.Adj x y) (hy : y ∉ S) (hS : S.card ≤ b)
    (hT : b + 2 * t ≤ T) : FreshBookAt G t x y S :=
  ⟨hy, hxy, ProductiveBookAux.strongPages G h t S (by omega)⟩

theorem freshBook_of_strong {T b t : ℕ} {x y : V} {S : Finset V}
    (h : Strong G T x y) (hxy : G.Adj x y) (hy : y ∉ S) (hS : S.card ≤ b)
    (hT : b + 2 * t ≤ T) : FreshBook G t x S :=
  (freshBookAt_of_strong G h hxy hy hS hT).freshBook G

variable [Fintype V]

/-- The diagonal-free graph of pairs with more than `M` common neighbors. -/
def richGraph (M : ℕ) : SimpleGraph V where
  Adj y w := y ≠ w ∧ M < codeg G y w
  symm := ⟨fun y w h ↦ ⟨h.1.symm, by simpa only [codeg, inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem richGraph_adj {M : ℕ} {y w : V} :
    (richGraph G M).Adj y w ↔ y ≠ w ∧ M < codeg G y w := Iff.rfl

/-- If the partner cap failed, every blocker of size `T` could be beaten:
choose a noncentral partner outside it, then a common neighbor outside it and `x`.
The `+1` in the conclusion is precisely the possible diagonal entry `y`. -/
theorem partners_card_le_of_blocked {T M : ℕ} (hG : Blocked G T) (hM : T + 1 ≤ M)
    {x y : V} (hxy : G.Adj x y) : (partners G M y x).card ≤ T + 1 := by
  classical
  by_contra! h
  apply hG x y hxy
  intro S hS
  have cap (v : V) : (insert v S).card ≤ T + 1 := (card_insert_le ..).trans (by omega)
  obtain ⟨a, ha, hna⟩ := exists_mem_notMem_of_card_lt_card ((cap y).trans_lt h)
  obtain ⟨hxa, hr⟩ := (mem_partners G).mp ha
  simp only [mem_insert, not_or] at hna
  have hlarge : (insert x S).card < (G.neighborFinset y ∩ G.neighborFinset a).card :=
    ((cap x).trans hM).trans_lt (hr.resolve_left hna.1)
  obtain ⟨b, hb, hnb⟩ := exists_mem_notMem_of_card_lt_card hlarge
  simp only [mem_inter, mem_neighborFinset] at hb
  simp only [mem_insert, not_or] at hnb
  exact ⟨a, hna.2, b, hnb.2, hxa, hb.2, hb.1.symm, hna.1, hnb.1⟩

/-- Each common neighbor contributes once at an oriented edge out of `y`.
Erasing `y` makes this an equality for the *off-diagonal* rich graph. -/
theorem rich_codeg_sum_eq {M : ℕ} (y : V) :
    (∑ w ∈ (richGraph G M).neighborFinset y, codeg G y w) =
      ∑ x ∈ G.neighborFinset y, ((partners G M y x).erase y).card := by
  classical
  calc
    _ = ∑ w ∈ (richGraph G M).neighborFinset y,
        ∑ _x ∈ G.neighborFinset y ∩ G.neighborFinset w, 1 := by simp [codeg]
    _ = ∑ x ∈ G.neighborFinset y, ∑ _w ∈ (partners G M y x).erase y, 1 := by
      apply sum_comm' (f := fun _ _ ↦ 1)
      intro w x
      simp only [mem_inter, mem_neighborFinset, richGraph_adj, mem_erase, mem_partners,
        (ne_comm : y ≠ w ↔ w ≠ y), G.adj_comm w x]
      tauto
    _ = _ := by simp

/-- Local weighted bound. The diagonal entry at each edge is not charged,
so the coefficient is `T`, not `T+1`. -/
theorem richGraph_degree_mul_le {T M : ℕ} (hG : Blocked G T) (hM : T + 1 ≤ M) (y : V) :
    (richGraph G M).degree y * (M + 1) ≤ T * G.degree y := by
  classical
  calc
    _ = ∑ _w ∈ (richGraph G M).neighborFinset y, (M + 1) := by simp
    _ ≤ ∑ w ∈ (richGraph G M).neighborFinset y, codeg G y w := by
      refine sum_le_sum fun w hw ↦ ?_
      exact ((richGraph_adj G).mp (((richGraph G M).mem_neighborFinset y w).mp hw)).2
    _ = _ := rich_codeg_sum_eq G y
    _ ≤ ∑ _x ∈ G.neighborFinset y, T := by
      apply sum_le_sum
      intro x hx
      have hxy := ((G.mem_neighborFinset y x).mp hx).symm
      have hself : y ∈ partners G M y x := (mem_partners G).mpr ⟨hxy, Or.inl rfl⟩
      rw [card_erase_of_mem hself]
      have := partners_card_le_of_blocked G hG hM hxy
      omega
    _ = _ := by simp [Nat.mul_comm]

/-- Maximum degree of the graph of rich pairs, with natural-number division. -/
theorem richGraph_maxDegree_le {T M D : ℕ} (hG : Blocked G T) (hM : T + 1 ≤ M)
    (hD : ∀ y, G.degree y ≤ D) : (richGraph G M).maxDegree ≤ T * D / (M + 1) := by
  apply (richGraph G M).maxDegree_le_of_forall_degree_le
  intro y
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos M)).mpr
    ((richGraph_degree_mul_le G hG hM y).trans (Nat.mul_le_mul_left T (hD y)))

/-- A directed productive root has at least `K` central-edge choices, each
with at least `t+1` partners (including its diagonal entry). -/
def productive (M t K : ℕ) (u : V) : Prop :=
  K ≤ ((G.neighborFinset u).filter fun v ↦ t < (partners G M v u).card).card

namespace ProductiveBookAux

omit [Fintype V] in
/-- A greedy system of distinct representatives, avoiding `U`. At each step
forbid the representative just chosen before recursing on the remaining rows. -/
private lemma chooseFresh (k : ℕ) (A : Fin k → Finset V) (U : Finset V)
    (h : ∀ i, U.card + k ≤ (A i).card) :
    ∃ f : Fin k → V, Function.Injective f ∧ ∀ i, f i ∈ A i ∧ f i ∉ U := by
  classical
  induction k generalizing U with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    have h0 := h 0
    obtain ⟨v, hv, hvU⟩ := exists_mem_notMem_of_card_lt_card (show U.card < (A 0).card by omega)
    have htail (i : Fin k) : (insert v U).card + k ≤ (A i.succ).card := by
      have := card_insert_le v U
      have := h i.succ
      omega
    obtain ⟨f, hinj, hf⟩ := ih (fun i ↦ A i.succ) (insert v U) htail
    have hf' (i) : f i ≠ v ∧ f i ∉ U := by simpa only [mem_insert, not_or] using (hf i).2
    refine ⟨Fin.cons v f, Fin.cons_injective_of_injective (fun ⟨i, hi⟩ ↦ (hf' i).1 hi) hinj, ?_⟩
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    exact ⟨⟨hv, hvU⟩, fun i ↦ ⟨(hf i).1, (hf' i).2⟩⟩

end ProductiveBookAux

/-- Use a central neighbor not rich with any old vertex. Reserve all `t` first
interiors *before* choosing any common-neighbor representatives for the seconds. -/
theorem freshBookAt_of_partners {M t : ℕ} {u v : V} {S : Finset V}
    (huv : G.Adj u v) (hv : v ∉ S) (havoid : ∀ w ∈ S, ¬ (richGraph G M).Adj w v)
    (hp : t < (partners G M v u).card) (hM : S.card + 2 * t ≤ M) :
    FreshBookAt G t u v S := by
  classical
  let A := (partners G M v u).erase v
  have hvp : v ∈ partners G M v u := (mem_partners G).mpr ⟨huv, Or.inl rfl⟩
  have hA : t ≤ A.card := by dsimp [A]; rw [card_erase_of_mem hvp]; omega
  obtain ⟨a, hainj, ha⟩ := ProductiveBookAux.chooseFresh t (fun _ ↦ A) ∅ (fun _ ↦ by simpa using hA)
  have first (i) : G.Adj u (a i) ∧ (richGraph G M).Adj v (a i) := by
    obtain ⟨hne, hai⟩ := mem_erase.mp (ha i).1
    obtain ⟨hadj, hrich⟩ := (mem_partners G).mp hai
    exact ⟨hadj, hne.symm, hrich.resolve_left hne⟩
  have fresh (i) : a i ∉ S := fun hi ↦ havoid _ hi (first i).2.symm
  let U := insert u (S ∪ univ.image a)
  have hU : U.card + t ≤ M + 1 := by
    have h₁ := card_insert_le u (S ∪ univ.image a)
    have h₂ := card_union_le S (univ.image a)
    have h₃ : (univ.image a).card ≤ t := card_image_le.trans (by simp)
    dsimp [U]
    omega
  let B (i : Fin t) := G.neighborFinset v ∩ G.neighborFinset (a i)
  have hB (i) : U.card + t ≤ (B i).card := hU.trans (first i).2.2
  obtain ⟨b, hbinj, hb⟩ := ProductiveBookAux.chooseFresh t B U hB
  have hb' (i) : b i ≠ u ∧ b i ∉ S ∧ b i ∉ univ.image a := by
    simpa only [U, mem_insert, mem_union, not_or] using (hb i).2
  refine ⟨hv, huv, a, b, ?_, hainj, hbinj, ?_⟩
  · intro i
    obtain ⟨hvbi, habi⟩ := mem_inter.mp (hb i).1
    exact ⟨⟨(first i).1, (G.mem_neighborFinset _ _).mp habi, ((G.mem_neighborFinset _ _).mp hvbi).symm,
      (first i).2.ne.symm, (hb' i).1⟩, fresh i, (hb' i).2.1⟩
  · exact fun i j heq ↦ (hb' j).2.2 (heq ▸ mem_image_of_mem a (mem_univ i))

/-- Choose the center outside the union of `S` and *all* its rich neighborhoods.
Only degrees at vertices actually in `S` need to be bounded. -/
theorem exists_freshBookAt_of_productive {M t K b L : ℕ} {u : V} {S : Finset V}
    (hp : productive G M t K u) (hS : S.card ≤ b) (hL : ∀ w ∈ S, (richGraph G M).degree w ≤ L)
    (hK : b + b * L < K) (hM : b + 2 * t ≤ M) :
    ∃ v, t < (partners G M v u).card ∧ (∀ w ∈ S, ¬ (richGraph G M).Adj w v) ∧ FreshBookAt G t u v S := by
  classical
  let U := S ∪ S.biUnion (fun w ↦ (richGraph G M).neighborFinset w)
  have cap : U.card ≤ b + b * L := by
    apply (card_union_le ..).trans (Nat.add_le_add hS (card_biUnion_le.trans ?_))
    calc
      _ ≤ ∑ _w ∈ S, L := sum_le_sum fun w hw ↦ by simpa only [card_neighborFinset_eq_degree] using hL w hw
      _ = S.card * L := by simp
      _ ≤ b * L := Nat.mul_le_mul_right _ hS
  obtain ⟨v, hv, hvU⟩ := exists_mem_notMem_of_card_lt_card ((cap.trans_lt hK).trans_le hp)
  obtain ⟨huv, hvp⟩ := mem_filter.mp hv
  have hnot : v ∉ S := fun h ↦ hvU (mem_union_left _ h)
  have havoid (w) (hw : w ∈ S) (hr : (richGraph G M).Adj w v) : False :=
    hvU (mem_union_right _ (mem_biUnion.mpr ⟨w, hw, ((richGraph G M).mem_neighborFinset w v).mpr hr⟩))
  exact ⟨v, hvp, havoid, freshBookAt_of_partners G ((G.mem_neighborFinset u v).mp huv) hnot havoid hvp (by omega)⟩

theorem freshBook_of_productive {M t K b L : ℕ} {u : V} {S : Finset V}
    (hp : productive G M t K u) (hS : S.card ≤ b) (hL : ∀ w ∈ S, (richGraph G M).degree w ≤ L)
    (hK : b + b * L < K) (hM : b + 2 * t ≤ M) : FreshBook G t u S := by
  obtain ⟨_, _, _, h⟩ := exists_freshBookAt_of_productive G hp hS hL hK hM
  exact h.freshBook G

/-- A cutoff independent of the order of the graph. Any larger *fixed* `M`
works as well, for instance to meet other parameter constraints. -/
def productiveCutoff (T t b : ℕ) (C : ℝ) : ℕ :=
  max (max (T + 1) (b + 2 * t)) ⌈2 * (b : ℝ) * T * C⌉₊

/-- Quantitative square-root criterion. The starting order depends on `b` only;
`M` may be chosen before `n`. The auxiliary parameter `n` need not equal the
order as long as the displayed degree and productivity estimates hold. -/
theorem freshBook_of_productive_sqrt {T t b M n : ℕ} {C : ℝ} {u : V} {S : Finset V}
    (hn : (2 * b + 1) ^ 2 ≤ n) (hM : productiveCutoff T t b C ≤ M) (hG : Blocked G T)
    (hD : ∀ w, (G.degree w : ℝ) ≤ C * Real.sqrt n)
    (hp : productive G M t ⌈Real.sqrt n⌉₊ u) (hS : S.card ≤ b) : FreshBook G t u S := by
  classical
  have hm := max_le_iff.mp hM
  obtain ⟨hTM, hbt⟩ := max_le_iff.mp hm.1
  have hc : 2 * (b : ℝ) * T * C ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hm.2)
  let : Nonempty V := ⟨u⟩
  obtain ⟨z, hz⟩ := (richGraph G M).exists_maximal_degree_vertex
  have hloc : ((richGraph G M).degree z : ℝ) * ((M : ℝ) + 1) ≤ (T : ℝ) * G.degree z := by
    exact_mod_cast richGraph_degree_mul_le G hG hTM z
  have hcost : 2 * (b : ℝ) * (richGraph G M).maxDegree ≤ Real.sqrt n := by
    apply (mul_le_mul_iff_left₀ (show 0 < (M : ℝ) + 1 by positivity)).mp
    calc
      _ = (2 * (b : ℝ)) * (((richGraph G M).degree z : ℝ) * ((M : ℝ) + 1)) := by rw [hz]; ring
      _ ≤ (2 * (b : ℝ)) * ((T : ℝ) * (C * Real.sqrt n)) :=
        mul_le_mul_of_nonneg_left (hloc.trans (mul_le_mul_of_nonneg_left (hD z) (by positivity))) (by positivity)
      _ = (2 * (b : ℝ) * T * C) * Real.sqrt n := by ring
      _ ≤ ((M : ℝ) + 1) * Real.sqrt n :=
        mul_le_mul_of_nonneg_right (by linarith only [hc]) (Real.sqrt_nonneg _)
      _ = _ := mul_comm _ _
  have hroot : 2 * (b : ℝ) + 1 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
  have hlt : (b : ℝ) + b * (richGraph G M).maxDegree < (⌈Real.sqrt n⌉₊ : ℝ) :=
    lt_of_lt_of_le (by linarith only [hcost, hroot]) (Nat.le_ceil _)
  exact freshBook_of_productive G hp hS (fun w _ ↦ (richGraph G M).degree_le_maxDegree w)
    (by exact_mod_cast hlt) hbt

/-- Uniform in the graph and in every `M` above an order-independent cutoff,
with the exact productive threshold `K = ⌈√n⌉`. In particular one may fix `M`
once and still apply the lemma at all sufficiently large orders. -/
theorem eventually_freshBook_of_productive.{v} (T t b : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ M ≥ productiveCutoff T t b C, ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → Blocked G T → (∀ w, (G.degree w : ℝ) ≤ C * Real.sqrt n) →
      ∀ u, productive G M t ⌈Real.sqrt n⌉₊ u → ∀ S : Finset V, S.card ≤ b → FreshBook G t u S := by
  filter_upwards [eventually_ge_atTop ((2 * b + 1) ^ 2)] with n hn
  intro M hM V _ G _ hG hD u hp S hS
  exact freshBook_of_productive_sqrt G hn hM hG hD hp hS

end Wire713.Clean
