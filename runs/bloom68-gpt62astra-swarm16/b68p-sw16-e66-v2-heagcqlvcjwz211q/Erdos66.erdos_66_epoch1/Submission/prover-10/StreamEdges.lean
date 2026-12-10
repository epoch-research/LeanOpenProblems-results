import Submission.StreamCore
import Submission.ExactToGraph

/-! # From the mixed-radix candidate stream to (weighted) undirected key graphs -/
namespace Erdos66.Stream

open Finset ProductBernoulli KeyEdges ExactToGraph
noncomputable section

private def keyCode (x : Key) : List ℕ := x.stage :: x.low :: x.high :: x.hues
private lemma keyCode_injective : Function.Injective keyCode := by
  rintro ⟨s,a,b,c⟩ ⟨t,d,e,f⟩
  simp [keyCode]

/-- Lexicographic orientation of key pairs, independent of the target integer. -/
instance : LinearOrder Key := by
  let o := LinearOrder.lift' keyCode keyCode_injective
  let d : DecidableEq Key := inferInstance
  exact { o with toDecidableEq := d,
                 compare := fun a b ↦ @compareOfLessAndEq Key a b o.toLT (o.toDecidableLT a b) d,
                 compare_eq_compareOfLessAndEq := fun a b ↦ rfl }

namespace Configuration
variable (C : Configuration)

/-- An index function is needed only on integers actually present in a candidate. -/
def ValidIndex (j : ℕ → ℕ) : Prop := ∀ i x, C.accept i x → j x = i

lemma cell_unique (hp : Monotone (place C.B)) {i j x : ℕ} (hi : x ∈ C.cell i) (hj : x ∈ C.cell j) : i = j := by
  obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
  obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
  rcases lt_trichotomy i j with h | h | h
  · exact (not_le_of_gt hi' (le_trans (hp h) hj)).elim
  · exact h
  · exact (not_le_of_gt hj' (le_trans (hp h) hi)).elim

/-- A canonical total stage assignment; default `0` is immaterial on unoccupied cells. -/
noncomputable def idx (x : ℕ) : ℕ := by classical exact if h : ∃ i, x ∈ C.cell i then h.choose else 0

lemma idx_valid (hp : Monotone (place C.B)) : C.ValidIndex C.idx := by
  intro i x h
  have h' : ∃ j, x ∈ C.cell j := ⟨i,h.1⟩
  simp only [idx, dif_pos h']
  exact C.cell_unique hp h'.choose_spec h.1

variable (j : ℕ → ℕ)
/-- Full set of deterministically accepted integers. -/
def allAccepted := {x : ℕ | C.accept (j x) x}
/-- The key at the stage of the indicated integer. -/
def keyAt (x : ℕ) := C.key (j x) x

theorem toSet_eq_selected (hj : C.ValidIndex j) (A : Finset Key) : C.toSet A = selected (C.allAccepted j) (C.keyAt j) A := by
  ext x; constructor
  · rintro ⟨i,hi,hw⟩
    change C.accept (j x) x ∧ C.key (j x) x ∈ A
    simpa only [hj i x hi] using And.intro hi hw
  · rintro ⟨hi,hw⟩; exact ⟨j x, hi, hw⟩

/-- Ordered stage pair of the two summands. -/
def rowIndex (z : ℕ × ℕ) := (j z.1, j z.2)

/-- Full ordered candidate family with a chosen (usually symmetric) stage-pair property. -/
def rows (n : ℕ) (R : ℕ × ℕ → Prop) := ExactToGraph.near (C.allAccepted j) n (R ∘ rowIndex j)

lemma mem_rows (n : ℕ) (R : ℕ × ℕ → Prop) {z : ℕ × ℕ} :
    z ∈ C.rows j n R ↔ z.1+z.2=n ∧ C.accept (j z.1) z.1 ∧ C.accept (j z.2) z.2 ∧ R (rowIndex j z) := by
  classical simp [rows, mem_near, mem_pairs, allAccepted, and_assoc]

/-- Recovering any chosen ordered row of an aggregate. -/
lemma filter_rows (hj : C.ValidIndex j) (n : ℕ) {R : ℕ × ℕ → Prop} (u : ℕ × ℕ) (hR : R u) :
    (C.rows j n R).filter (fun z ↦ rowIndex j z = u) = C.rawPairs u.1 u.2 n := by
  ext z
  simp only [mem_filter, C.mem_rows, mem_rawPairs]
  constructor
  · rintro ⟨⟨he,ha,hb,_⟩,h⟩
    cases h
    exact ⟨he,ha,hb⟩
  · rintro ⟨h,ha,hb⟩
    have h1 := hj _ _ ha
    have h2 := hj _ _ hb
    simp [rowIndex, h1, h2, ha, hb, h, hR]

/-- Decomposition into any finite list of rows covering all actual representations. -/
lemma sum_rows {M : Type*} [AddCommMonoid M] (hj : C.ValidIndex j) (n : ℕ) {R : ℕ × ℕ → Prop}
    (T : Finset (ℕ × ℕ)) (hRT : ∀ u ∈ T, R u)
    (hTR : ∀ z ∈ C.rows j n R, rowIndex j z ∈ T) (f : ℕ × ℕ → M) :
    ∑ z ∈ C.rows j n R, f z = ∑ u ∈ T, ∑ z ∈ C.rawPairs u.1 u.2 n, f z := by
  rw [← sum_fiberwise_of_maps_to (g := rowIndex j) hTR f]
  apply sum_congr rfl
  intro u hu; rw [C.filter_rows j hj n u (hRT u hu)]

lemma rows_swap (n : ℕ) (R : ℕ × ℕ → Prop) (hR : ∀ i j, R (i,j) → R (j,i)) :
    ∀ z ∈ C.rows j n R, z.swap ∈ C.rows j n R := by
  intro z hz
  rcases (C.mem_rows ..).mp hz with ⟨h,ha,hb,hr⟩
  exact (C.mem_rows ..).mpr ⟨(Nat.add_comm ..).trans h,hb,ha,hR _ _ hr⟩

/-- Undirected activation supports of the ordered rows. -/
def repSupport (z : ℕ × ℕ) : Finset Key := support Prod.swap (left (C.keyAt j)) z

/-- Full deterministic key universe for finite constraints up to `N`. -/
def keyGround (N : ℕ) := ground (C.keyAt j) N

variable (R : ℕ × ℕ → Prop) (n : ℕ)

/-- The finite incidence families used in the probabilistic application. -/
abbrev simpleKeys := units (C.rows j n R) Prod.swap (left (C.keyAt j))
abbrev heavyKeys := heavy (C.rows j n R) Prod.swap (left (C.keyAt j))
abbrev keyMult := mult (C.rows j n R) Prod.swap (left (C.keyAt j))
abbrev loopPairs := loops (C.rows j n R) Prod.swap (left (C.keyAt j))
abbrev directedSmall := small (C.rows j n R) Prod.swap (left (C.keyAt j))

lemma rows_not : C.rows j n (fun u ↦ ¬R u) = ExactToGraph.far (C.allAccepted j) n (R ∘ rowIndex j) := by
  classical ext z; simp [rows, near, far]

/-- Exact count as simple unordered hits, heavy unordered hits, loops, and discarded rows. -/
theorem sumRep_eq_graph (hj : C.ValidIndex j) (hR : ∀ i j, R (i,j) → R (j,i)) (A : Finset Key) :
    (AdditiveCombinatorics.sumRep (C.toSet A) n : ℝ) =
      2*((∑ e ∈ C.simpleKeys j R n, hit e A) +
        ∑ e ∈ C.heavyKeys j R n, (C.keyMult j R n e : ℝ) * hit e A) +
      (∑ z ∈ C.loopPairs j R n, hit (C.repSupport j z) A) +
      ∑ z ∈ C.rows j n (fun u ↦ ¬ R u), hit (C.repSupport j z) A := by
  rw [C.toSet_eq_selected j hj, C.rows_not]
  exact count_parts_edges _ _ _ _ A (fun z _ hz ↦ hR _ _ hz)

/-- Orientation by the key order collapses precisely to equality of ordered keys. -/
lemma pairKey_eq_of_small {i l : ℕ} {x y : ℕ × ℕ} (hx : x ∈ C.directedSmall j R n)
    (hy : y ∈ C.directedSmall j R n) (hk : C.repSupport j x = C.repSupport j y)
    (hr : rowIndex j x = (i,l)) :
    rowIndex j y = (i,l) ∧ C.pairKey i l x = C.pairKey i l y := by
  let a := C.keyAt j x.1
  let b := C.keyAt j x.2
  let c := C.keyAt j y.1
  let d := C.keyAt j y.2
  have he : ({a,b} : Finset Key) = {c,d} := hk
  have hab : a < b := (mem_filter.mp hx).2
  have hcd : c < d := (mem_filter.mp hy).2
  have hmem1 : a ∈ ({c,d} : Finset Key) := he ▸ (Finset.mem_insert_self .. : a ∈ ({a,b} : Finset Key))
  have hmem2 : c ∈ ({a,b} : Finset Key) := he.symm ▸ (Finset.mem_insert_self .. : c ∈ ({c,d} : Finset Key))
  have hmem3 : b ∈ ({c,d} : Finset Key) := he ▸ (mem_insert.mpr (Or.inr (mem_singleton_self b)))
  simp only [mem_insert,mem_singleton] at hmem1 hmem2 hmem3
  have hac : a=c := by rcases hmem1 with h|h <;> rcases hmem2 with h'|h' <;> order
  have hbd : b=d := by rcases hmem3 with h|h <;> order
  have h1 : j x.1 = j y.1 := congr_arg Key.stage hac
  have h2 : j x.2 = j y.2 := congr_arg Key.stage hbd
  have hi := congr_arg Prod.fst hr
  have hl := congr_arg Prod.snd hr
  change j x.1 = i at hi
  change j x.2 = l at hl
  refine ⟨by simp [rowIndex, ← h1, ← h2, hi, hl], ?_⟩
  simp only [a,b,c,d,keyAt, ← h1, ← h2, hi, hl] at hac hbd
  exact Prod.ext hac hbd

/-- Recover an ordered row from the index of its first and second coordinates. -/
lemma raw_of_rows {z : ℕ × ℕ} (hz : z ∈ C.rows j n R) : z ∈ C.rawPairs (j z.1) (j z.2) n := by
  rcases (C.mem_rows ..).mp hz with ⟨he,hx,hy,_⟩
  exact mem_rawPairs.mpr ⟨he,hx,hy⟩

lemma support_of_row {z : ℕ × ℕ} {i l : ℕ} (hr : rowIndex j z = (i,l)) :
    C.repSupport j z = {(C.pairKey i l z).1, (C.pairKey i l z).2} := by
  have h1 : j z.1 = i := congr_arg Prod.fst hr
  have h2 : j z.2 = l := congr_arg Prod.snd hr
  simp only [repSupport,support,left,Prod.fst_swap,keyAt,pairKey,h1,h2]

/-- Inside a row sorted by the unordered graph's orientation, the graph multiplicity
is exactly the size of one fixed ordered fiber of the concrete stream pairing. -/
lemma mult_eq_fiber (hj : C.ValidIndex j) {x : ℕ × ℕ} (hx : x ∈ C.directedSmall j R n) :
    C.keyMult j R n (C.repSupport j x) =
      ((C.rawPairs (j x.1) (j x.2) n).filter (fun y ↦ C.pairKey (j x.1) (j x.2) y = C.pairKey (j x.1) (j x.2) x)).card := by
  classical
  change ((C.directedSmall j R n).filter _).card = _
  congr 1
  ext y
  simp only [mem_filter]
  constructor
  · rintro ⟨hy,hk⟩
    obtain ⟨hr,he⟩ := C.pairKey_eq_of_small j R n hx hy hk.symm rfl
    have hy' := C.raw_of_rows j R n (mem_filter.mp hy).1
    have h1 : j y.1 = j x.1 := congr_arg Prod.fst hr
    have h2 : j y.2 = j x.2 := congr_arg Prod.snd hr
    exact ⟨by simpa [h1,h2] using hy',he.symm⟩
  · rintro ⟨hy,he⟩
    rcases mem_rawPairs.mp hy with ⟨hsum,h1,h2⟩
    have hi : j y.1 = j x.1 := hj _ _ h1
    have hl : j y.2 = j x.2 := hj _ _ h2
    have hr : rowIndex j y = rowIndex j x := Prod.ext hi hl
    have he1 : C.keyAt j y.1 = C.keyAt j x.1 := by
      simp only [keyAt,hi]; exact congr_arg Prod.fst he
    have he2 : C.keyAt j y.2 = C.keyAt j x.2 := by
      simp only [keyAt,hl]; exact congr_arg Prod.snd he
    have hyr : y ∈ C.rows j n R := (C.mem_rows ..).mpr
      ⟨hsum, by simpa [hi] using h1, by simpa [hl] using h2, hr ▸ ((C.mem_rows ..).mp (mem_filter.mp hx).1).2.2.2⟩
    apply And.intro
    · apply mem_filter.mpr; refine ⟨hyr, ?_⟩
      change C.keyAt j y.1 < C.keyAt j y.2
      rw [he1, he2]; exact (mem_filter.mp hx).2
    · change C.repSupport j y = C.repSupport j x
      rw [C.support_of_row j (i:=j x.1) (l:=j x.2) hr, C.support_of_row j (z:=x) rfl, he]

/-- Any flag detecting all collisions at fixed row and ordered keys controls the
baseline contribution from heavy unordered graph edges. -/
theorem heavy_mean_bound (hj : C.ValidIndex j) (p : Key → ℝ) (hp : Legal p)
    (B : ℕ → ℕ → ℕ × ℕ → Prop) [∀ i l, DecidablePred (B i l)]
    (hbad : ∀ i l, R (i,l) → ∀ x ∈ C.rawPairs i l n, ∀ y ∈ C.rawPairs i l n,
      x ≠ y → C.pairKey i l x = C.pairKey i l y → B i l x) :
    (∑ e ∈ C.heavyKeys j R n, (C.keyMult j R n e : ℝ)* coeff p e) ≤
      ∑ z ∈ (C.rows j n R).filter (fun z ↦ B (j z.1) (j z.2) z),
        p (C.keyAt j z.1)*p (C.keyAt j z.2) := by
  apply heavy_mean_le_raw_bad _ _ _ _ _ (fun v ↦ (hp v).1)
  intro x hx y hy hne hsame
  have hxx := C.raw_of_rows j R n (mem_filter.mp hx).1
  have hyy := C.raw_of_rows j R n (mem_filter.mp hy).1
  obtain ⟨hr,he⟩ := C.pairKey_eq_of_small j R n hx hy hsame rfl
  have hi : j y.1 = j x.1 := congr_arg Prod.fst hr
  have hl : j y.2 = j x.2 := congr_arg Prod.snd hr
  exact hbad _ _ ((C.mem_rows ..).mp (mem_filter.mp hx).1).2.2.2 _ hxx _ (by simpa [hi,hl] using hyy) hne he


/-- Edge family and excess weight used by `StageRisk`: every multiplicity, not only
one, gives one edge in the family. -/
abbrev graphKeys := KeyEdges.edges (C.rows j n R) Prod.swap (left (C.keyAt j))
def extra (e : Finset Key) : ℝ := ((C.keyMult j R n e-1 : ℕ) : ℝ)

lemma mem_graphKeys_iff {e : Finset Key} : e ∈ C.graphKeys j R n ↔ 0 < C.keyMult j R n e := by
  constructor
  · intro he; exact mult_pos _ _ _ he
  · intro h
    obtain ⟨z,hz⟩ := card_pos.mp h
    exact mem_image.mpr ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩

lemma edge_size {e : Finset Key} (he : e ∈ C.graphKeys j R n) : e.card = 2 := edge_card _ _ _ he
lemma edge_ground {N : ℕ} (hn : n ≤ N) {e : Finset Key} (he : e ∈ C.graphKeys j R n) :
    e ⊆ C.keyGround j N := edges_ground hn _ he
lemma one_add_extra {e : Finset Key} (he : e ∈ C.graphKeys j R n) :
    1+C.extra j R n e = (C.keyMult j R n e : ℝ) := by
  rw [extra, Nat.cast_sub (mult_pos _ _ _ he), Nat.cast_one]; ring

lemma extra_bounds {e : Finset Key} : 0 ≤ C.extra j R n e ∧ C.extra j R n e ≤ (C.keyMult j R n e : ℝ) :=
  ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.sub_le ..)⟩

/-- The contribution in excess of the simple graph is bounded by heavy multiplicity mass. -/
theorem extra_mean_le (p : Key → ℝ) (hp : Legal p) : (∑ e ∈ C.graphKeys j R n, C.extra j R n e * coeff p e) ≤
    ∑ e ∈ C.heavyKeys j R n, (C.keyMult j R n e : ℝ) * coeff p e := by
  rw [heavyKeys, heavy, sum_filter]
  apply sum_le_sum; intro e he
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (C.extra_bounds j R n).2 (coeff_nonneg (fun v ↦ (hp v).1) _)
  · push Not at h; change C.keyMult j R n e = 1 at h; simp [extra, h]

/-- Mean of all ordered candidates under independent endpoint probabilities, ignoring
the pinning of loops to one endpoint. -/
def rawMean (p : Key → ℝ) := ∑ z ∈ C.rows j n R, p (C.keyAt j z.1) * p (C.keyAt j z.2)
def loopMean (p : Key → ℝ) := ∑ z ∈ C.loopPairs j R n, p (C.keyAt j z.1) * p (C.keyAt j z.2)

lemma rawMean_decomp (hR : ∀ i j, R (i,j) → R (j,i)) (p : Key → ℝ) :
    C.rawMean j R n p = 2*((∑ e ∈ C.graphKeys j R n, coeff p e) +
      ∑ e ∈ C.graphKeys j R n, C.extra j R n e * coeff p e) + C.loopMean j R n p := by
  rw [rawMean, split_ordered (C.rows j n R) Prod.swap (left (C.keyAt j)) (C.rows_swap j n R hR)
    (fun z _ ↦ Prod.swap_swap z) (fun z ↦ p (C.keyAt j z.1)*p (C.keyAt j z.2)) (fun z _ ↦ mul_comm ..)]
  congr 2
  trans ∑ i ∈ C.directedSmall j R n, coeff p (C.repSupport j i)
  · apply sum_congr rfl; intro i hi
    exact (Finset.prod_pair (f:=p) (ne_of_lt (mem_filter.mp hi).2)).symm
  change (∑ i ∈ small (C.rows j n R) Prod.swap (left (C.keyAt j)), coeff p (support Prod.swap (left (C.keyAt j)) i)) = _
  rw [← sum_add_distrib, ← edge_sum (C.rows j n R) Prod.swap (left (C.keyAt j)) (coeff p)]
  apply sum_congr rfl; intro e he
  rw [← C.one_add_extra j R n he, add_mul, one_mul]

lemma loopMean_bounds (p : Key → ℝ) (hp : Legal p) :
    0 ≤ C.loopMean j R n p ∧ C.loopMean j R n p ≤ ((C.loopPairs j R n).card:ℝ) := by
  refine ⟨sum_nonneg fun z _ ↦ mul_nonneg (hp _).1 (hp _).1, ?_⟩
  calc _ ≤ ∑ _z ∈ C.loopPairs j R n, (1:ℝ) := sum_le_sum fun z _ ↦ mul_le_one₀ (hp _).2 (hp _).1 (hp _).2
    _ = _ := by simp

/-- The unweighted simple-graph mean required for concentration differs from the
ordered baseline solely by loops and excess mass. -/
theorem mean_between (hR : ∀ i j, R (i,j) → R (j,i)) (p : Key → ℝ) (hp : Legal p) {β : ℝ}
    (hβ : (∑ e ∈ C.graphKeys j R n, C.extra j R n e * coeff p e) ≤ β) :
    C.rawMean j R n p - (C.loopPairs j R n).card - 2*β ≤ 2*∑ e ∈ C.graphKeys j R n, coeff p e ∧
      2*(∑ e ∈ C.graphKeys j R n, coeff p e) ≤ C.rawMean j R n p := by
  have he0 : 0 ≤ ∑ e ∈ C.graphKeys j R n, C.extra j R n e * coeff p e := sum_nonneg fun e he ↦
    mul_nonneg (C.extra_bounds j R n).1 (coeff_nonneg (fun v ↦ (hp v).1) _)
  rw [C.rawMean_decomp j R n hR p]
  obtain ⟨hl,hu⟩ := C.loopMean_bounds j R n p hp
  constructor <;> linarith

def activeKeys (A : Finset Key) := (C.graphKeys j R n).filter fun e ↦ e ⊆ A
def farHits (A : Finset Key) := ∑ z ∈ C.rows j n (fun u ↦ ¬ R u), hit (C.repSupport j z) A
def loopHits (A : Finset Key) := ∑ z ∈ C.loopPairs j R n, hit (C.repSupport j z) A

lemma sumRep_active (hj : C.ValidIndex j) (hR : ∀ i j, R (i,j) → R (j,i)) (A : Finset Key) :
    (AdditiveCombinatorics.sumRep (C.toSet A) n : ℝ) =
      2*(∑ e ∈ C.activeKeys j R n A, (C.keyMult j R n e : ℝ)) + C.loopHits j R n A + C.farHits j R n A := by
  rw [C.sumRep_eq_graph j R n hj hR A, split_edges, ← edge_sum _ _ _ (fun e ↦ hit e A), activeKeys, sum_filter]
  congr 3
  apply sum_congr rfl; intro e he; simp only [hit]; split <;> simp

lemma two_hits_le (hj : C.ValidIndex j) (hR : ∀ i j, R (i,j) → R (j,i)) (A : Finset Key) :
    2*(∑ e ∈ C.graphKeys j R n, hit e A) ≤ (AdditiveCombinatorics.sumRep (C.toSet A) n : ℝ) := by
  have h1 : (∑ e ∈ C.graphKeys j R n, hit e A) ≤ ∑ e ∈ C.activeKeys j R n A, (C.keyMult j R n e:ℝ) := by
    rw [activeKeys,sum_filter]; apply sum_le_sum; intro e he; dsimp only [hit]; split
    · exact_mod_cast mult_pos _ _ _ he
    · rfl
  have h2 : 0 ≤ C.loopHits j R n A := sum_nonneg fun _ _ ↦ hit_nonneg ..
  have h3 : 0 ≤ C.farHits j R n A := sum_nonneg fun _ _ ↦ hit_nonneg ..
  rw [C.sumRep_active j R n hj hR A]; linarith

/-- If removing at most `D` active edges leaves an activation matching `F`, every
ordinary representation except those retained in `F` is charged to one of exactly
three budgets: `2*D*W` for trimming, the deterministic loop count, or far hits. -/
theorem sumRep_le_of_trim (hj : C.ValidIndex j) (hR : ∀ i j, R (i,j) → R (j,i))
    (A : Finset Key) {F : Finset (Finset Key)} (hF : F ⊆ C.activeKeys j R n A) {D W : ℝ}
    (hD : (((C.activeKeys j R n A \ F).card):ℝ) ≤ D) (hW : 0 ≤ W)
    (hm : ∀ e ∈ C.graphKeys j R n, (C.keyMult j R n e:ℝ) ≤ W) :
    (AdditiveCombinatorics.sumRep (C.toSet A) n : ℝ) ≤
      2*(∑ e ∈ F, (1+C.extra j R n e)) +
      (2*(D*W) + (C.loopPairs j R n).card + C.farHits j R n A) := by
  rw [C.sumRep_active j R n hj hR A, ← Finset.sum_sdiff hF]
  have hsub : C.activeKeys j R n A ⊆ C.graphKeys j R n := filter_subset ..
  have h1 : ∑ e ∈ C.activeKeys j R n A \ F, (C.keyMult j R n e:ℝ) ≤ D*W := by
    calc _ ≤ ∑ e ∈ C.activeKeys j R n A \ F, W := sum_le_sum fun e he ↦ hm e (hsub (mem_sdiff.mp he).1)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hD hW
  have h2 : C.loopHits j R n A ≤ ((C.loopPairs j R n).card:ℝ) := by
    calc _ ≤ ∑ _z ∈ C.loopPairs j R n, (1:ℝ) := sum_le_sum fun z _ ↦ hit_le_one ..
      _ = _ := by simp
  have h3 : ∑ e ∈ F, (C.keyMult j R n e:ℝ) = ∑ e ∈ F, (1+C.extra j R n e) :=
    sum_congr rfl fun e he ↦ (C.one_add_extra j R n (hsub (hF he))).symm
  rw [h3]; linarith

end Configuration
end
end Erdos66.Stream
