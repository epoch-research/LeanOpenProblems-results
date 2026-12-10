import Submission.AffineCutting

/-! # Label and pair budgets in a planar split
The two tilted roles give complex affine graphs; the third role gives columns.
All weights refer to actual labels of this split, including repeated graphs.
-/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Erdos104.SplitTable
open Finset AffineCutting
abbrev ℙ := ℂ × ℂ
variable {I J K E U V L Z : Type*}

/-- A finite family of marked triples in an affine chart. Nothing is assumed about
nonmarked incidences. Distinct graph identifiers need not have distinct slopes. -/
structure Table (I J K E : Type*) where
  A : Finset I
  B : Finset J
  C : Finset K
  M : Finset E
  a : E → I
  b : E → J
  c : E → K
  la : I → ℙ
  lb : J → ℙ
  x : K → ℂ
  p : E → ℙ
  memA : ∀ e ∈ M, a e ∈ A
  memB : ∀ e ∈ M, b e ∈ B
  memC : ∀ e ∈ M, c e ∈ C
  onA : ∀ e ∈ M, OnLine (p e) (la (a e))
  onB : ∀ e ∈ M, OnLine (p e) (lb (b e))
  onC : ∀ e ∈ M, (p e).1 = x (c e)
  distinct : ∀ e ∈ M, la (a e) ≠ lb (b e)

variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L] [DecidableEq V]

def PairCap (M : Finset E) (a : E → I) (b : E → J) (d : ℕ) : Prop :=
  ∀ i j, (M.filter (fun e ↦ a e = i ∧ b e = j)).card ≤ d

structure Table.Caps (F : Table I J K E) (d : ℕ) : Prop where
  ab : PairCap F.M F.a F.b d
  ac : PairCap F.M F.a F.c d
  bc : PairCap F.M F.b F.c d

def Table.Size (F : Table I J K E) (n : ℕ) : Prop :=
  F.A.card ≤ n ∧ F.B.card ≤ n ∧ F.C.card ≤ n

/-- Cardinality of a fiber, without a finiteness hypothesis on the label types. -/
def wt (A : Finset I) (l : I → L) (y : L) := (A.filter (fun i ↦ l i = y)).card

theorem wt_le (A : Finset I) (l : I → L) (y : L) : wt A l y ≤ A.card := card_filter_le ..
theorem wt_pos {A : Finset I} {i : I} (hi : i∈A) (l : I→L) : 0 < wt A l (l i) :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩

def grp (S : Finset E) (f : E → V) (v : V) : Finset E := S.filter (fun e ↦ f e = v)

theorem PairCap.mono {M S : Finset E} {a : E→I} {b : E→J} {d : ℕ}
    (h : PairCap M a b d) (hs : S ⊆ M) : PairCap S a b d :=
  fun i j ↦ (card_le_card (filter_subset_filter _ hs)).trans (h i j)

theorem PairCap.swap {M : Finset E} {a : E→I} {b : E→J} {d : ℕ}
    (h : PairCap M a b d) : PairCap M b a d := by
  intro j i; simpa only [and_comm] using h i j

/-- Capacity over *any* pair of label lists. -/
theorem PairCap.card_le (A : Finset I) (B : Finset J) {M : Finset E} {a : E→I} {b : E→J} {d : ℕ}
    (h : PairCap M a b d) (ha : ∀ e∈M, a e ∈ A) (hb : ∀ e∈M, b e ∈ B) :
    M.card ≤ d * A.card * B.card := by
  calc
    _ = ∑ t ∈ A ×ˢ B, (grp M (fun e ↦ (a e,b e)) t).card :=
      card_eq_sum_card_fiberwise (s := M) (t := A ×ˢ B) (f := fun e ↦ (a e,b e)) (fun e he ↦ mem_product.mpr ⟨ha e he, hb e he⟩)
    _ ≤ ∑ _ ∈ A ×ˢ B, d := sum_le_sum fun t _ ↦ by simpa [grp,Prod.ext_iff] using h t.1 t.2
    _ = _ := by simp; ring

def Table.swap (F : Table I J K E) : Table J I K E where
  A := F.B; B := F.A; C := F.C; M := F.M
  a := F.b; b := F.a; c := F.c; la := F.lb; lb := F.la; x := F.x; p := F.p
  memA := F.memB; memB := F.memA; memC := F.memC
  onA := F.onB; onB := F.onA; onC := F.onC; distinct := fun e he ↦ (F.distinct e he).symm

theorem Table.Caps.swap {F : Table I J K E} {d} (h : F.Caps d) : F.swap.Caps d :=
  ⟨h.ab.swap,h.bc,h.ac⟩

theorem Table.Size.swap {F : Table I J K E} {n} (h : F.Size n) : F.swap.Size n := ⟨h.2.1,h.1,h.2.2⟩

/-- Unit load of all site labels whose graphs pass a position, subject to a cap
on the weight of their whole (not restricted) class. -/
def light (A : Finset I) (l : I → ℙ) (T : ℕ) := A.filter (fun i ↦ wt A l (l i) ≤ T)

def lines (A : Finset I) (l : I → ℙ) (T : ℕ) := (A.image l).filter (fun g ↦ wt A l g ≤ T)

def hits (A : Finset I) (l : I → ℙ) (p : ℙ) := A.filter (fun i ↦ OnLine p (l i))

theorem trunc_load (A : Finset I) (l : I → ℙ) (T : ℕ) (p : ℙ) :
    (hits (light A l T) l p).card = ∑ g ∈ lines A l T with OnLine p g, wt A l g := by
  let S := hits (light A l T) l p
  change S.card = _
  have hf (i : I) (hi : i ∈ S) : l i ∈ (lines A l T).filter (OnLine p) := by
    obtain ⟨hli,hp⟩ := mem_filter.mp hi
    obtain ⟨hia,ht⟩ := mem_filter.mp hli
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ hia, ht⟩, hp⟩
  rw [card_eq_sum_card_fiberwise (f := l) hf]
  refine sum_congr rfl fun g hg ↦ congrArg card ?_
  obtain ⟨hgl,hgp⟩ := mem_filter.mp hg
  obtain ⟨_,hgt⟩ := mem_filter.mp hgl
  ext i
  simp only [S,hits,light,mem_filter]
  constructor
  · rintro ⟨⟨⟨h,_⟩,_⟩,he⟩; exact ⟨h,he⟩
  · rintro ⟨h,he⟩; exact ⟨⟨⟨h,he ▸ hgt⟩,he ▸ hgp⟩,he⟩

theorem sum_wt (A : Finset I) (l : I→L) : ∑ g ∈ A.image l, wt A l g = A.card :=
  (card_eq_sum_card_fiberwise (fun i hi ↦ mem_image_of_mem l hi)).symm

theorem wt_budget (A : Finset I) (l : I → ℙ) (T : ℕ) : ∑ g ∈ lines A l T, wt A l g ≤ A.card :=
  (sum_le_sum_of_subset (filter_subset ..)).trans_eq (sum_wt A l)

theorem graph_unique {p q a b : ℙ} (hab : a ≠ b)
    (hp : OnLine p a) (hp' : OnLine p b) (hq : OnLine q a) (hq' : OnLine q b) : p=q := by
  unfold OnLine at hp hp' hq hq'
  have H : (p.1-q.1)*(a.1-b.1) = 0 := by linear_combination hp - hp' - hq + hq'
  rcases mul_eq_zero.mp H with h|h
  · exact Prod.ext (sub_eq_zero.mp h) (by rw [← hp, ← hq, sub_eq_zero.mp h])
  · have h' := sub_eq_zero.mp h
    exact (hab (Prod.ext h' (by rw [h'] at hp; exact add_left_cancel (hp.trans hp'.symm)))).elim

/-- Every mark in any one pair of graph classes is in the same column. -/
theorem Table.same_pos (F : Table I J K E) {e f : E} (he : e ∈ F.M) (hf : f ∈ F.M)
    (ha : F.la (F.a f) = F.la (F.a e)) (hb : F.lb (F.b f) = F.lb (F.b e)) : F.p f = F.p e :=
  graph_unique (F.distinct e he) (ha ▸ F.onA f hf) (hb ▸ F.onB f hf) (F.onA e he) (F.onB e he)

def Table.pair (F : Table I J K E) (e : E) := (F.la (F.a e), F.lb (F.b e))

/-- At every occupied exact class pair we can use the BC capacity, not just the AB
capacity: there is only one possible column for C. -/
theorem Table.pair_count (F : Table I J K E) {d} (hd : F.Caps d) {S : Finset E} (hS : S ⊆ F.M)
    {i j : ℙ} {e : E} (he : e ∈ grp S F.pair (i,j)) :
    (grp S F.pair (i,j)).card ≤ d * wt F.B F.lb j * wt F.C F.x (F.x (F.c e)) := by
  obtain ⟨hes,hei⟩ := mem_filter.mp he
  have hem := hS hes
  apply ((hd.bc.mono ((filter_subset ..).trans hS)).card_le
    (grp F.B F.lb j) (grp F.C F.x (F.x (F.c e))))
  · intro f hf
    obtain ⟨hfs,hfi⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨F.memB f (hS hfs), congrArg Prod.snd hfi⟩
  · intro f hf
    obtain ⟨hfs,hfi⟩ := mem_filter.mp hf
    have hfe := hfi.trans hei.symm
    have hpos := F.same_pos hem (hS hfs) (congrArg Prod.fst hfe) (congrArg Prod.snd hfe)
    exact mem_filter.mpr ⟨F.memC f (hS hfs),
      (F.onC f (hS hfs)).symm.trans ((congrArg Prod.fst hpos).trans (F.onC e hem))⟩

/-- Sum any classwise estimate over the matrix of exact graph pairs. -/
theorem Table.sum_pairs (F : Table I J K E) {S : Finset E} (hs : S ⊆ F.M) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i j (e : E), e ∈ grp S F.pair (i,j) →
      ((grp S F.pair (i,j)).card:ℝ) ≤ u * wt F.A F.la i * wt F.B F.lb j) :
    (S.card:ℝ) ≤ u * F.A.card * F.B.card := by
  let LA := F.A.image F.la
  let LB := F.B.image F.lb
  have hh := card_eq_sum_card_fiberwise (s := S) (t := LA ×ˢ LB) (f := F.pair)
    (fun e he ↦ mem_product.mpr ⟨mem_image_of_mem _ (F.memA e (hs he)),mem_image_of_mem _ (F.memB e (hs he))⟩)
  calc
    (S.card:ℝ) = ∑ t ∈ LA ×ˢ LB, ((grp S F.pair t).card:ℝ) := by exact_mod_cast hh
    _ ≤ ∑ t ∈ LA ×ˢ LB, u * wt F.A F.la t.1 * wt F.B F.lb t.2 := by
      refine sum_le_sum fun t _ ↦ ?_
      obtain ⟨i,j⟩ := t
      by_cases hn : (grp S F.pair (i,j)).Nonempty
      · obtain ⟨e,he⟩ := hn; exact h i j e he
      · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]; positivity
    _ = _ := by
      have hA : ∑ i ∈ LA, (wt F.A F.la i:ℝ) = F.A.card := by exact_mod_cast sum_wt F.A F.la
      have hB : ∑ j ∈ LB, (wt F.B F.lb j:ℝ) = F.B.card := by exact_mod_cast sum_wt F.B F.lb
      rw [sum_product]; simp only [← mul_sum,hB,← sum_mul,hA]

/-- Capacity of a separation towards a heavy A line and a light column. -/
theorem Table.heavy_graph (F : Table I J K E) {d n R : ℕ} (hd : F.Caps d) (hn : F.Size n)
    {S : Finset E} (hs : S ⊆ F.M) (hR : 0 < R) (hr : ∀ e∈S,
      R * wt F.C F.x (F.x (F.c e)) ≤ wt F.A F.la (F.la (F.a e))) :
    R * S.card ≤ d*n^2 := by
  have hRp : (0:ℝ) < R := by exact_mod_cast hR
  have hpair (i j : ℙ) (e : E) (he : e ∈ grp S F.pair (i,j)) : ((grp S F.pair (i,j)).card:ℝ) ≤ (d:ℝ)/R * wt F.A F.la i * wt F.B F.lb j := by
    have hh := F.pair_count hd hs he
    have hi : F.la (F.a e) = i := congrArg Prod.fst (mem_filter.mp he).2
    have hr' := hr e (mem_filter.mp he).1
    rw [hi] at hr'
    have h1 : R * (grp S F.pair (i,j)).card ≤ d * wt F.A F.la i * wt F.B F.lb j := by
      calc
        _ ≤ R * (d * wt F.B F.lb j * wt F.C F.x (F.x (F.c e))) := Nat.mul_le_mul_left _ hh
        _ = d * (R * wt F.C F.x (F.x (F.c e))) * wt F.B F.lb j := by ring
        _ ≤ _ := by gcongr
    have h1' : (R:ℝ) * (grp S F.pair (i,j)).card ≤ (d:ℝ) * wt F.A F.la i * wt F.B F.lb j := by exact_mod_cast h1
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hRp,mul_comm]; exact h1'
  have H := F.sum_pairs hs (by positivity) hpair 
  have HH : (R:ℝ) * S.card ≤ d * (n:ℝ)^2 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hRp] at H
    calc
      _ = (S.card:ℝ) * R := mul_comm ..
      _ ≤ _ := H
      _ ≤ _ := by rw [sq,← mul_assoc]; gcongr <;> first | exact hn.1 | exact hn.2.1
  exact_mod_cast HH

end Erdos104.SplitTable
