import Mathlib

/-!
# Nonbipartite square-book counting

A page on the oriented edge `x y` is a length-three detour `y a b x`
returning to `x`. Distinct pages are disjoint in the actual vertex set
(except for the two book anchors); no bipartition is required. `BookFree G r`
means that the width of a book is **at most** `r`.
-/
namespace Erdos713.BookCount
open Finset Fintype SimpleGraph
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
variable {V : Type*} [Fintype V]

/-- Neighbors and common neighbors as explicit filters of the finite vertex set. -/
noncomputable def nbr (G : SimpleGraph V) (x : V) : Finset V := {z | G.Adj x z}
noncomputable def cn (G : SimpleGraph V) (x z : V) : Finset V := {w | G.Adj x w ∧ G.Adj z w}
noncomputable def codeg (G : SimpleGraph V) (x z : V) : ℕ := #(cn G x z)
noncomputable def high (G : SimpleGraph V) (T : ℕ) (x z : V) : Prop := x ≠ z ∧ T < codeg G x z
noncomputable def wing (G : SimpleGraph V) (T : ℕ) (x y : V) : Finset V :=
  {z | G.Adj y z ∧ high G T x z}

/-- Sum on oriented edges; works for natural or real weights. -/
noncomputable def esum {R : Type*} [AddCommMonoid R] (G : SimpleGraph V) (f : V → V → R) : R :=
  ∑ x, ∑ y ∈ nbr G x, f x y
noncomputable def arcCount (G : SimpleGraph V) : ℕ := esum G fun _ _ => 1

@[simp] theorem mem_nbr {G : SimpleGraph V} {x z : V} : z ∈ nbr G x ↔ G.Adj x z := by simp [nbr]
@[simp] theorem mem_cn {G : SimpleGraph V} {x z w : V} : w ∈ cn G x z ↔ G.Adj x w ∧ G.Adj z w := by simp [cn]
@[simp] theorem mem_wing {G : SimpleGraph V} {T : ℕ} {x y z : V} :
    z ∈ wing G T x y ↔ G.Adj y z ∧ high G T x z := by simp [wing]

theorem cn_comm (G : SimpleGraph V) (x z : V) : cn G x z = cn G z x := by simp [cn, and_comm]
theorem codeg_comm (G : SimpleGraph V) (x z : V) : codeg G x z = codeg G z x := congrArg Finset.card (cn_comm G x z)
theorem high_comm (G : SimpleGraph V) (T : ℕ) (x z : V) : high G T x z ↔ high G T z x := by
  simp only [high, codeg_comm G x z]; exact and_congr_left fun _ => ne_comm

theorem nbr_eq_neighborFinset (G : SimpleGraph V) (x : V) : nbr G x = G.neighborFinset x := by
  ext; simp
@[simp] theorem card_nbr (G : SimpleGraph V) (x : V) : #(nbr G x) = G.degree x := by
  rw [nbr_eq_neighborFinset, card_neighborFinset_eq_degree]
theorem arcCount_eq (G : SimpleGraph V) : arcCount G = 2 * #G.edgeFinset := by
  simpa [arcCount, esum] using G.sum_degrees_eq_twice_card_edges

/-- Interior ordered pair of a page on the oriented book spine `x y` is `p`. -/
def Page (G : SimpleGraph V) (x y : V) (p : V × V) : Prop :=
  G.Adj y p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 x ∧ p.1 ≠ x ∧ p.2 ≠ y

/-- Actual vertices, rather than labels in a bipartite double cover. -/
noncomputable def ends (p : V × V) : Finset V := {p.1, p.2}
noncomputable def used (P : Finset (V × V)) : Finset V := P.biUnion ends

/-- A set of pages, no two sharing interior vertices. -/
structure Packing (G : SimpleGraph V) (x y : V) (P : Finset (V × V)) : Prop where
  pages : ∀ p ∈ P, Page G x y p
  sep : (P : Set (V × V)).Pairwise fun p q => Disjoint (ends p) (ends q)

/-- Excludes the book with `r+1` independent pages as a (not necessarily induced) subgraph. -/
def BookFree (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ x y, G.Adj x y → ∀ P, Packing G x y P → #P ≤ r

lemma card_used_le (P : Finset (V × V)) : #(used P) ≤ 2 * #P := by
  calc #(used P) ≤ ∑ p ∈ P, #(ends p) := Finset.card_biUnion_le
       _ ≤ ∑ _p ∈ P, 2 := Finset.sum_le_sum (fun _ _ => Finset.card_le_two)
       _ = _ := by simp [Nat.mul_comm]

lemma Packing.insert {G : SimpleGraph V} {x y : V} {P : Finset (V × V)}
    (hP : Packing G x y P) {p : V × V} (hp : Page G x y p)
    (hd : Disjoint (ends p) (used P)) : Packing G x y (insert p P) := by
  classical
  refine ⟨by simpa using And.intro hp hP.pages, ?_⟩
  rintro a ha b hb hab
  rw [coe_insert] at ha hb
  rcases ha with (rfl|ha) <;> rcases hb with (rfl|hb)
  · exact False.elim (hab rfl)
  · exact hd.mono_right (Finset.subset_biUnion_of_mem ends hb)
  · exact (hd.mono_right (Finset.subset_biUnion_of_mem ends ha)).symm
  · exact hP.sep ha hb hab

lemma notMem_of_free_end {p : V × V} {P : Finset (V × V)} (hd : Disjoint (ends p) (used P)) : p ∉ P := by
  intro h
  have ha : p.1 ∈ ends p := by simp [ends]
  exact (Finset.disjoint_left.mp hd ha) (Finset.mem_biUnion.mpr ⟨p,h,ha⟩)

/-- Greedily realize all the named hubs as disjoint pages, never consuming an unvisited hub. -/
private lemma pack_hubs (G : SimpleGraph V) {x y : V} {T : ℕ} (H : Finset V)
    (hH : H ⊆ wing G T x y ∪ wing G T y x) (hc : 3 * #H + 2 ≤ T)
    (A : Finset V) (hA : A ⊆ H) :
    ∃ P, Packing G x y P ∧ #P = #A ∧ used P ∩ H ⊆ A := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, ⟨by simp, by simp⟩, by simp, by simp [used]⟩
  | @insert z A hz ih =>
    have hAs : A ⊆ H := (Finset.subset_insert z A).trans hA
    have hzH := hA (Finset.mem_insert_self z A)
    obtain ⟨P,hP,heq,hcP⟩ := ih hAs
    let B : Finset V := used P ∪ H ∪ {x,y}
    have hB : #B ≤ T := by
      have hu := card_used_le P
      have hv := Finset.card_union_le (used P) H
      have hw := Finset.card_union_le (used P ∪ H) ({x,y} : Finset V)
      have hs := Finset.card_le_card hAs
      have hxy : #({x,y} : Finset V) ≤ 2 := Finset.card_le_two
      change #((used P ∪ H) ∪ {x,y}) ≤ T
      omega
    have hzU : z ∉ used P := fun h => hz (hcP (mem_inter.mpr ⟨h,hzH⟩))
    have step (w : V) (hw : w ∉ B) (p : V × V) (hep : ends p = {z,w}) (hpp : Page G x y p) :
        ∃ Q, Packing G x y Q ∧ #Q = #(insert z A) ∧ used Q ∩ H ⊆ insert z A := by
      have hn : w ∉ used P ∧ w ∉ H := by simp [B] at hw; tauto
      have hd : Disjoint (ends p) (used P) := by simp [hep,hzU,hn.1]
      have hpc := notMem_of_free_end hd
      refine ⟨insert p P,hP.insert hpp hd,by simp [hpc,hz,heq],?_⟩
      intro a ha
      have ⟨haU,haH⟩ := Finset.mem_inter.mp ha
      simp only [used,biUnion_insert,hep,mem_union, mem_insert,mem_singleton] at haU
      rcases haU with (rfl|rfl)|haU
      · simp
      · exact False.elim (hn.2 haH)
      · exact Finset.mem_insert_of_mem (hcP (mem_inter.mpr ⟨haU,haH⟩))
    rcases Finset.mem_union.mp (hH hzH) with h|h
    · obtain ⟨hzy,hxz,hT⟩ := mem_wing.mp h
      obtain ⟨w,hwC,hwB⟩ := Finset.exists_mem_notMem_of_card_lt_card (hB.trans_lt hT)
      obtain ⟨hxw,hzw⟩ := mem_cn.mp hwC
      have hw : w ≠ y := by intro hx; subst w; exact hwB (by simp [B])
      exact step w hwB (z,w) rfl ⟨hzy,hzw,hxw.symm,Ne.symm hxz,hw⟩
    · obtain ⟨hzx,hyz,hT⟩ := mem_wing.mp h
      obtain ⟨w,hwC,hwB⟩ := Finset.exists_mem_notMem_of_card_lt_card (hB.trans_lt hT)
      obtain ⟨hyw,hzw⟩ := mem_cn.mp hwC
      have hw : w ≠ x := by intro hx; subst w; exact hwB (by simp [B])
      exact step w hwB (w,z) (by simp [ends,Finset.pair_comm]) ⟨hyw,hzw.symm,hzx.symm,hw,Ne.symm hyz⟩

/-- High codegree wings on both ends **combined**, counted by actual distinct vertices. -/
theorem wing_union_le {G : SimpleGraph V} {r T : ℕ} (hf : BookFree G r) (hT : 3 * r + 5 ≤ T)
    {x y : V} (hxy : G.Adj x y) : #(wing G T x y ∪ wing G T y x) ≤ r := by
  classical
  by_contra! h
  obtain ⟨H,hH,hc⟩ := Finset.exists_subset_card_eq h
  obtain ⟨P,hP,heq,_⟩ := pack_hubs G H hH (by omega) H (Subset.rfl)
  have := hf x y hxy P hP
  omega

theorem wing_le {G : SimpleGraph V} {r T : ℕ} (hf : BookFree G r) (hT : 3*r+5 ≤ T)
    {x y : V} (hxy : G.Adj x y) : #(wing G T x y) ≤ r :=
  (Finset.card_le_card Finset.subset_union_left).trans (wing_union_le hf hT hxy)

/-- A small actual-vertex cover for all page interiors through a fixed edge. -/
theorem exists_page_cover {G : SimpleGraph V} {r : ℕ} (hf : BookFree G r) {x y : V}
    (hxy : G.Adj x y) : ∃ C : Finset V, #C ≤ 2*r ∧ ∀ p, Page G x y p → p.1 ∈ C ∨ p.2 ∈ C := by
  classical
  let S : Finset (Finset (V × V)) := {P | Packing G x y P}
  have hS : S.Nonempty := ⟨∅, by simp [S]; exact ⟨by simp, by simp⟩⟩
  obtain ⟨P,hP,hmax⟩ := S.exists_max_image Finset.card hS
  have hPack : Packing G x y P := (mem_filter.mp hP).2
  have hsize := hf x y hxy P hPack
  refine ⟨used P, (card_used_le P).trans (Nat.mul_le_mul_left 2 hsize), ?_⟩
  intro p hp
  by_contra! hN
  have hd : Disjoint (ends p) (used P) := by simp [ends,hN.1,hN.2]
  have hQ : insert p P ∈ S := by simp [S,hPack.insert hp hd]
  have hm := hmax _ hQ
  simp [notMem_of_free_end hd] at hm

noncomputable def thinPages (G : SimpleGraph V) (T : ℕ) (x y : V) : Finset (V × V) :=
  {p | Page G x y p ∧ codeg G x p.1 ≤ T ∧ codeg G y p.2 ≤ T}

@[simp] theorem mem_thinPages {G : SimpleGraph V} {T : ℕ} {x y : V} {p : V × V} :
    p ∈ thinPages G T x y ↔ Page G x y p ∧ codeg G x p.1 ≤ T ∧ codeg G y p.2 ≤ T := by
  simp [thinPages]

/-- Double-thin squares around one oriented edge. A cover vertex may lie in either of the two
roles of a page, hence the `4` even in an ordinary (nonbipartite) host. -/
theorem thinPages_le {G : SimpleGraph V} {r : ℕ} (hf : BookFree G r) (T : ℕ)
    {x y : V} (hxy : G.Adj x y) : #(thinPages G T x y) ≤ 4*r*T := by
  classical
  obtain ⟨C,hC,hCov⟩ := exists_page_cover hf hxy
  let P := thinPages G T x y
  let L (a:V) := {p ∈ P | p.1 = a}
  let R (a:V) := {p ∈ P | p.2 = a}
  have hL (a : V) : #(L a) ≤ T := by
    rcases Finset.eq_empty_or_nonempty (L a) with h|h
    · simp [h]
    obtain ⟨p,hp⟩ := h
    obtain ⟨hp',hpa⟩ := mem_filter.mp hp
    have hT := (mem_thinPages.mp hp').2.1
    rw [hpa] at hT
    refine (Finset.card_le_card_of_injOn Prod.snd (t := cn G x a) ?_ ?_).trans hT
    · intro q hq
      obtain ⟨hq',hqa⟩ := mem_filter.mp hq
      have H := (mem_thinPages.mp hq').1
      exact mem_cn.mpr ⟨H.2.2.1.symm,hqa ▸ H.2.1⟩
    · rintro q hq q' hq' heq
      exact Prod.ext ((mem_filter.mp hq).2.trans (mem_filter.mp hq').2.symm) heq
  have hR (a : V) : #(R a) ≤ T := by
    rcases Finset.eq_empty_or_nonempty (R a) with h|h
    · simp [h]
    obtain ⟨p,hp⟩ := h
    obtain ⟨hp',hpa⟩ := mem_filter.mp hp
    have hT := (mem_thinPages.mp hp').2.2
    rw [hpa] at hT
    refine (Finset.card_le_card_of_injOn Prod.fst (t := cn G y a) ?_ ?_).trans hT
    · intro q hq
      obtain ⟨hq',hqa⟩ := mem_filter.mp hq
      have H := (mem_thinPages.mp hq').1
      exact mem_cn.mpr ⟨H.1,hqa ▸ H.2.1.symm⟩
    · rintro q hq q' hq' heq
      exact Prod.ext heq ((mem_filter.mp hq).2.trans (mem_filter.mp hq').2.symm)
  have sub : P ⊆ C.biUnion (fun a => L a ∪ R a) := by
    intro p hp
    rcases hCov p (mem_thinPages.mp hp).1 with hL|hR
    · exact mem_biUnion.mpr ⟨p.1,hL,mem_union_left _ <| mem_filter.mpr ⟨hp,rfl⟩⟩
    · exact mem_biUnion.mpr ⟨p.2,hR,mem_union_right _ <| mem_filter.mpr ⟨hp,rfl⟩⟩
  calc #P ≤ #(C.biUnion (fun a => L a ∪ R a)) := Finset.card_le_card sub
     _ ≤ ∑ a ∈ C, #(L a ∪ R a) := Finset.card_biUnion_le
     _ ≤ ∑ _a ∈ C, (T+T) := Finset.sum_le_sum fun a _ => (Finset.card_union_le _ _).trans <| Nat.add_le_add (hL a) (hR a)
     _ = #C * (T + T) := by simp
     _ ≤ (2*r)*(T+T) := Nat.mul_le_mul_right _ hC
     _ = 4*r*T := by ring

/-- Good `x y z` wedges have distinct, nonfat endpoints and no double-thin squares on their other
common neighbors. -/
def Good (G : SimpleGraph V) (T : ℕ) (x y z : V) : Prop :=
  x ≠ z ∧ codeg G x z ≤ T ∧ ∀ w ∈ cn G x z, w ≠ y → T < codeg G y w

noncomputable def bad (G : SimpleGraph V) (T : ℕ) (x y : V) : Finset V :=
  {z ∈ nbr G y | ¬ Good G T x y z}

theorem bad_le {G : SimpleGraph V} {r T : ℕ} (hf : BookFree G r) (hT : 3*r+5 ≤ T)
    {x y : V} (hxy : G.Adj x y) : #(bad G T x y) ≤ 1+r+4*r*T := by
  classical
  let P := thinPages G T x y
  have sub : bad G T x y ⊆ ({x} ∪ wing G T x y ∪ P.image Prod.fst) := by
    intro z hz
    obtain ⟨hyz,hb⟩ := mem_filter.mp hz
    have hyz := mem_nbr.mp hyz
    by_cases heq : x = z
    · subst z; simp
    by_cases hfat : T < codeg G x z
    · exact mem_union_left _ <| mem_union_right _ <| mem_wing.mpr ⟨hyz,heq,hfat⟩
    have hn : ¬∀ w ∈ cn G x z, w ≠ y → T < codeg G y w :=
      fun h => hb ⟨heq, Nat.le_of_not_gt hfat, h⟩
    push Not at hn
    obtain ⟨w,hcw,hwy,hwthin⟩ := hn
    obtain ⟨hxw,hzw⟩ := mem_cn.mp hcw
    exact mem_union_right _ <| mem_image.mpr ⟨(z,w),mem_thinPages.mpr
      ⟨⟨hyz,hzw,hxw.symm,Ne.symm heq,hwy⟩,Nat.le_of_not_gt hfat,hwthin⟩,rfl⟩
  calc #(bad G T x y) ≤ #({x} ∪ wing G T x y ∪ P.image Prod.fst) := Finset.card_le_card sub
       _ ≤ #({x} : Finset V) + #(wing G T x y) + #P := by
         have h := Finset.card_union_le ({x} ∪ wing G T x y) (P.image Prod.fst)
         have h₂ := Finset.card_union_le ({x} : Finset V) (wing G T x y)
         have h₃ := Finset.card_image_le (f := Prod.fst) (s := P)
         omega
       _ ≤ _ := by simp only [card_singleton]; gcongr; exact wing_le hf hT hxy; exact thinPages_le hf T hxy

/-- Every noncentral common neighbor of the endpoints of a good wedge is a fat partner of its
middle vertex and belongs to the indicated fat wing. -/
theorem Good.other_subset {G : SimpleGraph V} {T : ℕ} {x y z : V} (hg : Good G T x y z) :
    (cn G x z).erase y ⊆ wing G T y x := by
  intro w hw
  obtain ⟨hwy,hcn⟩ := mem_erase.mp hw
  exact mem_wing.mpr ⟨(mem_cn.mp hcn).1,Ne.symm hwy,hg.2.2 w hcn hwy⟩

theorem Good.codeg_le {G : SimpleGraph V} {T : ℕ} {x y z : V} (hg : Good G T x y z)
    (hxy : G.Adj x y) (hyz : G.Adj y z) : codeg G x z ≤ 1 + #(wing G T y x) := by
  have hy : y ∈ cn G x z := mem_cn.mpr ⟨hxy,hyz.symm⟩
  have h := Finset.card_le_card hg.other_subset
  have h' := Finset.card_erase_add_one hy
  change #(cn G x z) ≤ _
  omega

section Algebra
variable {R : Type*} [AddCommMonoid R]

theorem esum_eq (G : SimpleGraph V) (f : V → V → R) :
    esum G f = ∑ x, ∑ y, if G.Adj x y then f x y else 0 := by simp only [esum,nbr,sum_filter]

theorem esum_comm (G : SimpleGraph V) (f : V → V → R) : esum G (fun x y => f y x) = esum G f := by
  rw [esum_eq,esum_eq,sum_comm]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
  rw [G.adj_comm y x]

theorem esum_add (G : SimpleGraph V) (f g : V → V → R) :
    esum G (fun x y => f x y + g x y) = esum G f + esum G g := by simp only [esum,sum_add_distrib]
end Algebra

theorem esum_const (G : SimpleGraph V) (k : ℕ) : esum G (fun _ _ => k) = k * arcCount G := by
  simp only [arcCount, esum, sum_const, nsmul_eq_mul, mul_one, ← sum_mul]; exact Nat.mul_comm _ _

theorem esum_mul_left (G : SimpleGraph V) (f : V → V → ℕ) (k : ℕ) :
    esum G (fun x y => k * f x y) = k * esum G f := by simp only [esum, ← mul_sum]

theorem esum_mono {G : SimpleGraph V} {f g : V → V → ℕ} (h : ∀ x y, G.Adj x y → f x y ≤ g x y) :
    esum G f ≤ esum G g :=
  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy => h x y (mem_nbr.mp hy)

local notation:max "I" p:max => (if p then 1 else (0:ℕ))

/-- Double-count heavy endpoint wedges. -/
theorem esum_wing_eq (G : SimpleGraph V) (T : ℕ) :
    esum G (fun x y => #(wing G T x y)) = ∑ x, ∑ z, if high G T x z then codeg G x z else 0 := by
  classical
  rw [esum_eq]; apply Finset.sum_congr rfl; intro x _
  have row (y : V) : (if G.Adj x y then #(wing G T x y) else 0) =
      ∑ z, if high G T x z then I (G.Adj x y ∧ G.Adj z y) else 0 := by
    simp only [wing,card_filter]
    by_cases h : G.Adj x y
    · simp only [h,true_and,ite_true]; apply Finset.sum_congr rfl; intro z _
      rw [G.adj_comm y z]; split_ifs <;> tauto
    · simp [h]
  simp_rw [row]; rw [sum_comm]; apply Finset.sum_congr rfl; intro z _
  by_cases h : high G T x z <;> simp only [h,ite_true,ite_false,sum_const_zero,codeg,cn,card_filter]

/-- `T` times the number of heavy adjacent ordered pairs is bounded by the total fat-wing mass. -/
theorem heavy_arcs_le (G : SimpleGraph V) (T : ℕ) :
    T * esum G (fun x z => I (high G T x z)) ≤ esum G (fun x y => #(wing G T x y)) := by
  rw [esum_eq,esum_wing_eq,mul_sum]
  apply Finset.sum_le_sum; intro x _; rw [mul_sum]; apply Finset.sum_le_sum; intro z _
  by_cases h : high G T x z <;> by_cases e : G.Adj x z <;> simp [h,e]
  exact h.2.le

/-- Charging each overlap through the other two sides of the triangle. This is the only
error specific to ordinary graphs as opposed to bipartite hosts. -/
private lemma charge_overlap {G : SimpleGraph V} {r T : ℕ} (hf : BookFree G r) (hT : 3*r+5 ≤ T) :
    esum G (fun x y => #(wing G T x y ∩ wing G T y x)) ≤ r * esum G (fun x z => I (high G T x z)) := by
  classical
  rw [esum_eq,esum_eq,mul_sum]; apply Finset.sum_le_sum; intro x _
  have row (y : V) : (if G.Adj x y then #(wing G T x y ∩ wing G T y x) else 0) =
      ∑ z, if G.Adj x z ∧ high G T x z then I (G.Adj y z ∧ G.Adj x y ∧ high G T z y) else 0 := by
    have hh : (wing G T x y ∩ wing G T y x) = ({z | (G.Adj y z ∧ high G T x z) ∧ (G.Adj x z ∧ high G T y z)} : Finset V) := by
      ext z; simp
    rw [hh,card_filter]
    by_cases e : G.Adj x y
    · simp only [e,ite_true, true_and]; apply Finset.sum_congr rfl; intro z _
      rw [high_comm G T y z]; split_ifs <;> tauto
    · simp [e]
  simp_rw [row]; rw [sum_comm,mul_sum]; apply Finset.sum_le_sum; intro z _
  by_cases h : G.Adj x z ∧ high G T x z
  · simp only [if_pos h, if_pos h.1, if_pos h.2,mul_one,← card_filter]
    refine (Finset.card_le_card (t := wing G T z x) ?_).trans (wing_le hf hT h.1.symm)
    exact fun y hy => mem_wing.mpr (mem_filter.mp hy).2.2
  · by_cases e : G.Adj x z
    · have nh : ¬high G T x z := fun ht => h ⟨e,ht⟩; simp only [if_neg h, if_pos e, if_neg nh, sum_const_zero, mul_zero, le_rfl]
    · simp only [if_neg e, if_neg h, sum_const_zero, mul_zero, le_rfl]

/-- For arc-weighted sums over the ambient graph, the intersection of the two fat wings costs
`r²/T` times the number of arcs. No regularity or bipartiteness assumption. -/
theorem overlap_le {G : SimpleGraph V} {r T : ℕ} (hf : BookFree G r) (hT : 3*r+5 ≤ T) :
    T * esum G (fun x y => #(wing G T x y ∩ wing G T y x)) ≤ r^2 * arcCount G := by
  have htotal : esum G (fun x y => #(wing G T x y)) ≤ r * arcCount G := by
    rw [← esum_const]; exact esum_mono (fun _ _ => wing_le hf hT)
  calc _ ≤ T * (r * esum G (fun x z => I (high G T x z))) := Nat.mul_le_mul_left _ (charge_overlap hf hT)
       _ = r * (T * esum G (fun x z => I (high G T x z))) := by ring
       _ ≤ r * (r * arcCount G) := Nat.mul_le_mul_left _ ((heavy_arcs_le G T).trans htotal)
       _ = _ := by ring

/-- Sharp mean fat-wing bound with the finite threshold error. -/
theorem total_wing_le {G : SimpleGraph V} {r T : ℕ} (hf : BookFree G r) (hT : 3*r+5 ≤ T) :
    2 * T * esum G (fun x y => #(wing G T x y)) ≤ (T*r+r^2) * arcCount G := by
  let W := wing G T
  have h (x y : V) (e : G.Adj x y) : #(W x y) + #(W y x) ≤ r + #(W x y ∩ W y x) := by
    rw [← Finset.card_union_add_card_inter]; exact Nat.add_le_add_right (wing_union_le hf hT e) _
  have hs := esum_mono h
  rw [esum_add,esum_add,esum_comm G (fun x y => #(W x y)),esum_const] at hs
  have hO := overlap_le hf hT
  change T * esum G (fun x y => #(W x y ∩ W y x)) ≤ _ at hO
  calc 2 * T * esum G (fun x y => #(W x y)) = T * (esum G (fun x y => #(W x y)) + esum G (fun x y => #(W x y))) := by ring
       _ ≤ T * (r * arcCount G + esum G (fun x y => #(W x y ∩ W y x))) := Nat.mul_le_mul_left _ hs
       _ ≤ (T*r+r^2) * arcCount G := by rw [Nat.mul_add, Nat.add_mul]; nlinarith only [hO]

theorem total_bad_le {G : SimpleGraph V} {r T : ℕ} (hf : BookFree G r) (hT : 3*r+5 ≤ T) :
    esum G (fun x y => #(bad G T x y)) ≤ (1+r+4*r*T) * arcCount G := by
  rw [← esum_const]; exact esum_mono (fun _ _ => bad_le hf hT)

end
end Erdos713.BookCount
