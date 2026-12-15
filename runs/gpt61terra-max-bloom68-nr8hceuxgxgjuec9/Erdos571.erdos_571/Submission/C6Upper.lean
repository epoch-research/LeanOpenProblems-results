import Mathlib

/-!
# An elementary upper bound for the six-cycle extremal number

A pair is light if it has at most four common neighbors.  In a C₆-free
simple graph the heavy pairs inside any one neighborhood form a matching.
We use this observation to count light three-edge paths.
-/

open Finset Asymptotics Filter
open scoped BigOperators Classical

namespace E571C6Upper

abbrev C6 : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6

/-- Six pairwise distinct vertices joined cyclically yield a copy of C₆. -/
theorem no_hexagon {V : Type*} (G : SimpleGraph V) (hfree : C6.Free G)
    (a b c d e f : V) (hdist : [a,b,c,d,e,f].Nodup)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a) : False := by
  apply hfree
  refine ⟨⟨⟨![a,b,c,d,e,f], ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact hab | exact hab.symm | exact hbc | exact hbc.symm |
        exact hcd | exact hcd.symm | exact hde | exact hde.symm |
        exact hef | exact hef.symm | exact hfa | exact hfa.symm |
        exact False.elim ((by decide : ¬ C6.Adj _ _) hij)
  · intro i j hij
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, not_or, and_true] at hdist
    fin_cases i <;> fin_cases j <;> simp_all

section Finite

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The (finite) common-neighborhood of two vertices. -/
noncomputable def common (x y : V) : Finset V :=
  G.neighborFinset x ∩ G.neighborFinset y

@[simp] theorem mem_common {x y z : V} :
    z ∈ common G x y ↔ G.Adj x z ∧ G.Adj y z := by
  simp [common]

/-- A light pair is supported by at most four two-edge walks. -/
noncomputable def Light (x y : V) : Prop := #(common G x y) ≤ 4

lemma light_comm (x y : V) : Light G x y ↔ Light G y x := by
  simp [Light, common, Finset.inter_comm]

/-- The common-neighborhood of a light pair, or the empty set otherwise. -/
noncomputable def lightCommon (x y : V) : Finset V :=
  if Light G x y then common G x y else ∅

theorem card_lightCommon_le (x y : V) : #(lightCommon G x y) ≤ 4 := by
  by_cases h : Light G x y
  · rw [lightCommon, if_pos h]
    exact h
  · simp [lightCommon, h]

@[simp] theorem mem_lightCommon {x y z : V} :
    z ∈ lightCommon G x y ↔ Light G x y ∧ G.Adj x z ∧ G.Adj y z := by
  by_cases h : Light G x y <;> simp [lightCommon, h]

/-- In a C₆-free graph, two heavy pairs lying in one neighborhood cannot
    share a vertex. -/
theorem no_heavy_fork (hfree : C6.Free G) {v x y z : V}
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvz : G.Adj v z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxyheavy : ¬ Light G x y) (hxzheavy : ¬ Light G x z) : False := by
  have hxycard : 5 ≤ #(common G x y) := by
    dsimp only [Light] at hxyheavy
    omega
  have hxzcard : 5 ≤ #(common G x z) := by
    dsimp only [Light] at hxzheavy
    omega
  have hsmall₁ : #({v,z} : Finset V) < #(common G x y) := by
    have h : #({v,z} : Finset V) ≤ 2 := by
      calc
        _ ≤ #({z} : Finset V) + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    omega
  obtain ⟨a, ha, haout⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall₁
  have ha' := (mem_common G).mp ha
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at haout
  have hav : a ≠ v := haout.1
  have haz : a ≠ z := by simpa using haout.2
  have hsmall₂ : #({v,y,a} : Finset V) < #(common G x z) := by
    have h : #({v,y,a} : Finset V) ≤ 3 := by
      calc
        _ ≤ #({y,a} : Finset V) + 1 := Finset.card_insert_le _ _
        _ ≤ (#({a} : Finset V) + 1) + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    omega
  obtain ⟨c, hc, hcout⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall₂
  have hc' := (mem_common G).mp hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcout
  have hcv : c ≠ v := hcout.1
  have hcy : c ≠ y := by simpa using hcout.2.1
  have hca : c ≠ a := by simpa using hcout.2.2
  have hdist : [y,a,x,c,z,v].Nodup := by
    have hvxne := hvx.ne
    have hvyne := hvy.ne
    have hvzne := hvz.ne
    have hax := ha'.1.ne
    have hay := ha'.2.ne
    have hcx := hc'.1.ne
    have hcz := hc'.2.ne
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, not_or, and_true]
    aesop
  exact no_hexagon G hfree y a x c z v hdist ha'.2 ha'.1.symm hc'.1 hc'.2.symm hvz.symm hvy

/-- For a fixed edge `v-w`, at most one other neighbor of `v` forms a
    heavy pair with `w`. -/
theorem card_heavy_partners_le_one (hfree : C6.Free G) {v w : V}
    (hvw : G.Adj v w) :
    #(((G.neighborFinset v).erase w).filter fun x => ¬ Light G x w) ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx z hz
  have hx₀ := Finset.mem_filter.mp hx
  have hz₀ := Finset.mem_filter.mp hz
  have hx₁ := Finset.mem_erase.mp hx₀.1
  have hz₁ := Finset.mem_erase.mp hz₀.1
  by_contra hxz
  have hwx : ¬ Light G w x := fun h => hx₀.2 ((light_comm G w x).mp h)
  have hwz : ¬ Light G w z := fun h => hz₀.2 ((light_comm G w z).mp h)
  exact no_heavy_fork G hfree hvw ((G.mem_neighborFinset v x).mp hx₁.2)
    ((G.mem_neighborFinset v z).mp hz₁.2) hx₁.1.symm hz₁.1.symm hxz hwx hwz

/-- A neighbor of `v` different from `w` which forms a light pair with `w`. -/
noncomputable def choices (v w : V) : Finset V :=
  ((G.neighborFinset v).erase w).filter fun x => Light G x w

@[simp] theorem mem_choices {v w x : V} :
    x ∈ choices G v w ↔ G.Adj v x ∧ x ≠ w ∧ Light G x w := by
  simp [choices, and_comm, and_left_comm, and_assoc]

/-- At most the vertex `w` and one heavy partner have to be removed. -/
theorem degree_le_card_choices_add_two (hfree : C6.Free G) {v w : V}
    (hvw : G.Adj v w) : G.degree v ≤ #(choices G v w) + 2 := by
  have hsplit : #(choices G v w) +
      #(((G.neighborFinset v).erase w).filter fun x => ¬ Light G x w) =
      #((G.neighborFinset v).erase w) := by
    exact Finset.card_filter_add_card_filter_not (fun x => Light G x w)
  have hbad := card_heavy_partners_le_one G hfree hvw
  have hmem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hvw
  have herase : #((G.neighborFinset v).erase w) + 1 = G.degree v := by
    simpa only [G.card_neighborFinset_eq_degree] using Finset.card_erase_add_one hmem
  omega

/-- An oriented simple three-edge path whose two constituent two-paths are light. -/
noncomputable def Good (x a b y : V) : Prop :=
  G.Adj x a ∧ G.Adj a b ∧ G.Adj b y ∧
    x ≠ b ∧ y ≠ a ∧ x ≠ y ∧ Light G x b ∧ Light G y a

/-- Any two simple three-edge paths with the same endpoints intersect at an
    internal vertex, or their union would be a six-cycle. -/
theorem good_paths_intersect (hfree : C6.Free G) {x y a b c d : V}
    (hp : Good G x a b y) (hq : Good G x c d y) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  rcases hp with ⟨hxa, hab, hby, hxb, hya, hxy, _, _⟩
  rcases hq with ⟨hxc, hcd, hdy, hxd, hyc, _, _, _⟩
  by_contra hdisj
  push Not at hdisj
  rcases hdisj with ⟨hac, had, hbc, hbd⟩
  have hdist : [x,a,b,y,d,c].Nodup := by
    have hxane := hxa.ne
    have habne := hab.ne
    have hbyne := hby.ne
    have hxcne := hxc.ne
    have hcdne := hcd.ne
    have hdyne := hdy.ne
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, not_or, and_true]
    aesop
  exact no_hexagon G hfree x a b y d c hdist hxa hab hby hdy.symm hcd.symm hxc.symm

/-- Internal vertices of good paths with the given ordered endpoints. -/
noncomputable def paths (p : V × V) : Finset (V × V) :=
  Finset.univ.filter fun m => Good G p.1 m.1 m.2 p.2

/-- Ordered endpoints of good paths with the given ordered middle edge. -/
noncomputable def middlePaths (m : V × V) : Finset (V × V) :=
  Finset.univ.filter fun p => Good G p.1 m.1 m.2 p.2

@[simp] theorem mem_paths {x y a b : V} :
    (a,b) ∈ paths G (x,y) ↔ Good G x a b y := by simp [paths]

@[simp] theorem mem_middlePaths {x y a b : V} :
    (x,y) ∈ middlePaths G (a,b) ↔ Good G x a b y := by simp [middlePaths]

/-- At most sixteen light paths have any prescribed ordered endpoints. -/
theorem card_paths_le_sixteen (hfree : C6.Free G) (x y : V) :
    #(paths G (x,y)) ≤ 16 := by
  by_cases hempty : (paths G (x,y)).Nonempty
  · obtain ⟨⟨a,b⟩, href⟩ := hempty
    have href' : Good G x a b y := (mem_paths G).mp href
    let A := (lightCommon G a y).image fun d => (a,d)
    let B := (lightCommon G b y).image fun d => (b,d)
    let C := (lightCommon G x a).image fun c => (c,a)
    let D := (lightCommon G x b).image fun c => (c,b)
    have hA : #A ≤ 4 := Finset.card_image_le.trans (card_lightCommon_le G a y)
    have hB : #B ≤ 4 := Finset.card_image_le.trans (card_lightCommon_le G b y)
    have hC : #C ≤ 4 := Finset.card_image_le.trans (card_lightCommon_le G x a)
    have hD : #D ≤ 4 := Finset.card_image_le.trans (card_lightCommon_le G x b)
    have hsub : paths G (x,y) ⊆ A ∪ B ∪ C ∪ D := by
      intro ⟨c,d⟩ hc
      have hc' : Good G x c d y := (mem_paths G).mp hc
      have hmeet := good_paths_intersect G hfree href' hc'
      rcases hc' with ⟨hxc, hcd, hdy, _, _, _, hxd, hyc⟩
      rcases hmeet with h | h | h | h
      · subst c
        have hd : d ∈ lightCommon G a y := (mem_lightCommon G).mpr
          ⟨(light_comm G y a).mp hyc, hcd, hdy.symm⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨d, hd, rfl⟩)))
      · subst d
        have hc : c ∈ lightCommon G x a := (mem_lightCommon G).mpr
          ⟨hxd, hxc, hcd.symm⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨c, hc, rfl⟩))
      · subst c
        have hd : d ∈ lightCommon G b y := (mem_lightCommon G).mpr
          ⟨(light_comm G y b).mp hyc, hcd, hdy.symm⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨d, hd, rfl⟩)))
      · subst d
        have hc : c ∈ lightCommon G x b := (mem_lightCommon G).mpr
          ⟨hxd, hxc, hcd.symm⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
    have hu₁ := Finset.card_union_le A B
    have hu₂ := Finset.card_union_le (A ∪ B) C
    have hu₃ := Finset.card_union_le (A ∪ B ∪ C) D
    have hu : #(A ∪ B ∪ C ∪ D) ≤ 16 := by omega
    exact (Finset.card_le_card hsub).trans hu
  · have hz : paths G (x,y) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    simp [hz]

/-- Possible endpoint pairs for a fixed middle edge, with the diagonal removed. -/
noncomputable def extensions (a b : V) : Finset (V × V) :=
  (choices G a b ×ˢ choices G b a) \ ((choices G a b).image fun x => (x,x))

/-- Every such extension is a good path. -/
theorem extensions_subset_middlePaths {a b : V} (hab : G.Adj a b) :
    extensions G a b ⊆ middlePaths G (a,b) := by
  intro ⟨x,y⟩ hxy
  obtain ⟨hprod, hnondiag⟩ := Finset.mem_sdiff.mp hxy
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
  have hx' := (mem_choices G).mp hx
  have hy' := (mem_choices G).mp hy
  have hne : x ≠ y := by
    intro h
    subst y
    exact hnondiag (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  apply (mem_middlePaths G).mpr
  exact ⟨hx'.1.symm, hab, hy'.1, hx'.2.1, hy'.2.1, hne, hx'.2.2, hy'.2.2⟩

/-- A graph of minimum degree `d ≥ 3` has many good paths through each edge. -/
theorem middlePaths_lower (hfree : C6.Free G) (d : ℕ) (hd : 3 ≤ d)
    (hmin : ∀ v, d ≤ G.degree v) {a b : V} (hab : G.Adj a b) :
    (d-2) * (d-3) ≤ #(middlePaths G (a,b)) := by
  let A := choices G a b
  let B := choices G b a
  let D := A.image fun x => (x,x)
  let S := A ×ˢ B \ D
  have hA : d-2 ≤ #A := by
    have hh := degree_le_card_choices_add_two G hfree hab
    have hm := hmin a
    dsimp only [A]
    omega
  have hB : d-3+1 ≤ #B := by
    have hh := degree_le_card_choices_add_two G hfree hab.symm
    have hm := hmin b
    dsimp only [B]
    omega
  have hdiag : #D ≤ #A := Finset.card_image_le
  have hcount : #A * #B ≤ #S + #D := by
    simpa only [S, Finset.card_product] using
      (Finset.card_le_card_sdiff_add_card (s := A ×ˢ B) (t := D))
  have hprod := Nat.mul_le_mul_left #A hB
  rw [Nat.mul_add, Nat.mul_one] at hprod
  have hprod' := Nat.mul_le_mul_right (d-3) hA
  have hS : (d-2) * (d-3) ≤ #S := by omega
  have hsub : S ⊆ middlePaths G (a,b) := extensions_subset_middlePaths G hab
  exact hS.trans (Finset.card_le_card hsub)

/-- The two ways of indexing the same finite set of good paths agree. -/
theorem sum_middlePaths_eq_sum_paths :
    (∑ m : V × V, #(middlePaths G m)) = ∑ p : V × V, #(paths G p) := by
  simp only [middlePaths, paths, Finset.card_filter]
  exact Finset.sum_comm

set_option maxHeartbeats 1000000 in
/-- A minimum-degree lower count and an endpoint upper count. -/
theorem min_degree_path_count (hfree : C6.Free G) (d : ℕ) (hd : 3 ≤ d)
    (hmin : ∀ v, d ≤ G.degree v) :
    Fintype.card V * d * ((d-2) * (d-3)) ≤ 16 * (Fintype.card V)^2 := by
  let k := (d-2) * (d-3)
  have hlocal (a : V) : G.degree a * k ≤ ∑ b : V, #(middlePaths G (a,b)) := by
    calc
      _ = ∑ b ∈ G.neighborFinset a, k := by simp [G.card_neighborFinset_eq_degree]
      _ ≤ ∑ b ∈ G.neighborFinset a, #(middlePaths G (a,b)) := by
        apply Finset.sum_le_sum
        intro b hb
        exact middlePaths_lower G hfree d hd hmin ((G.mem_neighborFinset a b).mp hb)
      _ ≤ ∑ b : V, #(middlePaths G (a,b)) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hdegrees : Fintype.card V * d ≤ ∑ a : V, G.degree a := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun a _ => hmin a)
  have hlower : Fintype.card V * d * k ≤ ∑ m : V × V, #(middlePaths G m) := by
    calc
      _ ≤ (∑ a : V, G.degree a) * k := Nat.mul_le_mul_right k hdegrees
      _ = ∑ a : V, G.degree a * k := by rw [Finset.sum_mul]
      _ ≤ ∑ a : V, ∑ b : V, #(middlePaths G (a,b)) :=
        Finset.sum_le_sum (fun a _ => hlocal a)
      _ = ∑ m : V × V, #(middlePaths G m) := by rw [Fintype.sum_prod_type]
  have hupper : (∑ p : V × V, #(paths G p)) ≤ 16 * (Fintype.card V)^2 := by
    calc
      _ ≤ ∑ _p : V × V, 16 := by
        apply Finset.sum_le_sum
        rintro ⟨x,y⟩ _
        exact card_paths_le_sixteen G hfree x y
      _ = _ := by simp [Fintype.card_prod, pow_two, mul_comm]
  rw [sum_middlePaths_eq_sum_paths G] at hlower
  exact hlower.trans hupper

/-- For a nonempty C₆-free graph, minimum degree `d ≥ 6` satisfies `d³ ≤ 64n`. -/
theorem min_degree_cube_le [Nonempty V] (hfree : C6.Free G) (d : ℕ) (hd : 6 ≤ d)
    (hmin : ∀ v, d ≤ G.degree v) : d^3 ≤ 64 * Fintype.card V := by
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hcount := min_degree_path_count G hfree d (by omega) hmin
  have hcancel : d * ((d-2) * (d-3)) ≤ 16 * Fintype.card V := by
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card V) ?_ hn
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hcount
  have h2 : d ≤ 2*(d-2) := by omega
  have h3 : d ≤ 2*(d-3) := by omega
  calc
    d^3 = d * (d*d) := by ring
    _ ≤ d * ((2*(d-2)) * (2*(d-3))) :=
      Nat.mul_le_mul_left d (Nat.mul_le_mul h2 h3)
    _ = 4 * (d * ((d-2) * (d-3))) := by ring
    _ ≤ 4 * (16 * Fintype.card V) := Nat.mul_le_mul_left 4 hcancel
    _ = 64 * Fintype.card V := by ring

/-- A universal degree threshold for C₆-free graphs on at most `n` vertices. -/
def lowDegreeBound (n : ℕ) : ℕ := Nat.nthRoot 3 (64*n) + 5

/-- Any C₆-free graph with an edge has a low-degree non-isolated vertex. -/
theorem exists_low_degree_in_support (hfree : C6.Free G) (hs : G.support.Nonempty) :
    ∃ v ∈ G.support, G.degree v ≤ lowDegreeBound (Fintype.card V) := by
  obtain ⟨v, hv⟩ := hs
  let : Nonempty G.support := ⟨⟨v,hv⟩⟩
  by_contra hnone
  have hmin : ∀ w : G.support,
      lowDegreeBound (Fintype.card V) + 1 ≤ (G.induce G.support).degree w := by
    intro w
    have hnot : ¬ G.degree w.1 ≤ lowDegreeBound (Fintype.card V) :=
      fun h => hnone ⟨w.1, w.2, h⟩
    rw [G.degree_induce_support]
    omega
  have hfree' : C6.Free (G.induce G.support) := by
    intro hc
    exact hfree (hc.trans ⟨SimpleGraph.Copy.induce G G.support⟩)
  have hdegree : 6 ≤ lowDegreeBound (Fintype.card V) + 1 := by
    dsimp [lowDegreeBound]
    omega
  have hcube := min_degree_cube_le (G.induce G.support) hfree'
    (lowDegreeBound (Fintype.card V) + 1) hdegree hmin
  have hcard : Fintype.card G.support ≤ Fintype.card V := Fintype.card_subtype_le _
  have hroot : lowDegreeBound (Fintype.card V) + 1 ≤ Nat.nthRoot 3 (64*Fintype.card V) := by
    apply (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
    exact hcube.trans (Nat.mul_le_mul_left 64 hcard)
  dsimp [lowDegreeBound] at hroot
  omega

set_option maxHeartbeats 1000000 in
/-- Deleting one low-degree vertex at a time turns a hereditary degree bound
    into an edge bound. Isolated vertices are ignored. -/
theorem edges_le_of_low_degree (k : ℕ)
    (hlow : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G → H.support.Nonempty →
      ∃ v ∈ H.support, H.degree v ≤ k) :
    #G.edgeFinset ≤ k * Fintype.card V := by
  classical
  have haux : ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G →
      #H.edgeFinset = m → #H.edgeFinset ≤ k * Fintype.card H.support := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro H inst hle he
      by_cases hs : H.support.Nonempty
      · obtain ⟨v, hv, hd⟩ := hlow H hle hs
        let J := H.deleteIncidenceSet v
        have hJle : J ≤ G := (H.deleteIncidenceSet_le v).trans hle
        have hedges : #J.edgeFinset = #H.edgeFinset - H.degree v :=
          H.card_edgeFinset_deleteIncidenceSet v
        have hdpos : 0 < H.degree v := (H.degree_pos_iff_mem_support v).mpr hv
        have hdle : H.degree v ≤ #H.edgeFinset := H.degree_le_card_edgeFinset v
        have hJlt : #J.edgeFinset < m := by omega
        have hrec := ih #J.edgeFinset hJlt J hJle rfl
        have hdrop : Fintype.card J.support ≤ Fintype.card H.support - 1 :=
          H.card_support_deleteIncidenceSet hv
        have hpos : 0 < Fintype.card H.support := Fintype.card_pos_iff.mpr ⟨⟨v,hv⟩⟩
        have hdrop' : Fintype.card J.support + 1 ≤ Fintype.card H.support := by omega
        calc
          #H.edgeFinset = #J.edgeFinset + H.degree v := by omega
          _ ≤ k * Fintype.card J.support + k := Nat.add_le_add hrec hd
          _ = k * (Fintype.card J.support + 1) := by ring
          _ ≤ k * Fintype.card H.support := Nat.mul_le_mul_left k hdrop'
      · have hempty : H.support = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
        have hH : H = ⊥ := H.support_eq_bot_iff.mp hempty
        subst H
        simp
  exact (haux #G.edgeFinset G le_rfl rfl).trans
    (Nat.mul_le_mul_left k (Fintype.card_subtype_le _))

/-- All C₆-free graphs on n vertices have at most `n (∛(64n)+5)` edges. -/
theorem edges_le_threshold (hfree : C6.Free G) :
    #G.edgeFinset ≤ lowDegreeBound (Fintype.card V) * Fintype.card V := by
  apply edges_le_of_low_degree G (lowDegreeBound (Fintype.card V))
  intro H inst hle hs
  have hfree' : C6.Free H := fun hc => hfree (hc.trans (SimpleGraph.IsContained.of_le hle))
  exact exists_low_degree_in_support H hfree' hs

/-- A polynomial edge bound, valid also for the empty vertex type. -/
theorem edges_cube_le (hfree : C6.Free G) :
    (#G.edgeFinset)^3 ≤ 1728 * (Fintype.card V)^4 := by
  let n := Fintype.card V
  let r := Nat.nthRoot 3 (64*n)
  have hbound : #G.edgeFinset ≤ lowDegreeBound n * n := edges_le_threshold G hfree
  by_cases hn : n = 0
  · have hedges : #G.edgeFinset = 0 := by
      simpa only [hn, Nat.mul_zero, Nat.le_zero] using hbound
    simp [hedges]
  · have hnpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hr : 4 ≤ r := by
      apply (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
      dsimp [r]
      norm_num
      omega
    have ht : lowDegreeBound n ≤ 3*r := by
      dsimp only [lowDegreeBound]
      omega
    have he : #G.edgeFinset ≤ 3*r*n :=
      hbound.trans (Nat.mul_le_mul_right n ht)
    have hroot : r^3 ≤ 64*n := Nat.pow_nthRoot_le (.inl (by decide : 3 ≠ 0))
    calc
      (#G.edgeFinset)^3 ≤ (3*r*n)^3 := Nat.pow_le_pow_left he 3
      _ = 27*n^3*r^3 := by ring
      _ ≤ 27*n^3*(64*n) := Nat.mul_le_mul_left _ hroot
      _ = 1728*n^4 := by ring






end Finite

/-- The six-cycle has an edge. -/
theorem C6_ne_bot : C6 ≠ ⊥ := by
  intro h
  have h01 : C6.Adj (0 : Fin 6) 1 := by decide
  simp [h] at h01

/-- The polynomial bound for the actual extremal number. -/
theorem extremalNumber_cube_le (n : ℕ) :
    (SimpleGraph.extremalNumber n C6)^3 ≤ 1728 * n^4 := by
  classical
  obtain ⟨G, _, hG⟩ := SimpleGraph.exists_isExtremal_free (V := Fin n) C6_ne_bot
  have h := edges_cube_le G hG.1
  have he := SimpleGraph.card_edgeFinset_of_isExtremal_free hG
  simpa only [Fintype.card_fin, he] using h

/-- The standard all-n extremal upper estimate, with explicit constant 12. -/
theorem extremalNumber_le_rpow_four_thirds (n : ℕ) :
    (SimpleGraph.extremalNumber n C6 : ℝ) ≤
      12 * (n : ℝ) ^ ((4 : ℝ) / 3) := by
  have hpoly : (SimpleGraph.extremalNumber n C6 : ℝ)^3 ≤ 1728 * (n : ℝ)^4 := by
    exact_mod_cast extremalNumber_cube_le n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : ((n : ℝ) ^ ((4 : ℝ) / 3))^3 = (n : ℝ)^4 := by
    rw [← Real.rpow_mul_natCast hn (4/3) 3]
    norm_num [Real.rpow_natCast]
  have hrpow : 0 ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := Real.rpow_nonneg hn _
  have htarget : (12 * (n : ℝ) ^ ((4 : ℝ) / 3))^3 = 1728 * (n : ℝ)^4 := by
    rw [mul_pow, hpow]
    norm_num
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _)
    (show 0 ≤ 12 * (n : ℝ) ^ ((4 : ℝ) / 3) by positivity)
    (by decide : 3 ≠ 0)).mp
  rw [htarget]
  exact hpoly

/-- The standard six-cycle extremal upper bound in Big-O form. -/
theorem extremalNumber_isBigO :
    (fun n : ℕ => (SimpleGraph.extremalNumber n C6 : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((4 : ℝ) / 3)) := by
  refine Asymptotics.IsBigO.of_bound 12 ?_
  filter_upwards [] with n
  have he : (0 : ℝ) ≤ SimpleGraph.extremalNumber n C6 := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  simpa only [Real.norm_eq_abs, abs_of_nonneg he, abs_of_nonneg hn] using
    extremalNumber_le_rpow_four_thirds n

end E571C6Upper
