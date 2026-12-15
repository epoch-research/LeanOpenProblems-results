import Submission.ThetaFamilyPacking
import Submission.ThetaFamilyLower
import Submission.C6Upper
import Submission.CompleteBipartiteUpper

/-!
# A single-theta upper bound for three-edge paths

This is a parameterized light-path argument.  A pair is light when it has
at most `2p` common neighbors.  If a vertex has `p` heavy partners in one
neighborhood, Hall's theorem embeds `θ_{3,p}`.  Maximal packing of good
three-paths then gives a uniform endpoint bound, and two counts of those
paths give `O_p(n^(4/3))` edges.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped BigOperators Classical

namespace E571ThetaFamilyThreeUpper

/-- A convenient equal-size case of Hall's theorem: if every one of `p`
finite sets has at least `p` elements, they have distinct representatives. -/
theorem distinct_representatives_of_large_fibers {V : Type*} [DecidableEq V]
    (p : ℕ) (S : Fin p → Finset V) (hS : ∀ i, p ≤ (S i).card) :
    ∃ f : Fin p → V, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' S).mp
  intro I
  by_cases hI : I.Nonempty
  · obtain ⟨i, hi⟩ := hI
    calc
      I.card ≤ p := by simpa using Finset.card_le_univ I
      _ ≤ (S i).card := hS i
      _ ≤ (I.biUnion S).card := Finset.card_le_card (fun v hv =>
        Finset.mem_biUnion.mpr ⟨i, hi, hv⟩)
  · have hI' : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    simp [hI']

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The common neighborhood of an ordered pair. -/
noncomputable def common (x y : V) : Finset V := G.neighborFinset x ∩ G.neighborFinset y

@[simp] theorem mem_common {x y z : V} :
    z ∈ common G x y ↔ G.Adj x z ∧ G.Adj y z := by
  simp [common]

noncomputable def Light (p : ℕ) (x y : V) : Prop := #(common G x y) ≤ 2*p

theorem light_comm (p : ℕ) (x y : V) : Light G p x y ↔ Light G p y x := by
  simp [Light, common, Finset.inter_comm]

noncomputable def lightCommon (p : ℕ) (x y : V) : Finset V :=
  if Light G p x y then common G x y else ∅

theorem card_lightCommon_le (p : ℕ) (x y : V) : #(lightCommon G p x y) ≤ 2*p := by
  by_cases h : Light G p x y
  · rw [lightCommon, if_pos h]
    exact h
  · simp [lightCommon, h]

@[simp] theorem mem_lightCommon {p : ℕ} {x y z : V} :
    z ∈ lightCommon G p x y ↔ Light G p x y ∧ G.Adj x z ∧ G.Adj y z := by
  by_cases h : Light G p x y <;> simp [lightCommon, h]

/-- Neighbors of `v` other than `w` that form a heavy pair with `w`. -/
noncomputable def heavyPartners (p : ℕ) (v w : V) : Finset V :=
  ((G.neighborFinset v).erase w).filter fun x => ¬ Light G p x w

/-- If there were `p` heavy partners in one neighborhood, Hall's theorem
would choose internally disjoint three-edge paths and embed `θ_{3,p}`. -/
theorem card_heavyPartners_lt (p : ℕ) (hp : 0 < p)
    (hfree : (E571ThetaFamily.theta 3 (by decide) p).Free G) {v w : V}
    (hvw : G.Adj v w) : #(heavyPartners G p v w) < p := by
  classical
  by_contra hnot
  have hlarge : p ≤ #(heavyPartners G p v w) := by omega
  obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hlarge
  let e : Fin p ≃ ↥Y := (Finset.equivFinOfCardEq hYcard).symm
  let b : Fin p → V := fun i => (e i).val
  have hb_inj : Function.Injective b := by
    intro i j hij
    apply e.injective
    exact Subtype.ext hij
  have hb_mem (i : Fin p) : b i ∈ Y := (e i).property
  have hb_prop (i : Fin p) : G.Adj v (b i) ∧ b i ≠ w ∧ ¬ Light G p w (b i) := by
    have hi := hYsub (hb_mem i)
    obtain ⟨he, hh⟩ := Finset.mem_filter.mp hi
    obtain ⟨hne, hn⟩ := Finset.mem_erase.mp he
    refine ⟨(G.mem_neighborFinset v (b i)).mp hn, hne, ?_⟩
    intro hl
    exact hh ((light_comm G p w (b i)).mp hl)
  let forbidden : Finset V := insert v Y
  have hforbidden : forbidden.card ≤ p+1 := by
    calc
      _ ≤ Y.card+1 := Finset.card_insert_le _ _
      _ = p+1 := by rw [hYcard]
  let S (i : Fin p) : Finset V := common G w (b i) \ forbidden
  have hScard (i : Fin p) : p ≤ (S i).card := by
    have hheavy : 2*p < #(common G w (b i)) := by
      have hh := (hb_prop i).2.2
      dsimp only [Light] at hh
      omega
    have hdiff : #(common G w (b i)) ≤ (S i).card + forbidden.card := by
      exact Finset.card_le_card_sdiff_add_card
    omega
  obtain ⟨a, ha_inj, ha_mem⟩ := distinct_representatives_of_large_fibers p S hScard
  have ha_prop (i : Fin p) : G.Adj w (a i) ∧ G.Adj (b i) (a i) ∧ a i ∉ forbidden := by
    have h := Finset.mem_sdiff.mp (ha_mem i)
    exact ⟨((mem_common G).mp h.1).1, ((mem_common G).mp h.1).2, h.2⟩
  have hab (i j : Fin p) : a i ≠ b j := by
    intro h
    apply (ha_prop i).2.2
    rw [h]
    exact Finset.mem_insert_of_mem (hb_mem j)
  have hav (i : Fin p) : a i ≠ v := by
    intro h
    exact (ha_prop i).2.2 (by simpa [h, forbidden])
  have hcopy : (E571ThetaFamily.theta 3 (by decide) p).IsContained G :=
    E571ThetaFamily.theta_three_of_disjoint_sequences G p hp w v a b hvw.ne.symm
      ha_inj hb_inj hab (fun i => (ha_prop i).1.ne.symm) hav
      (fun i => (hb_prop i).2.1) (fun i => (hb_prop i).1.ne.symm)
      (fun i => (ha_prop i).1) (fun i => (ha_prop i).2.1.symm)
      (fun i => (hb_prop i).1.symm)
  exact hfree hcopy

/-- Light alternatives to the chosen neighbor, used to grow good paths. -/
noncomputable def choices (p : ℕ) (v w : V) : Finset V :=
  ((G.neighborFinset v).erase w).filter fun x => Light G p x w

@[simp] theorem mem_choices {p : ℕ} {v w x : V} :
    x ∈ choices G p v w ↔ G.Adj v x ∧ x ≠ w ∧ Light G p x w := by
  simp [choices, and_comm, and_left_comm, and_assoc]

/-- At most one selected neighbor and `p-1` heavy partners are lost. -/
theorem degree_le_card_choices_add_p (p : ℕ) (hp : 0 < p)
    (hfree : (E571ThetaFamily.theta 3 (by decide) p).Free G) {v w : V}
    (hvw : G.Adj v w) : G.degree v ≤ #(choices G p v w) + p := by
  have hsplit : #(choices G p v w) + #(heavyPartners G p v w) =
      #((G.neighborFinset v).erase w) := by
    exact Finset.card_filter_add_card_filter_not (fun x => Light G p x w)
  have hbad := card_heavyPartners_lt G p hp hfree hvw
  have hmem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hvw
  have herase : #((G.neighborFinset v).erase w) + 1 = G.degree v := by
    simpa only [G.card_neighborFinset_eq_degree] using Finset.card_erase_add_one hmem
  omega

/-- A simple three-edge path whose two constituent two-edge paths are light. -/
noncomputable def Good (p : ℕ) (x a b y : V) : Prop :=
  G.Adj x a ∧ G.Adj a b ∧ G.Adj b y ∧
    x ≠ b ∧ y ≠ a ∧ x ≠ y ∧ Light G p x b ∧ Light G p y a

/-- Good paths with fixed ordered endpoints, indexed by their two interiors. -/
noncomputable def paths (p : ℕ) (q : V × V) : Finset (V × V) :=
  Finset.univ.filter fun m => Good G p q.1 m.1 m.2 q.2

/-- The same paths indexed by the ordered middle edge. -/
noncomputable def middlePaths (p : ℕ) (m : V × V) : Finset (V × V) :=
  Finset.univ.filter fun q => Good G p q.1 m.1 m.2 q.2

@[simp] theorem mem_paths {p : ℕ} {x y a b : V} :
    (a,b) ∈ paths G p (x,y) ↔ Good G p x a b y := by simp [paths]

@[simp] theorem mem_middlePaths {p : ℕ} {x y a b : V} :
    (x,y) ∈ middlePaths G p (a,b) ↔ Good G p x a b y := by simp [middlePaths]

/-- The internal vertices of an indexed path. -/
def internal (m : V × V) : Finset V := {m.1, m.2}

theorem internal_card_le (m : V × V) : (internal m).card ≤ 2 := by
  calc
    _ ≤ #({m.2} : Finset V) + 1 := Finset.card_insert_le _ _
    _ = 2 := by simp

theorem internal_nonempty (m : V × V) : (internal m).Nonempty := by
  exact ⟨m.1, by simp [internal]⟩

/-- If there are `p` good paths with disjoint interiors, they embed the
single theta graph. -/
theorem theta_copy_of_disjoint_good (p : ℕ) (hp : 0 < p) (x y : V)
    (M : Finset (V × V)) (hM : M ⊆ paths G p (x,y))
    (hdisj : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint (internal a) (internal b))
    (hcard : p ≤ M.card) : (E571ThetaFamily.theta 3 (by decide) p).IsContained G := by
  classical
  obtain ⟨T, hTM, hTcard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin p ≃ ↥T := (Finset.equivFinOfCardEq hTcard).symm
  let pick : Fin p → V × V := fun i => (e i).val
  have hinj : Function.Injective pick := by
    intro i j hij
    apply e.injective
    exact Subtype.ext hij
  have hmem (i : Fin p) : pick i ∈ M := hTM (e i).property
  let a : Fin p → V := fun i => (pick i).1
  let b : Fin p → V := fun i => (pick i).2
  have hgood (i : Fin p) : Good G p x (a i) (b i) y :=
    (mem_paths G).mp (hM (hmem i))
  have hpair (i j : Fin p) (hij : i ≠ j) :
      Disjoint (internal (pick i)) (internal (pick j)) :=
    hdisj (pick i) (hmem i) (pick j) (hmem j) (fun h => hij (hinj h))
  have ha : Function.Injective a := by
    intro i j hij
    by_contra hne
    have hh := Finset.disjoint_left.mp (hpair i j hne)
    have hi : a i ∈ internal (pick i) := by simp [internal, a]
    have hj : a i ∈ internal (pick j) := by simp [internal, a, hij]
    exact hh hi hj
  have hb : Function.Injective b := by
    intro i j hij
    by_contra hne
    have hh := Finset.disjoint_left.mp (hpair i j hne)
    have hi : b i ∈ internal (pick i) := by simp [internal, b]
    have hj : b i ∈ internal (pick j) := by simp [internal, b, hij]
    exact hh hi hj
  have hab (i j : Fin p) : a i ≠ b j := by
    by_cases hij : i = j
    · subst j
      exact (hgood i).2.1.ne
    · intro h
      have hh := Finset.disjoint_left.mp (hpair i j hij)
      have hi : a i ∈ internal (pick i) := by simp [internal, a]
      have hj : a i ∈ internal (pick j) := by simp [internal, b, h]
      exact hh hi hj
  let i₀ : Fin p := ⟨0, hp⟩
  have hxy : x ≠ y := (hgood i₀).2.2.2.2.2.1
  exact E571ThetaFamily.theta_three_of_disjoint_sequences G p hp x y a b hxy ha hb hab
    (fun i => (hgood i).1.ne.symm) (fun i => (hgood i).2.2.2.2.1.symm)
    (fun i => (hgood i).2.2.2.1.symm) (fun i => (hgood i).2.2.1.ne)
    (fun i => (hgood i).1) (fun i => (hgood i).2.1) (fun i => (hgood i).2.2.1)

/-- At most `4p` good paths with fixed endpoints can use one prescribed
internal vertex. -/
theorem card_paths_fiber_le (p : ℕ) (x y v : V) :
    #((paths G p (x,y)).filter fun m => v ∈ internal m) ≤ 2*(2*p) := by
  let A := (lightCommon G p v y).image fun z => (v,z)
  let B := (lightCommon G p x v).image fun z => (z,v)
  have hA : #A ≤ 2*p := Finset.card_image_le.trans (card_lightCommon_le G p v y)
  have hB : #B ≤ 2*p := Finset.card_image_le.trans (card_lightCommon_le G p x v)
  have hsub : (paths G p (x,y)).filter (fun m => v ∈ internal m) ⊆ A ∪ B := by
    rintro ⟨a,b⟩ hm
    obtain ⟨hpath, hmem⟩ := Finset.mem_filter.mp hm
    have hg := (mem_paths G).mp hpath
    rcases hg with ⟨hxa, hab, hby, _, _, _, hxb, hya⟩
    simp only [internal, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · subst a
      have hb : b ∈ lightCommon G p v y := (mem_lightCommon G).mpr
        ⟨(light_comm G p y v).mp hya, hab, hby.symm⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
    · subst b
      have ha : a ∈ lightCommon G p x v := (mem_lightCommon G).mpr
        ⟨hxb, hxa, hab.symm⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  have hu := Finset.card_union_le A B
  have hc : #(A ∪ B) ≤ 2*(2*p) := by omega
  exact (Finset.card_le_card hsub).trans hc

/-- A uniform upper bound on good paths with fixed endpoints. -/
def endpointBound (p : ℕ) : ℕ := (p-1)*2*(2*(2*p))

theorem card_paths_le (p : ℕ) (hp : 0 < p)
    (hfree : (E571ThetaFamily.theta 3 (by decide) p).Free G) (x y : V) :
    #(paths G p (x,y)) ≤ endpointBound p := by
  unfold endpointBound
  apply E571ThetaFamilyPacking.card_le_of_no_large_packing
    (paths G p (x,y)) internal p 2 (2*(2*p)) hp
  · intro a _; exact internal_card_le a
  · intro a _; exact internal_nonempty a
  · intro v; exact card_paths_fiber_le G p x y v
  · intro M hM hd
    by_contra h
    have hc : p ≤ M.card := by omega
    exact hfree (theta_copy_of_disjoint_good G p hp x y M hM hd hc)

/-- Choices on either side of a middle edge, excluding the diagonal. -/
noncomputable def extensions (p : ℕ) (a b : V) : Finset (V × V) :=
  (choices G p a b ×ˢ choices G p b a) \ ((choices G p a b).image fun x => (x,x))

theorem extensions_subset_middlePaths {p : ℕ} {a b : V} (hab : G.Adj a b) :
    extensions G p a b ⊆ middlePaths G p (a,b) := by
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

/-- A minimum-degree lower bound for good paths through each oriented edge. -/
theorem middlePaths_lower (p : ℕ) (hp : 0 < p)
    (hfree : (E571ThetaFamily.theta 3 (by decide) p).Free G)
    (d : ℕ) (hd : p+1 ≤ d) (hmin : ∀ v, d ≤ G.degree v)
    {a b : V} (hab : G.Adj a b) :
    (d-p) * (d-p-1) ≤ #(middlePaths G p (a,b)) := by
  let A := choices G p a b
  let B := choices G p b a
  let D := A.image fun x => (x,x)
  let S := A ×ˢ B \ D
  have hA : d-p ≤ #A := by
    have hh := degree_le_card_choices_add_p G p hp hfree hab
    have hm := hmin a
    dsimp only [A]
    omega
  have hB : d-p-1+1 ≤ #B := by
    have hh := degree_le_card_choices_add_p G p hp hfree hab.symm
    have hm := hmin b
    dsimp only [B]
    omega
  have hdiag : #D ≤ #A := Finset.card_image_le
  have hcount : #A * #B ≤ #S + #D := by
    simpa only [S, Finset.card_product] using
      (Finset.card_le_card_sdiff_add_card (s := A ×ˢ B) (t := D))
  have hprod := Nat.mul_le_mul_left #A hB
  rw [Nat.mul_add, Nat.mul_one] at hprod
  have hprod' := Nat.mul_le_mul_right (d-p-1) hA
  have hS : (d-p) * (d-p-1) ≤ #S := by omega
  have hsub : S ⊆ middlePaths G p (a,b) := extensions_subset_middlePaths G hab
  exact hS.trans (Finset.card_le_card hsub)

/-- The two ways of indexing the same set of good paths. -/
theorem sum_middlePaths_eq_sum_paths (p : ℕ) :
    (∑ m : V × V, #(middlePaths G p m)) = ∑ q : V × V, #(paths G p q) := by
  simp only [middlePaths, paths, Finset.card_filter]
  exact Finset.sum_comm

set_option maxHeartbeats 1000000 in
/-- The lower count by middle edges and upper count by endpoints. -/
theorem min_degree_path_count (p : ℕ) (hp : 0 < p)
    (hfree : (E571ThetaFamily.theta 3 (by decide) p).Free G)
    (d : ℕ) (hd : p+1 ≤ d) (hmin : ∀ v, d ≤ G.degree v) :
    Fintype.card V * d * ((d-p)*(d-p-1)) ≤ endpointBound p * (Fintype.card V)^2 := by
  let K := (d-p)*(d-p-1)
  have hlocal (a : V) : G.degree a * K ≤ ∑ b : V, #(middlePaths G p (a,b)) := by
    calc
      _ = ∑ b ∈ G.neighborFinset a, K := by simp [G.card_neighborFinset_eq_degree]
      _ ≤ ∑ b ∈ G.neighborFinset a, #(middlePaths G p (a,b)) := by
        apply Finset.sum_le_sum
        intro b hb
        exact middlePaths_lower G p hp hfree d hd hmin ((G.mem_neighborFinset a b).mp hb)
      _ ≤ ∑ b : V, #(middlePaths G p (a,b)) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hdegrees : Fintype.card V * d ≤ ∑ a : V, G.degree a := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun a _ => hmin a)
  have hlower : Fintype.card V * d * K ≤ ∑ m : V × V, #(middlePaths G p m) := by
    calc
      _ ≤ (∑ a : V, G.degree a) * K := Nat.mul_le_mul_right K hdegrees
      _ = ∑ a : V, G.degree a * K := by rw [Finset.sum_mul]
      _ ≤ ∑ a : V, ∑ b : V, #(middlePaths G p (a,b)) :=
        Finset.sum_le_sum (fun a _ => hlocal a)
      _ = ∑ m : V × V, #(middlePaths G p m) := by rw [Fintype.sum_prod_type]
  have hupper : (∑ q : V × V, #(paths G p q)) ≤ endpointBound p * (Fintype.card V)^2 := by
    calc
      _ ≤ ∑ _q : V × V, endpointBound p := by
        apply Finset.sum_le_sum
        rintro ⟨x,y⟩ _
        exact card_paths_le G p hp hfree x y
      _ = _ := by simp [Fintype.card_prod, pow_two, mul_comm]
  rw [sum_middlePaths_eq_sum_paths G p] at hlower
  exact hlower.trans hupper

/-- A positive explicit coefficient for the cubic minimum-degree bound. -/
def cubeConstant (p : ℕ) : ℕ := 4 * endpointBound p + 1

@[simp] theorem cubeConstant_pos (p : ℕ) : 0 < cubeConstant p := by
  simp [cubeConstant]

/-- In a nonempty theta-free graph, sufficiently large minimum degree is at
most a constant times the cube root of the number of vertices. -/
theorem min_degree_cube_le [Nonempty V] (p : ℕ) (hp : 0 < p)
    (hfree : (E571ThetaFamily.theta 3 (by decide) p).Free G)
    (d : ℕ) (hd : 2*(p+1) ≤ d) (hmin : ∀ v, d ≤ G.degree v) :
    d^3 ≤ cubeConstant p * Fintype.card V := by
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hcount := min_degree_path_count G p hp hfree d (by omega) hmin
  have hcancel : d * ((d-p)*(d-p-1)) ≤ endpointBound p * Fintype.card V := by
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card V) ?_ hn
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hcount
  have h2 : d ≤ 2*(d-p) := by omega
  have h3 : d ≤ 2*(d-p-1) := by omega
  calc
    d^3 = d * (d*d) := by ring
    _ ≤ d * ((2*(d-p))*(2*(d-p-1))) :=
      Nat.mul_le_mul_left d (Nat.mul_le_mul h2 h3)
    _ = 4 * (d*((d-p)*(d-p-1))) := by ring
    _ ≤ 4 * (endpointBound p * Fintype.card V) := Nat.mul_le_mul_left 4 hcancel
    _ ≤ cubeConstant p * Fintype.card V := by simp [cubeConstant, Nat.add_mul, Nat.mul_assoc]

/-- Threshold for iterative low-degree deletion. -/
def lowDegreeBound (p n : ℕ) : ℕ :=
  Nat.nthRoot 3 (cubeConstant p * n) + (2*(p+1)-1)

/-- Every nonempty support contains a low-degree vertex. -/
theorem exists_low_degree_in_support (p : ℕ) (hp : 0 < p)
    (hfree : (E571ThetaFamily.theta 3 (by decide) p).Free G) (hs : G.support.Nonempty) :
    ∃ v ∈ G.support, G.degree v ≤ lowDegreeBound p (Fintype.card V) := by
  obtain ⟨v, hv⟩ := hs
  let : Nonempty G.support := ⟨⟨v,hv⟩⟩
  by_contra hnone
  have hmin : ∀ w : G.support,
      lowDegreeBound p (Fintype.card V) + 1 ≤ (G.induce G.support).degree w := by
    intro w
    have hnot : ¬ G.degree w.1 ≤ lowDegreeBound p (Fintype.card V) :=
      fun h => hnone ⟨w.1, w.2, h⟩
    rw [G.degree_induce_support]
    omega
  have hfree' : (E571ThetaFamily.theta 3 (by decide) p).Free (G.induce G.support) := by
    intro hc
    exact hfree (hc.trans ⟨SimpleGraph.Copy.induce G G.support⟩)
  have hd : 2*(p+1) ≤ lowDegreeBound p (Fintype.card V) + 1 := by
    dsimp [lowDegreeBound]
    omega
  have hcube := min_degree_cube_le (G.induce G.support) p hp hfree'
    (lowDegreeBound p (Fintype.card V) + 1) hd hmin
  have hcard : Fintype.card G.support ≤ Fintype.card V := Fintype.card_subtype_le _
  have hroot : lowDegreeBound p (Fintype.card V) + 1 ≤
      Nat.nthRoot 3 (cubeConstant p * Fintype.card V) := by
    apply (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
    exact hcube.trans (Nat.mul_le_mul_left _ hcard)
  dsimp [lowDegreeBound] at hroot
  omega

/-- The hereditary degree bound implies a global edge bound. -/
theorem edges_le_threshold (p : ℕ) (hp : 0 < p)
    (hfree : (E571ThetaFamily.theta 3 (by decide) p).Free G) :
    #G.edgeFinset ≤ lowDegreeBound p (Fintype.card V) * Fintype.card V := by
  apply E571C6Upper.edges_le_of_low_degree G (lowDegreeBound p (Fintype.card V))
  intro H inst hle hs
  have hfree' : (E571ThetaFamily.theta 3 (by decide) p).Free H := fun hc =>
    hfree (hc.trans (SimpleGraph.IsContained.of_le hle))
  exact exists_low_degree_in_support H p hp hfree' hs

/-- Polynomial edge-count constant. -/
def edgeCubeConstant (p : ℕ) : ℕ := (2*(p+1))^3 * cubeConstant p

/-- An all-orders integral Faudree–Simonovits bound in the `k=3` case. -/
theorem edges_cube_le (p : ℕ) (hp : 0 < p)
    (hfree : (E571ThetaFamily.theta 3 (by decide) p).Free G) :
    (#G.edgeFinset)^3 ≤ edgeCubeConstant p * (Fintype.card V)^4 := by
  let n := Fintype.card V
  let r := Nat.nthRoot 3 (cubeConstant p*n)
  let t := 2*(p+1)
  have hbound : #G.edgeFinset ≤ lowDegreeBound p n * n := edges_le_threshold G p hp hfree
  by_cases hn : n = 0
  · have hedges : #G.edgeFinset = 0 := by
      simpa only [hn, Nat.mul_zero, Nat.le_zero] using hbound
    simp [hedges]
  · have hnpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hr : 1 ≤ r := by
      apply (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
      have hc : 1 ≤ cubeConstant p := cubeConstant_pos p
      dsimp [r]
      simpa using Nat.mul_le_mul hc hnpos
    have htpos : 1 ≤ t := by dsimp [t]; omega
    have hmul : t-1 ≤ (t-1)*r := by
      calc
        t-1 = (t-1)*1 := by simp
        _ ≤ (t-1)*r := Nat.mul_le_mul_left _ hr
    have ht : lowDegreeBound p n ≤ t*r := by
      have hta : 1 + (t-1) = t := by omega
      change r + (t-1) ≤ t*r
      calc
        _ ≤ r + (t-1)*r := Nat.add_le_add_left hmul _
        _ = (1 + (t-1))*r := by ring
        _ = t*r := by rw [hta]
    have he : #G.edgeFinset ≤ t*r*n :=
      hbound.trans (Nat.mul_le_mul_right n ht)
    have hroot : r^3 ≤ cubeConstant p*n := Nat.pow_nthRoot_le (.inl (by decide : 3 ≠ 0))
    calc
      (#G.edgeFinset)^3 ≤ (t*r*n)^3 := Nat.pow_le_pow_left he 3
      _ = t^3*n^3*r^3 := by ring
      _ ≤ t^3*n^3*(cubeConstant p*n) := Nat.mul_le_mul_left _ hroot
      _ = edgeCubeConstant p*n^4 := by dsimp [edgeCubeConstant, t]; ring

/-- The pointwise real-power bound for every finite theta-free graph. -/
theorem edges_le_rpow (p : ℕ) (hp : 0 < p)
    (hfree : (E571ThetaFamily.theta 3 (by decide) p).Free G) :
    (#G.edgeFinset : ℝ) ≤ (edgeCubeConstant p : ℝ) *
      (Fintype.card V : ℝ)^((4 : ℝ)/3) := by
  have h := E571CompleteBipartiteUpper.le_rpow_of_integral_power_bound
    #G.edgeFinset (Fintype.card V) 3 4 (edgeCubeConstant p) (by decide)
    (edges_cube_le G p hp hfree)
  norm_num at h ⊢
  exact h


end FiniteGraph

/-- The all-`n` upper bound for the standard extremal number. -/
theorem extremalNumber_le_rpow (p : ℕ) (hp : 0 < p) (n : ℕ) :
    (SimpleGraph.extremalNumber n (E571ThetaFamily.theta 3 (by decide) p) : ℝ) ≤
      (edgeCubeConstant p : ℝ) * (n : ℝ)^((4 : ℝ)/3) := by
  classical
  have hnonneg : (0 : ℝ) ≤ (edgeCubeConstant p : ℝ) * (n : ℝ)^((4 : ℝ)/3) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h := (SimpleGraph.extremalNumber_le_iff_of_nonneg
    (V := Fin n) (E571ThetaFamily.theta 3 (by decide) p) hnonneg).mpr (by
      intro G _ hfree
      simpa only [Fintype.card_fin] using edges_le_rpow G p hp hfree)
  simpa only [Fintype.card_fin] using h

/-- The three-edge theta graph has the correct upper exponent for every
positive fixed copy count, on the exact explicit `Fin` vertex type. -/
theorem theta_three_upper (p : ℕ) (hp : 0 < p) :
    (fun n : ℕ =>
      (SimpleGraph.extremalNumber n (E571ThetaFamily.thetaFin 3 (by decide) p) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^((4 : ℝ)/3)) := by
  apply Asymptotics.IsBigO.of_bound (edgeCubeConstant p)
  filter_upwards [] with n
  have he : (0 : ℝ) ≤
      (SimpleGraph.extremalNumber n (E571ThetaFamily.theta 3 (by decide) p) : ℝ) :=
    Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ (n : ℝ)^((4 : ℝ)/3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h := extremalNumber_le_rpow p hp n
  rw [E571ThetaFamily.extremalNumber_thetaFin]
  simpa only [Real.norm_eq_abs, abs_of_nonneg he, abs_of_nonneg hn] using h

/-- The general finite-field lower bound and the new three-edge upper
bound have the same single forbidden graph and apply for all sufficiently
large fixed `p`. -/
theorem theta_three_exact_all_large_p :
    ∃ P : ℕ, 2 ≤ P ∧ ∀ p ≥ P,
      (E571ThetaFamily.thetaFin 3 (by decide) p).IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ =>
          (SimpleGraph.extremalNumber n (E571ThetaFamily.thetaFin 3 (by decide) p) : ℝ))
        (fun n : ℕ => (n : ℝ)^((1 + 1/(3 : ℚ) : ℚ) : ℝ)) := by
  obtain ⟨P, hP, hN⟩ := E571ThetaFamily.rpow_lower_all_large_p 3 (by decide)
  refine ⟨P, hP, ?_⟩
  intro p hp
  obtain ⟨hbip, hlow⟩ := hN p hp
  have hp0 : 0 < p := by omega
  refine ⟨hbip, ?_, ?_⟩
  · norm_num
    exact theta_three_upper p hp0
  · norm_num at hlow ⊢
    exact hlow

end E571ThetaFamilyThreeUpper
