import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Tauto

/-!
# Filling short-palette colour walks modulo two

An edge of a constant step is zero. Consequently, `fill_loop` applies directly to
lists sampled on a grid; there is no need to first remove consecutive repetitions.
The palette bound is on the *number of vertices*, not the length of the list.

* `fill_loop` and `fill_walk` return a list of actual triangles.
* `Fills.exists_chain` collects coefficients as a function on unordered faces.
* `fill_walk_chain` uses Mathlib walks and identifies the boundary with the
  edge multiplicities in the walk reduced modulo two.
-/

namespace GridFill

variable {α : Type*} [DecidableEq α]

/-- Coefficients of unordered simplices, indexed by their vertex sets. -/
abbrev Chain (α : Type*) := Finset α → ZMod 2

/-- Unoriented edge (a constant step contributes zero). -/
def edge (a b : α) : Chain α :=
  if a = b then 0 else Pi.single ({a, b} : Finset α) 1

@[simp] theorem edge_self (a : α) : edge a a = 0 := by simp [edge]

theorem edge_comm (a b : α) : edge a b = edge b a := by
  by_cases h : a = b
  · subst b; rfl
  · simp [edge, h, Ne.symm h, Finset.pair_comm a b]

/-- Basis triangle; it will only be used as a face when the three vertices are distinct. -/
def tri (a b c : α) : Chain α := Pi.single ({a, b, c} : Finset α) 1

/-- Unordered mod-2 boundary of the triangle with the indicated cyclic order. -/
def triBound (a b c : α) : Chain α := edge a b + edge b c + edge c a

/-- Edge sum on the list `a :: xs ++ [z]`. -/
def pathEdges (a : α) (xs : List α) (z : α) : Chain α :=
  match xs with
  | [] => edge a z
  | b :: bs => edge a b + pathEdges b bs z

/-- The steps of `a :: xs ++ [z]` must be graph edges or constant. -/
def WalkOK (G : SimpleGraph α) (a : α) (xs : List α) (z : α) : Prop :=
  match xs with
  | [] => a = z ∨ G.Adj a z
  | b :: bs => (a = b ∨ G.Adj a b) ∧ WalkOK G b bs z

theorem pathEdges_append (a : α) (l : List α) (b : α) (r : List α) (z : α) :
    pathEdges a (l ++ b :: r) z = pathEdges a l b + pathEdges b r z := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp only [List.cons_append, pathEdges, ih, add_assoc]

omit [DecidableEq α] in
theorem walkOK_append {G : SimpleGraph α} (a : α) (l : List α) (b : α) (r : List α) (z : α) :
    WalkOK G a (l ++ b :: r) z ↔ WalkOK G a l b ∧ WalkOK G b r z := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp only [List.cons_append, WalkOK, ih, and_assoc]

/-- Every simple cyclic square in `T` has at least one of its diagonals. -/
def NoChordlessFour (G : SimpleGraph α) (T : Finset α) : Prop :=
  ∀ ⦃a b c d : α⦄, a ∈ T → b ∈ T → c ∈ T → d ∈ T → a ≠ c → b ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → G.Adj a c ∨ G.Adj b d

omit [DecidableEq α] in
theorem NoChordlessFour.mono {G : SimpleGraph α} {S T : Finset α}
    (h : NoChordlessFour G T) (hst : S ⊆ T) : NoChordlessFour G S :=
  fun _ _ _ _ ha hb hc hd => h (hst ha) (hst hb) (hst hc) (hst hd)

abbrev Triple (α : Type*) := α × α × α

/-- An actual 3-clique, with vertices on the designated support. -/
def Allowed (G : SimpleGraph α) (S : Finset α) (t : Triple α) : Prop :=
  t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧
    G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1

/-- Finite triangle-sum witness. Order and repetitions are harmless over `ZMod 2`. -/
def Fills (G : SimpleGraph α) (S : Finset α) (C : Chain α) : Prop :=
  ∃ ts : List (Triple α), (∀ t ∈ ts, Allowed G S t) ∧
    (ts.map (fun t => triBound t.1 t.2.1 t.2.2)).sum = C

namespace Fills

variable {G : SimpleGraph α} {S : Finset α} {C D : Chain α}

theorem zero : Fills G S 0 := ⟨[], by simp, rfl⟩

theorem triangle {a b c : α} (h : Allowed G S (a, b, c)) : Fills G S (triBound a b c) :=
  ⟨[(a,b,c)], by simpa using h, by simp⟩

theorem add (h : Fills G S C) (h' : Fills G S D) : Fills G S (C + D) := by
  obtain ⟨ts, ht, rfl⟩ := h
  obtain ⟨us, hu, rfl⟩ := h'
  exact ⟨ts ++ us, fun t htu => (List.mem_append.mp htu).elim (ht t) (hu t), by simp⟩

end Fills

private theorem split_ac (a b c d : α) :
    triBound a b c + triBound a c d = pathEdges a [b,c,d] a := by
  unfold triBound
  rw [edge_comm c a]
  calc _ = (edge a c + edge a c) + pathEdges a [b,c,d] a := by dsimp [pathEdges]; ac_rfl
       _ = _ := by rw [ZModModule.add_self, zero_add]

private theorem split_bd (a b c d : α) :
    triBound a b d + triBound b c d = pathEdges a [b,c,d] a := by
  unfold triBound
  rw [edge_comm d b]
  calc _ = (edge b d + edge b d) + pathEdges a [b,c,d] a := by dsimp [pathEdges]; ac_rfl
       _ = _ := by rw [ZModModule.add_self, zero_add]

private theorem fill_simple {G : SimpleGraph α} {S : Finset α}
    (hs : S.card ≤ 4) (hd : NoChordlessFour G S) (a : α) (xs : List α)
    (hm : ∀ x ∈ a :: xs, x ∈ S) (hw : WalkOK G a xs a) (hn : (a :: xs).Nodup) :
    Fills G S (pathEdges a xs a) := by
  have hsub : (a :: xs).toFinset ⊆ S := fun x hx => hm x (List.mem_toFinset.mp hx)
  have hl := (Finset.card_le_card hsub).trans hs
  rw [List.toFinset_card_of_nodup hn] at hl
  cases xs with
  | nil => simpa [pathEdges] using (Fills.zero (G := G) (S := S))
  | cons b xs =>
    cases xs with
    | nil => simpa [pathEdges, edge_comm b a, ZModModule.add_self] using (Fills.zero (G := G) (S := S))
    | cons c xs =>
      cases xs with
      | nil =>
        simp [WalkOK] at hw
        simp at hn
        have htri : Allowed G S (a,b,c) := by
          refine ⟨hm a (by simp), hm b (by simp), hm c (by simp), ?_, ?_, ?_⟩ <;> tauto
        simpa [pathEdges, triBound, add_assoc] using Fills.triangle htri
      | cons d xs =>
        cases xs with
        | cons e xs => simp at hl; omega
        | nil =>
          have ha := hm a (by simp)
          have hb := hm b (by simp)
          have hc := hm c (by simp)
          have hh := hm d (by simp)
          simp [WalkOK] at hw
          simp at hn
          have hab : G.Adj a b := by tauto
          have hbc : G.Adj b c := by tauto
          have hcd : G.Adj c d := by tauto
          have hda : G.Adj d a := by tauto
          rcases hd ha hb hc hh (by tauto) (by tauto) hab hbc hcd hda with hac | hbd
          · rw [← split_ac]
            exact (Fills.triangle ⟨ha,hb,hc,hab,hbc,hac.symm⟩).add
              (Fills.triangle ⟨ha,hc,hh,hac,hcd,hda⟩)
          · rw [← split_bd]
            exact (Fills.triangle ⟨ha,hb,hh,hab,hbd,hda⟩).add
              (Fills.triangle ⟨hb,hc,hh,hbc,hcd,hbd.symm⟩)

omit [DecidableEq α] in
private theorem repeat_split {xs : List α} (h : ¬ xs.Nodup) :
    ∃ (b : α) (p m r : List α), xs = p ++ b :: (m ++ b :: r) := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · obtain ⟨m,r,eq,_⟩ := List.eq_append_cons_of_mem ha
      exact ⟨a,[],m,r,by simp [eq]⟩
    · obtain ⟨b,p,m,r,rfl⟩ := ih (fun hn => h (.cons ha hn))
      exact ⟨b,a::p,m,r,rfl⟩

/-- Repeated vertices split off shorter closed walks. `S` is kept fixed here so the
witnesses for the two smaller walks can simply be added. -/
private theorem fill_in {G : SimpleGraph α} {S : Finset α}
    (hs : S.card ≤ 4) (hd : NoChordlessFour G S) (a : α) (xs : List α)
    (hm : ∀ x ∈ a :: xs, x ∈ S) (hw : WalkOK G a xs a) : Fills G S (pathEdges a xs a) := by
  by_cases hn : (a :: xs).Nodup
  · exact fill_simple hs hd a xs hm hw hn
  by_cases ha : a ∈ xs
  · -- A visit back to the base point separates two rooted closed walks.
    obtain ⟨l,r,rfl,_⟩ := List.eq_append_cons_of_mem ha
    rw [walkOK_append] at hw
    rw [pathEdges_append]
    apply Fills.add
    · apply fill_in hs hd a l _ hw.1
      intro x hx; apply hm; simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto
    · apply fill_in hs hd a r _ hw.2
      intro x hx; apply hm; simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto
  · -- An interior repeat cuts out the loop b → m → b.
    obtain ⟨b,p,m,r,rfl⟩ := repeat_split (fun h => hn (.cons ha h))
    rw [walkOK_append, walkOK_append] at hw
    have hl := fill_in hs hd b m (by
      intro x hx; apply hm; simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto) hw.2.1
    have hr := fill_in hs hd a (p ++ b :: r) (by
      intro x hx; apply hm; simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto)
      ((walkOK_append ..).mpr ⟨hw.1, hw.2.2⟩)
    rw [pathEdges_append, pathEdges_append]
    rw [pathEdges_append] at hr
    convert hr.add hl using 1; ac_rfl
termination_by xs.length
decreasing_by all_goals subst xs; simp <;> omega

/-- Every closed walk on at most four vertices with no induced chordless square fills
with triangles **on that walk**. A prohibition of 4-cliques is not required. -/
theorem fill_loop {G : SimpleGraph α} {T : Finset α} (hT : T.card ≤ 4)
    (hd : NoChordlessFour G T) {a : α} {xs : List α} (hs : (a :: xs).toFinset ⊆ T)
    (hw : WalkOK G a xs a) : Fills G (a :: xs).toFinset (pathEdges a xs a) :=
  fill_in ((Finset.card_le_card hs).trans hT) (hd.mono hs) a xs
    (fun _ hx => List.mem_toFinset.mpr hx) hw


/-- The list of traversed unordered edges, omitting constant steps. -/
def pathPairs (a : α) (xs : List α) (z : α) : List (Finset α) :=
  ((a :: xs).zipWith (fun u v => ({u,v} : Finset α)) (xs ++ [z])).filter (fun e => e.card = 2)

private theorem prepend_count (a b : α) (L : List (Finset α)) (e : Finset α) :
    (((({a,b} :: L).filter (fun f => f.card = 2)).count e : ℕ) : ZMod 2) =
      edge a b e + (((L.filter (fun f => f.card = 2)).count e : ℕ) : ZMod 2) := by
  by_cases hab : a = b
  · subst b; simp
  by_cases he : ({a,b} : Finset α) = e
  · subst e; simp [hab, edge, add_comm]
  · simp [hab, he, edge]

theorem pathEdges_apply (a : α) (xs : List α) (z : α) (e : Finset α) :
    pathEdges a xs z e = ((pathPairs a xs z).count e : ZMod 2) := by
  induction xs generalizing a with
  | nil => simpa [pathPairs, pathEdges] using (prepend_count a z [] e).symm
  | cons b xs ih =>
    simp only [pathEdges, Pi.add_apply, ih, pathPairs, List.cons_append, List.zipWith_cons_cons,
      prepend_count]

theorem pathEdges_eq_one_iff (a : α) (xs : List α) (z : α) (e : Finset α) :
    pathEdges a xs z e = 1 ↔ Odd ((pathPairs a xs z).count e) := by
  rw [pathEdges_apply, ZMod.natCast_eq_one_iff_odd]

/-- The same edge sum as a `List.zipWith` over the successive pairs. -/
theorem pathEdges_eq_sum_zipWith (a : α) (xs : List α) (z : α) :
    pathEdges a xs z = ((a :: xs).zipWith edge (xs ++ [z])).sum := by
  induction xs generalizing a with
  | nil => simp [pathEdges]
  | cons b xs ih => simp only [pathEdges, ih, List.cons_append, List.zipWith_cons_cons, List.sum_cons]

omit [DecidableEq α] in
theorem walkOK_iff_isChain {G : SimpleGraph α} (a : α) (xs : List α) (z : α) :
    WalkOK G a xs z ↔ ((a :: xs) ++ [z]).IsChain (fun u v => u = v ∨ G.Adj u v) := by
  induction xs generalizing a with
  | nil => simp [WalkOK]
  | cons b xs ih => simp only [WalkOK, List.cons_append, List.isChain_cons_cons]; rw [ih]; rfl

theorem pathEdges_reverse (a : α) (xs : List α) (z : α) :
    pathEdges z xs.reverse a = pathEdges a xs z := by
  induction xs generalizing a with
  | nil => exact edge_comm ..
  | cons b xs ih =>
    rw [List.reverse_cons, pathEdges_append, ih]
    simp only [pathEdges, edge_comm b a, add_comm (edge a b)]

/-- The odd-edge chain of a Mathlib walk, literally the multiplicity of each
unordered edge in `w.edges` reduced modulo two. -/
def walkEdges {G : SimpleGraph α} {a z : α} (w : G.Walk a z) : Chain α :=
  fun e => ((w.edges.map Sym2.toFinset).count e : ZMod 2)

@[simp] theorem walkEdges_nil {G : SimpleGraph α} {a : α} :
    walkEdges (SimpleGraph.Walk.nil : G.Walk a a) = 0 := by
  funext e; simp [walkEdges]

theorem walkEdges_cons {G : SimpleGraph α} {a b z : α} (h : G.Adj a b) (w : G.Walk b z) :
    walkEdges (.cons h w) = edge a b + walkEdges w := by
  funext e
  by_cases he : ({a,b} : Finset α) = e
  · subst e
    simp [walkEdges, SimpleGraph.Walk.edges_cons, Sym2.toFinset_mk_eq, edge, h.ne, add_comm]
  · simp [walkEdges, SimpleGraph.Walk.edges_cons, Sym2.toFinset_mk_eq, edge, h.ne, he]

theorem walkEdges_eq_one_iff {G : SimpleGraph α} {a z : α} (w : G.Walk a z) (e : Finset α) :
    walkEdges w e = 1 ↔ Odd ((w.edges.map Sym2.toFinset).count e) :=
  ZMod.natCast_eq_one_iff_odd

omit [DecidableEq α] in
theorem walkOK_support_tail {G : SimpleGraph α} {a z : α} (w : G.Walk a z) :
    WalkOK G a w.support.tail z := by
  induction w with
  | nil => exact Or.inl rfl
  | @cons a b z h w ih =>
    change WalkOK G a w.support z
    rw [← w.cons_tail_support]; exact ⟨Or.inr h, ih⟩

theorem pathEdges_support_tail {G : SimpleGraph α} {a z : α} (w : G.Walk a z) :
    pathEdges a w.support.tail z = walkEdges w := by
  induction w with
  | nil => simp [pathEdges]
  | @cons a b z h w ih =>
    change pathEdges a w.support z = _
    rw [← w.cons_tail_support, pathEdges, ih, walkEdges_cons]

/-- Mathlib closed-walk version of `fill_loop`. -/
theorem fill_walk {G : SimpleGraph α} {T : Finset α} (hT : T.card ≤ 4)
    (hd : NoChordlessFour G T) {a : α} (w : G.Walk a a) (hs : w.support.toFinset ⊆ T) :
    Fills G w.support.toFinset (walkEdges w) := by
  simpa only [SimpleGraph.Walk.cons_tail_support, pathEdges_support_tail] using
    fill_loop hT hd (by simpa only [SimpleGraph.Walk.cons_tail_support] using hs) (walkOK_support_tail w)

/-- Incidence of unordered two-vertex edges with unordered three-vertex faces. -/
def faceBoundary (t : Finset α) : Chain α :=
  fun e => if t.card = 3 ∧ e.card = 2 ∧ e ⊆ t then 1 else 0

private theorem pair_eq_pair {a b c d : α} :
    ({a,b} : Finset α) = {c,d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  rw [← Finset.coe_inj]; simpa using (Set.pair_eq_pair_iff (x := a) (y := b) (z := c) (w := d))

private theorem three_edges {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (e : Finset α) :
    e.card = 2 ∧ e ⊆ {a,b,c} ↔ e = {a,b} ∨ e = {b,c} ∨ e = {c,a} := by
  constructor
  · rintro ⟨hcard,hsub⟩
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hcard
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
      Finset.mem_singleton] at hsub
    rcases hsub with ⟨(rfl | rfl | rfl), (rfl | rfl | rfl)⟩ <;> simp_all [pair_eq_pair]
  · rintro (rfl | rfl | rfl) <;>
      simp [Finset.insert_subset_iff, hab, hbc, hca]

theorem faceBoundary_triple {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    faceBoundary {a,b,c} = triBound a b c := by
  have ht := Finset.card_triple_eq_three_iff.mpr ⟨hab,hca.symm,hbc⟩
  funext e
  simp only [faceBoundary, ht, true_and, three_edges hab hbc hca, triBound, edge, hab, hbc, hca,
    if_false, Pi.add_apply, Pi.single_apply]
  by_cases h1 : e = {a,b}
  · subst e; simp [pair_eq_pair, hab, hbc, hca.symm]
  by_cases h2 : e = {b,c}
  · subst e; simp [pair_eq_pair, hab.symm, hbc, hca]
  by_cases h3 : e = {c,a}
  · subst e; simp [h1,h2]
  · simp [h1,h2,h3]

/-- The simplicial boundary `C₂ → C₁`, extended by zero on nontriangle basis elements. -/
def boundary [Fintype α] : Chain α →ₗ[ZMod 2] Chain α where
  toFun Z := ∑ t : Finset α, Z t • faceBoundary t
  map_add' X Y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' k X := by simp [Finset.smul_sum, smul_smul]

theorem boundary_apply [Fintype α] (Z : Chain α) (e : Finset α) :
    boundary Z e = ∑ t : Finset α, if t.card = 3 ∧ e.card = 2 ∧ e ⊆ t then Z t else 0 := by
  simp [boundary, faceBoundary, mul_ite]

theorem boundary_tri [Fintype α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    boundary (tri a b c) = triBound a b c := by
  simpa [boundary, tri, Pi.single_apply, ite_smul] using faceBoundary_triple hab hbc hca

theorem Allowed.isNClique {G : SimpleGraph α} {S : Finset α} {a b c : α}
    (h : Allowed G S (a,b,c)) : G.IsNClique 3 {a,b,c} := by
  obtain ⟨_,_,_,hab,hbc,hca⟩ := h
  constructor
  · simp [SimpleGraph.isClique_insert, hab, hbc, hca.symm]
  · exact Finset.card_triple_eq_three_iff.mpr ⟨hab.ne, hca.symm.ne, hbc.ne⟩

/-- Collect the unordered triangle coefficients, discarding even multiplicities. -/
theorem Fills.exists_chain [Fintype α] {G : SimpleGraph α} {S : Finset α} {C : Chain α}
    (h : Fills G S C) : ∃ Z : Chain α,
      (∀ t, Z t ≠ 0 → t ⊆ S ∧ G.IsNClique 3 t) ∧ boundary Z = C := by
  obtain ⟨ts,ha,rfl⟩ := h
  refine ⟨(ts.map (fun t => tri t.1 t.2.1 t.2.2)).sum, ?_, ?_⟩
  · intro t ht
    by_contra hbad
    apply ht
    rw [Pi.list_sum_apply]
    apply List.sum_eq_zero
    simp only [List.map_map, List.forall_mem_map, Function.comp_apply]
    rintro ⟨a,b,c⟩ habc
    apply Pi.single_eq_of_ne
    intro het; subst t
    obtain ⟨hm1,hm2,hm3,_⟩ := ha (a,b,c) habc
    exact hbad ⟨by simp [Finset.insert_subset_iff, hm1, hm2, hm3], (ha _ habc).isNClique⟩
  · rw [map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨a,b,c⟩ habc
    obtain ⟨_,_,_,hab,hbc,hca⟩ := ha _ habc
    exact boundary_tri hab.ne hbc.ne hca.ne

/-- An actual finset of unordered 3-cliques, each counted exactly once. -/
theorem Fills.exists_faces [Fintype α] {G : SimpleGraph α} {S : Finset α} {C : Chain α}
    (h : Fills G S C) : ∃ fs : Finset (Finset α),
      (∀ t ∈ fs, t ⊆ S ∧ G.IsNClique 3 t) ∧ (∑ t ∈ fs, faceBoundary t) = C := by
  obtain ⟨Z, hs, hb⟩ := h.exists_chain
  refine ⟨Finset.univ.filter (fun t => Z t ≠ 0), fun t ht => hs t (Finset.mem_filter.mp ht).2, ?_⟩
  rw [Finset.sum_filter, ← hb]
  change (∑ t : Finset α, if Z t ≠ 0 then faceBoundary t else 0) = ∑ t : Finset α, Z t • faceBoundary t
  apply Finset.sum_congr rfl
  intro t _
  rcases (show ∀ k : ZMod 2, k = 0 ∨ k = 1 by decide) (Z t) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Coefficient-function form of the grid list lemma. -/
theorem fill_loop_chain [Fintype α] {G : SimpleGraph α} {T : Finset α} (hT : T.card ≤ 4)
    (hd : NoChordlessFour G T) {a : α} {xs : List α} (hs : (a :: xs).toFinset ⊆ T)
    (hw : WalkOK G a xs a) : ∃ Z : Chain α,
      (∀ t, Z t ≠ 0 → t ⊆ (a :: xs).toFinset ∧ G.IsNClique 3 t) ∧ boundary Z = pathEdges a xs a :=
  (fill_loop hT hd hs hw).exists_chain

/-- Coefficient-function form: the boundary is the odd-edge chain, and every face
with nonzero coefficient is a 3-clique of the vertices actually visited. -/
theorem fill_walk_chain [Fintype α] {G : SimpleGraph α} {T : Finset α} (hT : T.card ≤ 4)
    (hd : NoChordlessFour G T) {a : α} (w : G.Walk a a) (hs : w.support.toFinset ⊆ T) :
    ∃ Z : Chain α, (∀ t, Z t ≠ 0 → t ⊆ w.support.toFinset ∧ G.IsNClique 3 t) ∧
      boundary Z = walkEdges w :=
  (fill_walk hT hd w hs).exists_chain

end GridFill
