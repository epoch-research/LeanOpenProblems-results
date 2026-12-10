import FormalConjecturesUtil

/-! # Link matchings and large codegree anchors -/

open Finset SimpleGraph
namespace E713

variable {V : Type*} (G : SimpleGraph V)

structure LinkConfig (k : ℕ) (x y : V) where
  left : Fin k → V
  right : Fin k → V
  injLeft : Function.Injective left
  injRight : Function.Injective right
  disj : ∀ i j, left i ≠ right j
  ax : ∀ i, G.Adj x (left i)
  edge : ∀ i, G.Adj (left i) (right i)
  ay : ∀ i, G.Adj y (right i)
  notY : ∀ i, left i ≠ y
  notX : ∀ i, right i ≠ x

def HasLink (k : ℕ) (x y : V) := Nonempty (LinkConfig G k x y)

namespace LinkConfig
variable {G : SimpleGraph V} {k : ℕ} {x y a b : V}

/-- Add one fresh pair of middle vertices to a link matching. -/
def cons (M : LinkConfig G k x y) (ha : G.Adj x a) (hb : G.Adj y b) (hab : G.Adj a b)
    (hya : a ≠ y) (hxb : b ≠ x)
    (hal : a ∉ Set.range M.left) (har : a ∉ Set.range M.right)
    (hbl : b ∉ Set.range M.left) (hbr : b ∉ Set.range M.right) : LinkConfig G (k+1) x y where
  left := Fin.cons a M.left
  right := Fin.cons b M.right
  injLeft := Fin.cons_injective_of_injective hal M.injLeft
  injRight := Fin.cons_injective_of_injective hbr M.injRight
  disj := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hab.ne
    · simpa using fun h => har ⟨_, h.symm⟩
    · simpa using fun h => hbl ⟨_, h⟩
    · simpa using M.disj i _
  ax := by
    intro i; exact Fin.cases (by simpa using ha) (fun i => by simpa using M.ax i) i
  ay := by
    intro i; exact Fin.cases (by simpa using hb) (fun i => by simpa using M.ay i) i
  edge := by
    intro i; exact Fin.cases (by simpa using hab) (fun i => by simpa using M.edge i) i
  notY := by
    intro i; exact Fin.cases (by simpa using hya) (fun i => by simpa using M.notY i) i
  notX := by
    intro i; exact Fin.cases (by simpa using hxb) (fun i => by simpa using M.notX i) i

def empty (x y : V) : LinkConfig G 0 x y where
  left := by intro i; exact Fin.elim0 i
  right := by intro i; exact Fin.elim0 i
  injLeft := by intro i; exact Fin.elim0 i
  injRight := by intro i; exact Fin.elim0 i
  disj := by intro i; exact Fin.elim0 i
  ax := by intro i; exact Fin.elim0 i
  ay := by intro i; exact Fin.elim0 i
  edge := by intro i; exact Fin.elim0 i
  notY := by intro i; exact Fin.elim0 i
  notX := by intro i; exact Fin.elim0 i

end LinkConfig

variable [Fintype V]

open scoped Classical in
noncomputable def commonF (x y : V) : Finset V := G.neighborFinset x ∩ G.neighborFinset y

@[simp] lemma mem_commonF {u x y : V} : u ∈ commonF G x y ↔ G.Adj x u ∧ G.Adj y u := by
  classical simp [commonF]

lemma commonF_comm (x y : V) : commonF G x y = commonF G y x := by
  classical exact inter_comm _ _

open scoped Classical in
noncomputable def anchors (K : ℕ) (x y : V) : Finset V :=
  (G.neighborFinset x).filter (fun u => u ≠ y ∧ K ≤ (commonF G y u).card)

@[simp] lemma mem_anchors {u x y : V} {K : ℕ} :
    u ∈ anchors G K x y ↔ G.Adj x u ∧ u ≠ y ∧ K ≤ (commonF G y u).card := by
  classical simp [anchors]

open scoped Classical in
/-- Sufficiently many distinct heavy anchors on either side of a root produce a book. -/
theorem hasLink_of_anchors {s K : ℕ} {x y : V}
    (hK : 2*s+2 ≤ K) (hn : s ≤ (anchors G K x y ∪ anchors G K y x).card) :
    HasLink G s x y := by
  classical
  obtain ⟨S, hS, hSCard⟩ := exists_subset_card_eq hn
  let A := anchors G K x y
  let ban := insert x (insert y S)
  let common (u : S) := if (u : V) ∈ A then commonF G y u else commonF G x u
  have hb : ban.card ≤ s + 2 := by
    calc _ ≤ (insert y S).card+1 := card_insert_le _ _
         _ ≤ S.card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) _
         _ = _ := by omega
  have hc (u : S) : K ≤ (common u).card := by
    dsimp [common]; split_ifs with hu
    · exact (mem_anchors G |>.mp hu).2.2
    · exact (mem_anchors G |>.mp <| (mem_union.mp (hS u.2)).resolve_left hu).2.2
  obtain ⟨f, hfinj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective'
      (fun u : S => common u \ ban)).mp (by
    intro I; rcases I.eq_empty_or_nonempty with hi | ⟨u,hu⟩
    · simp [hi]
    · calc _ ≤ s := by simpa [hSCard] using I.card_le_univ
           _ ≤ (common u \ ban).card := by
                have hs : (common u).card ≤ (common u \ ban).card + ban.card := card_le_card_sdiff_add_card
                have := hc u
                omega
           _ ≤ _ := card_le_card <| subset_biUnion_of_mem (fun u : S => common u \ ban) hu)
  have hcf (u : S) : f u ∈ common u := (mem_sdiff.mp (hf u)).1
  have fresh (u : S) : f u ≠ x ∧ f u ≠ y ∧ f u ∉ S := by
    simpa [ban, not_or] using (mem_sdiff.mp (hf u)).2
  let L (u : S) := if (u : V) ∈ A then (u : V) else f u
  let R (u : S) := if (u : V) ∈ A then f u else (u : V)
  have hfx (u v : S) : f u ≠ (v : V) := fun he => (fresh u).2.2 (he ▸ v.2)
  have hL : Function.Injective L := by
    intro u v h
    dsimp [L] at h; split_ifs at h <;> first | exact Subtype.ext h | exact hfinj h | exact False.elim (hfx _ _ h) | exact False.elim (hfx _ _ h.symm)
  have hR : Function.Injective R := by
    intro u v h
    dsimp [R] at h; split_ifs at h <;> first | exact Subtype.ext h | exact hfinj h | exact False.elim (hfx _ _ h) | exact False.elim (hfx _ _ h.symm)
  have hLR (u v : S) : L u ≠ R v := by
    dsimp [L,R]; split_ifs with hu hv hv
    · exact (hfx _ _).symm
    · intro h; exact hv (h ▸ hu)
    · intro h; exact hu (hfinj h ▸ hv)
    · exact hfx _ _
  let e := (S.equivFinOfCardEq hSCard).symm
  refine ⟨⟨fun i => L (e i), fun i => R (e i), hL.comp e.injective, hR.comp e.injective,
    fun i j => hLR _ _, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals intro i; have hcf' := hcf (e i); have ha := hS (e i).2
  all_goals simp only [L,R,common] at hcf' ⊢; split_ifs at hcf' ⊢ with h
  all_goals simp only [mem_union, mem_anchors] at ha
  all_goals first
    | exact ((mem_anchors G).mp h).1
    | exact ((mem_anchors G).mp h).2.1
    | exact ((mem_commonF G).mp hcf').1
    | exact ((mem_commonF G).mp hcf').2
    | exact ((mem_commonF G).mp hcf').2.symm
    | exact (fresh _).1
    | exact (fresh _).2.1
    | exact (ha.resolve_left fun ha => h ((mem_anchors G).mpr ha)).1
    | exact (ha.resolve_left fun ha => h ((mem_anchors G).mpr ha)).2.1

end E713

namespace E713
variable {V : Type*} (G : SimpleGraph V)

/-- Exclusion condition for `s` internally disjoint three-edge branches plus the root edge. -/
def LinkFree (s : ℕ) : Prop := ∀ x y, G.Adj x y → ¬ HasLink G s x y

variable [Fintype V]

/-- Maximality of a link matching gives a bounded-size cover by middle vertices. -/
theorem link_cover {s : ℕ} (hf : LinkFree G s) {x y : V} (hxy : G.Adj x y) :
    ∃ W : Finset V, W.card ≤ 2*s ∧ ∀ a b, G.Adj x a → G.Adj a b → G.Adj y b →
      a ≠ y → b ≠ x → (a ∈ W ∨ b ∈ W) := by
  classical
  let k := Nat.findGreatest (HasLink G · x y) s
  have hzero : HasLink G 0 x y := ⟨LinkConfig.empty x y⟩
  have hk : HasLink G k x y := Nat.findGreatest_spec (P := fun i => HasLink G i x y) (Nat.zero_le s) hzero
  have hks : k < s := lt_of_le_of_ne (Nat.findGreatest_le s) (fun he => hf x y hxy (he ▸ hk))
  obtain ⟨M⟩ := hk
  let W := Finset.univ.image M.left ∪ Finset.univ.image M.right
  refine ⟨W, ?_, ?_⟩
  · have := card_union_le (univ.image M.left) (univ.image M.right)
    have hl := card_image_le (f := M.left) (s := univ)
    have hr := card_image_le (f := M.right) (s := univ)
    simp only [Finset.card_univ, Fintype.card_fin] at hl hr
    dsimp [W]; omega
  · intro a b ha hab hb hay hbx
    by_contra! h
    have hfa (u : V) : u ∉ W → u ∉ Set.range M.left ∧ u ∉ Set.range M.right := by
      simp only [W, mem_union, mem_image, mem_univ, true_and, not_or, Set.mem_range]
      exact fun he => he
    have h₁ := hfa _ h.1
    have h₂ := hfa _ h.2
    have he : HasLink G (k+1) x y := ⟨M.cons ha hb hab hay hbx h₁.1 h₁.2 h₂.1 h₂.2⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) hks he

open scoped Classical in
/-- A local estimate: for all but a bounded number of `z` at an ordered root edge
`xy`, the codegree of `(x,z)` is at most one plus the number of heavy anchors. -/
theorem bad_neighbor_count {s K : ℕ} (hf : LinkFree G s) {x y : V} (hxy : G.Adj x y) :
    ((G.neighborFinset y).filter (fun z => (anchors G K x y).card + 1 < (commonF G x z).card)).card ≤
      1 + 2*s*(K+1) := by
  classical
  obtain ⟨W, hW, hcov⟩ := link_cover G hf hxy
  let D := W.filter (fun w => (commonF G y w).card < K)
  let U := D.biUnion (commonF G y)
  have hU : U.card ≤ 2*s*K := by
    calc _ ≤ ∑ w ∈ D, (commonF G y w).card := card_biUnion_le
         _ ≤ ∑ _w ∈ D, K := sum_le_sum (fun w hw => (mem_filter.mp hw).2.le)
         _ = D.card * K := by simp
         _ ≤ _ := Nat.mul_le_mul_right _ <| le_trans (card_filter_le _ _) hW
  have hsub : (G.neighborFinset y).filter
      (fun z => (anchors G K x y).card + 1 < (commonF G x z).card) ⊆ insert x (W ∪ U) := by
    intro z hz
    obtain ⟨hz,hbad⟩ := mem_filter.mp hz
    have hyz := (G.mem_neighborFinset _ _).mp hz
    by_cases hzx : z = x
    · simp [hzx]
    apply mem_insert_of_mem
    by_contra! hn
    have hs : commonF G x z ⊆ insert y (anchors G K x y) := by
      intro w hw
      rcases eq_or_ne w y with rfl | hwy
      · simp
      apply mem_insert_of_mem
      rcases (mem_commonF _).mp hw with ⟨hxw,hzw⟩
      refine (mem_anchors _).mpr ⟨hxw,hwy, ?_⟩
      by_contra! hlt
      have hwW := (hcov w z hxw hzw.symm hyz hwy hzx).resolve_right fun h => hn (mem_union_left _ h)
      have hwD : w ∈ D := mem_filter.mpr ⟨hwW,hlt⟩
      have hzU : z ∈ U := mem_biUnion.mpr ⟨w,hwD,(mem_commonF _).mpr ⟨hyz,hzw.symm⟩⟩
      exact hn (mem_union_right W hzU)
    exact (Nat.not_le.mpr hbad) ((card_le_card hs).trans <| card_insert_le _ _)
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ (W ∪ U).card + 1 := card_insert_le _ _
    _ ≤ W.card + U.card + 1 := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ _ := by nlinarith

end E713
