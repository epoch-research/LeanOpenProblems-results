import FormalConjecturesUtil

/-! # Codegree routing regions and connected dominating sets -/

set_option linter.unusedSectionVars false

open SimpleGraph
open scoped BigOperators

namespace Erdos184.Router

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Independence-number upper bound on the indicated set, using ambient vertices. -/
def IndepBound (J : SimpleGraph V) (s : Finset V) (k : ℕ) : Prop :=
  ∀ t ⊆ s, J.IsIndepSet (t : Set V) → t.card ≤ k

lemma IndepBound.mono {J : SimpleGraph V} {s t : Finset V} {k : ℕ}
    (h : IndepBound J s k) (ht : t ⊆ s) : IndepBound J t k :=
  fun u hu => h u (hu.trans ht)

/-- Bonferroni's pair correction, in the form needed for the codegree graph. -/
lemma neighborhoods_card {A : Type*} [DecidableEq A] (s : Finset A)
    (N : A → Finset V) (d c : ℕ) (hd : ∀ a ∈ s, d ≤ (N a).card)
    (hc : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (N a ∩ N b).card ≤ c) :
    s.card * d ≤ (s.biUnion N).card + s.card.choose 2 * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ih' := ih (fun b hb => hd b (Finset.mem_insert_of_mem hb))
      (fun b hb u hu => hc b (Finset.mem_insert_of_mem hb) u (Finset.mem_insert_of_mem hu))
    have ha' := hd a (Finset.mem_insert_self a s)
    have hle : (N a ∩ s.biUnion N).card ≤ s.card * c := by
      rw [Finset.inter_biUnion]
      calc
        _ ≤ ∑ b ∈ s, (N a ∩ N b).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ s, c := Finset.sum_le_sum fun b hb =>
          hc a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) (by aesop)
        _ = _ := by simp
    have hun := Finset.card_union_add_card_inter (N a) (s.biUnion N)
    simp only [Finset.card_insert_of_notMem ha, Finset.biUnion_insert]
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

/-- The graph joining distinct terminals with at least `c` common neighbors (in `N`). -/
def codegreeGraph {A : Type*} (N : A → Finset V) (c : ℕ) : SimpleGraph A where
  Adj a b := a ≠ b ∧ c ≤ (N a ∩ N b).card
  symm := ⟨by rintro a b ⟨h, h'⟩; exact ⟨h.symm, Finset.inter_comm (N b) (N a) ▸ h'⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

lemma indepBound_codegree {A : Type*} [Fintype A] [DecidableEq A]
    (s : Finset A) (N : A → Finset V) (d c k : ℕ) (hd : ∀ a ∈ s, d ≤ (N a).card)
    (hn : Fintype.card V + (k+1).choose 2 * c < (k+1)*d) :
    IndepBound (codegreeGraph N c) s k := by
  classical
  intro t ht it
  by_contra! bad
  obtain ⟨u, hu, hur⟩ := Finset.exists_subset_card_eq (show k+1 ≤ t.card by omega)
  have hup := neighborhoods_card u N d c (fun a ha => hd a (ht (hu ha))) (by
    intro a ha b hb hne
    by_contra! hc
    exact it (hu ha) (hu hb) hne ⟨hne, hc.le⟩)
  rw [hur] at hup
  have := Finset.card_le_univ (u.biUnion N)
  omega

/-- Adjacency separation includes disjointness. -/
def Separated (J : SimpleGraph V) (s t : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ t, u ≠ v ∧ ¬ J.Adj u v

lemma Separated.symm {J : SimpleGraph V} {s t : Finset V} (h : Separated J s t) :
    Separated J t s := by
  intro u hu v hv
  exact ⟨(h v hv u hu).1.symm, fun e => (h v hv u hu).2 e.symm⟩

lemma Separated.mono {J : SimpleGraph V} {s t s' t' : Finset V}
    (h : Separated J s t) (hs : s' ⊆ s) (ht : t' ⊆ t) : Separated J s' t' :=
  fun u hu v hv => h u (hs hu) v (ht hv)

lemma Separated.disjoint {J : SimpleGraph V} {s t : Finset V} (h : Separated J s t) :
    Disjoint s t := Finset.disjoint_left.mpr fun u hu hv => (h u hu u hv).1 rfl

abbrev RegionConnected (J : SimpleGraph V) (s : Finset V) : Prop :=
  (J.induce (s : Set V)).Preconnected

/-- Preconnectivity after all deletions of fewer than `h` vertices. Small complete pieces allowed. -/
def Robust (J : SimpleGraph V) (s : Finset V) (h : ℕ) : Prop :=
  ∀ z ⊆ s, z.card < h → RegionConnected J (s \ z)

lemma split_of_not_preconnected {J : SimpleGraph V} {s : Finset V}
    (hh : ¬RegionConnected J s) :
    ∃ a b : Finset V, a.Nonempty ∧ b.Nonempty ∧ a ∪ b = s ∧ Separated J a b := by
  classical
  obtain ⟨⟨u,hu⟩, ⟨v,hv⟩, hnot⟩ := Classical.not_forall.mp hh |>.imp fun w => Classical.not_forall.mp
  let a := s.filter fun x => ∃ hx : x ∈ s, (J.induce (s : Set V)).Reachable ⟨u,hu⟩ ⟨x,hx⟩
  have ha : ∀ x, x ∈ a ↔ ∃ hx : x ∈ s, (J.induce (s : Set V)).Reachable ⟨u,hu⟩ ⟨x,hx⟩ := by
    intro x
    simp only [a, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
  have hs : a ⊆ s := Finset.filter_subset ..
  refine ⟨a, s \ a, ⟨u, (ha u).2 ⟨hu, .rfl⟩⟩,
    ⟨v, Finset.mem_sdiff.mpr ⟨hv, fun h => hnot ((ha v).1 h).choose_spec⟩⟩,
    Finset.union_sdiff_of_subset hs, ?_⟩
  rintro x hx y hy
  rcases Finset.mem_sdiff.mp hy with ⟨hys, hya⟩
  rcases (ha x).1 hx with ⟨hxs, hreach⟩
  refine ⟨by rintro rfl; exact hya hx, fun he => hya <| (ha y).2 ⟨hys, ?_⟩⟩
  exact hreach.trans (show (J.induce (s : Set V)).Adj ⟨x,hxs⟩ ⟨y,hys⟩ from he).reachable

/-- A collection of disjoint nonempty regions with no edges across them. -/
structure Regions (J : SimpleGraph V) (s : Finset V) (P : Finset (Finset V)) : Prop where
  inside : ∀ a ∈ P, a ⊆ s
  nonempty : ∀ a ∈ P, Finset.Nonempty a
  apart : (P : Set (Finset V)).Pairwise (Separated J)

lemma Regions.card_le {J : SimpleGraph V} {s : Finset V} {P : Finset (Finset V)} {k : ℕ}
    (hp : Regions J s P) (h : IndepBound J s k) : P.card ≤ k := by
  classical
  choose f hf using hp.nonempty
  let g (p : ↥P) := f p.1 p.2
  have hg (p : ↥P) : g p ∈ p.1 := hf p.1 p.2
  have hi : Function.Injective g := by
    intro p q he
    by_contra! hne
    exact (hp.apart p.2 q.2 (Subtype.val_injective.ne hne) _ (hg p) _ (hg q)).1 he
  have hind := h (Finset.univ.image g) (by
    intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hp.inside _ i.2 (hg i)) (by
    rintro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact (hp.apart i.2 j.2 (fun he => hxy <| congrArg g <| Subtype.ext he) _ (hg i) _ (hg j)).2)
  simpa [Finset.card_image_of_injective _ hi] using hind

lemma Regions.cover_inside {J : SimpleGraph V} {s : Finset V} {P : Finset (Finset V)}
    (hp : Regions J s P) : P.biUnion id ⊆ s := by
  intro v hv
  obtain ⟨b,hb,hv⟩ := Finset.mem_biUnion.mp hv
  exact hp.inside b hb hv

/-- Split off small separators until the residual components are robust. -/
lemma exists_robust_regions (J : SimpleGraph V) (s : Finset V) (h : ℕ) (hs : s.Nonempty) :
    ∃ P : Finset (Finset V), Regions J s P ∧ (∀ a ∈ P, Robust J a h) ∧
      (s \ P.biUnion id).card + h ≤ h*P.card := by
  classical
  let Q := Finset.univ.filter (Regions J s)
  let score (P : Finset (Finset V)) := (P.biUnion id).card + h*P.card
  have sing : {s} ∈ Q := by
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by simp, by simpa, by simp⟩
  obtain ⟨P, hp, hmax⟩ := Finset.exists_max_image Q score ⟨_, sing⟩
  have hP := (Finset.mem_filter.mp hp).2
  refine ⟨P, hP, ?_, ?_⟩
  · intro t ht
    by_contra! bad
    obtain ⟨z, hzt, hzc, hnc⟩ : ∃ z ⊆ t, z.card < h ∧ ¬ RegionConnected J (t \ z) := by
      simpa [Robust, not_forall] using bad
    obtain ⟨a,b,ha,hb,hab,sep⟩ := split_of_not_preconnected hnc
    have hat : a ⊆ t := fun x hx => Finset.mem_sdiff.mp (hab ▸ Finset.mem_union_left b hx) |>.1
    have hbt : b ⊆ t := fun x hx => Finset.mem_sdiff.mp (hab ▸ Finset.mem_union_right a hx) |>.1
    let P' := P.erase t
    have sep' : ∀ j ∈ P', Separated J t j := by
      intro j hj
      exact hP.apart ht (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm
    have ha' : a ∉ P' := fun ha' => (sep' _ ha' _ (hat ha.choose_spec) _ ha.choose_spec).1 rfl
    have hb' : b ∉ P' := fun hb' => (sep' _ hb' _ (hbt hb.choose_spec) _ hb.choose_spec).1 rfl
    have hne : a ≠ b := fun he => (sep _ ha.choose_spec _ (he ▸ ha.choose_spec)).1 rfl
    let P'' := insert a (insert b P')
    have hpp : Regions J s P'' := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [P'', Finset.forall_mem_insert]
        exact ⟨hat.trans (hP.inside _ ht), hbt.trans (hP.inside _ ht),
          fun j hj => hP.inside j (Finset.mem_of_mem_erase hj)⟩
      · simp only [P'', Finset.forall_mem_insert]
        exact ⟨ha, hb, fun j hj => hP.nonempty j (Finset.mem_of_mem_erase hj)⟩
      · intro j hj l hl hne'
        simp only [P'', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hj hl
        rcases hj with rfl | rfl | hj <;> rcases hl with rfl | rfl | hl
        · exact False.elim (hne' rfl)
        · exact sep
        · exact (sep' _ hl).mono hat (by rfl)
        · exact sep.symm
        · exact False.elim (hne' rfl)
        · exact (sep' _ hl).mono hbt (by rfl)
        · exact ((sep' _ hj).mono hat (by rfl)).symm
        · exact ((sep' _ hj).mono hbt (by rfl)).symm
        · exact hP.apart (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hl) hne'
    have hnP := hmax P'' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpp⟩)
    have hsub : P.biUnion id ⊆ P''.biUnion id ∪ z := by
      intro x hx
      obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hx
      by_cases hjt : j = t
      · subst j
        by_cases hzx : x ∈ z
        · exact Finset.mem_union_right _ hzx
        · have hmem : x ∈ a ∪ b := hab ▸ Finset.mem_sdiff.mpr ⟨hx,hzx⟩
          rcases Finset.mem_union.mp hmem with hxa | hxb
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, by simp [P''], hxa⟩)
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨b, by simp [P''], hxb⟩)
      · exact Finset.mem_union_left _ <| Finset.mem_biUnion.mpr ⟨j,
          Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <| Finset.mem_erase.mpr ⟨hjt,hj⟩,hx⟩
    have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
    have hp'' : P''.card = P.card+1 := by
      simp [P'', hne, ha', hb', P', Finset.card_erase_of_mem ht]
      have := Finset.card_pos.mpr (⟨t, ht⟩ : P.Nonempty)
      omega
    simp only [score, hp'', Nat.mul_add, Nat.mul_one] at hnP
    omega
  · have hn := hmax {s} sing
    simp [score] at hn
    have := Finset.card_sdiff_add_card_eq_card hP.cover_inside
    omega

/-- Dominates the indicated target vertices. -/
def Dominates (J : SimpleGraph V) (d s : Finset V) : Prop :=
  ∀ x ∈ s, x ∈ d ∨ ∃ y ∈ d, J.Adj y x

lemma Dominates.mono_target {J : SimpleGraph V} {d s u : Finset V}
    (hd : Dominates J d s) (hs : u ⊆ s) : Dominates J d u :=
  fun x hx => hd x (hs hx)

lemma preconnected_insert_of_adj {J : SimpleGraph V} {s : Finset V} {x y : V}
    (h : RegionConnected J s) (hy : y ∈ s) (he : J.Adj x y) :
    RegionConnected J (insert x s) := by
  classical
  have hs : (J.induce {x}).Preconnected := by simp [Preconnected]
  have hh := (connected_induce_union hs h (Set.mem_singleton x) (show y ∈ (s:Set V) from hy) he).preconnected
  have heq : ((insert x s : Finset V) : Set V) = {x} ∪ (s : Set V) := by ext v; simp
  unfold RegionConnected
  rw [heq]
  exact hh

/-- A connected graph has a connected dominating set of order at most twice its
independence number. -/
lemma exists_small_cds (J : SimpleGraph V) (s : Finset V) {k : ℕ}
    (hi : IndepBound J s k) (hc : RegionConnected J s) (hn : s.Nonempty) :
    ∃ d ⊆ s, d.Nonempty ∧ RegionConnected J d ∧ Dominates J d s ∧ d.card ≤ 2*k := by
  classical
  let good (u : Finset V) : Prop := u ⊆ s ∧ u.Nonempty ∧ RegionConnected J u ∧
    ∃ r ⊆ u, J.IsIndepSet (r : Set V) ∧ u.card ≤ 2*r.card
  let T := Finset.univ.filter good
  obtain ⟨v, hv⟩ := hn
  have hg1 : good {v} := by
    refine ⟨by simpa, by simp, (by
      rintro ⟨a,ha⟩ ⟨b,hb⟩
      obtain rfl : a = v := Finset.mem_singleton.mp ha
      obtain rfl : b = a := Finset.mem_singleton.mp hb
      exact .rfl),
      {v}, by rfl, ?_, by simp⟩
    simp [IsIndepSet]
  obtain ⟨d, hdT, hmax⟩ := Finset.exists_max_image T Finset.card
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1⟩⟩
  rcases (Finset.mem_filter.mp hdT).2 with ⟨hds, hdn, hdc, r, hrd, hri, hcr⟩
  refine ⟨d, hds, hdn, hdc, ?_, hcr.trans <| Nat.mul_le_mul_left 2 (hi _ (hrd.trans hds) hri)⟩
  intro x hx
  by_contra! bad
  let Dom : Set ↥(s : Set V) := { w | w.val ∈ d ∨ ∃ y ∈ d, J.Adj y w.val }
  have hx' : ⟨x,hx⟩ ∉ Dom := by simpa [Dom] using bad
  let a := hdn.choose
  have ha : a ∈ d := hdn.choose_spec
  have ha' : ⟨a, hds ha⟩ ∈ Dom := Or.inl ha
  obtain ⟨e, -, eb, en⟩ := (hc ⟨a,hds ha⟩ ⟨x,hx⟩).some.exists_boundary_dart Dom ha' hx'
  let y := e.fst.val
  let z := e.snd.val
  have he : J.Adj y z := e.adj
  have eys : y ∈ s := e.fst.property
  have ezs : z ∈ s := e.snd.property
  have ezy : z ≠ y := he.ne.symm
  have hzn : z ∉ d := fun h => en (Or.inl h)
  have hzna : ∀ u ∈ d, ¬J.Adj u z := fun u hu ha => en (Or.inr ⟨u,hu,ha⟩)
  have eyn : y ∉ d := fun h => hzna y h he
  obtain ⟨u, hud, huy⟩ : ∃ u ∈ d, J.Adj u y := eb.resolve_left eyn
  have hdis : z ∉ insert y d := by simp [ezy, hzn]
  have hrs : z ∉ r := fun h => hzn (hrd h)
  let d' := insert z (insert y d)
  have hd'in : d' ⊆ s := Finset.insert_subset ezs (Finset.insert_subset eys hds)
  have hd'c : RegionConnected J d' :=
    preconnected_insert_of_adj (preconnected_insert_of_adj hdc hud huy.symm)
      (Finset.mem_insert_self y d) he.symm
  have hr'i : J.IsIndepSet (↑(insert z r) : Set V) := by
    intro j hj l hl hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hj hl
    rcases hj with rfl | hj <;> rcases hl with rfl | hl
    · exact False.elim (hne rfl)
    · exact fun ha => hzna _ (hrd hl) ha.symm
    · exact hzna _ (hrd hj)
    · exact hri hj hl hne
  have hd'g : good d' := by
    refine ⟨hd'in, Finset.insert_nonempty _ _, hd'c, insert z r,
      Finset.insert_subset_insert z (hrd.trans (Finset.subset_insert y d)), hr'i, ?_⟩
    simp only [d', Finset.card_insert_of_notMem hdis, Finset.card_insert_of_notMem eyn,
      Finset.card_insert_of_notMem hrs]; omega
  have hh := hmax d' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd'g⟩)
  simp [d', Finset.card_insert_of_notMem hdis, Finset.card_insert_of_notMem eyn] at hh

/-- Packing many internally connected, pairwise disjoint dominating sets in a robust region. -/
lemma pack_dominating_sets (J : SimpleGraph V) (s : Finset V) {h k : ℕ}
    (hr : Robust J s h) (hi : IndepBound J s k)
    (t : ℕ) (hsh : t*(2*k) ≤ h) (hsn : t*(2*k) ≤ s.card) (hk : 0 < k) :
    ∃ D : Finset (Finset V), D.card = t ∧ (D : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ d ∈ D, d ⊆ s ∧ d.Nonempty ∧ d.card ≤ 2*k ∧ RegionConnected J d ∧
        Dominates J d (s \ D.biUnion id)) := by
  classical
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul] at hsh hsn
    obtain ⟨D, hDt, hpd, hD⟩ := ih (by omega) (by omega)
    let z := D.biUnion id
    have hzs : z ⊆ s := by intro x hx; obtain ⟨u,hu,hxu⟩ := Finset.mem_biUnion.mp hx; exact (hD u hu).1 hxu
    have hzc : z.card ≤ t*(2*k) := calc
      _ ≤ ∑ d ∈ D, d.card := Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ D, 2*k := Finset.sum_le_sum fun d hd => (hD d hd).2.2.1
      _ = _ := by simp [hDt]
    have hjn : (s \ z).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.card_sdiff_add_card_eq_card hzs
      omega
    obtain ⟨d, hdu, hdn, hdc, hdDom, hdcard⟩ := exists_small_cds J (s \ z)
      (hi.mono Finset.sdiff_subset) (hr z hzs (by omega)) hjn
    have hdis (j) (hj : j ∈ D) : Disjoint d j := by
      apply Finset.disjoint_left.mpr
      intro v hv hve
      exact (Finset.mem_sdiff.mp (hdu hv)).2 (Finset.mem_biUnion.mpr ⟨j,hj,hve⟩)
    have hnD : d ∉ D := fun hh => (Finset.disjoint_left.mp (hdis _ hh) hdn.choose_spec hdn.choose_spec)
    refine ⟨insert d D, by simp [hnD,hDt], ?_, ?_⟩
    · intro j hj l hl hjl
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hj hl
      rcases hj with rfl|hj <;> rcases hl with rfl|hl
      · exact False.elim (hjl rfl)
      · exact hdis l hl
      · exact (hdis j hj).symm
      · exact hpd hj hl hjl
    · have hsub : s \ (insert d D).biUnion id ⊆ s \ z := by
        intro x hx
        have he := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨he.1, fun hh => he.2 (by simpa [Finset.biUnion_insert, hh, z] using Or.inr hh : x ∈ (insert d D).biUnion id)⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨hdu.trans Finset.sdiff_subset, hdn, hdcard, hdc, hdDom.mono_target hsub⟩
      · obtain ⟨h1,h2,h3,h4,h5⟩ := hD j hj
        exact ⟨h1,h2,h3,h4,h5.mono_target hsub⟩

end Erdos184.Router