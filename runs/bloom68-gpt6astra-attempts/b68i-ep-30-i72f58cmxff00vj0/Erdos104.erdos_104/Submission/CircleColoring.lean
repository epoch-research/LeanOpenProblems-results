import Submission.Recovery

/-!
# Owner-exempt finite circle coloring

The main geometric result is `exists_unitCircle_owner_exempt`: for a finite family
of designated three-vertex sets with distinct incident unit-circle owners, at least
one eighth survive, while their shadow has at most `n(n-1)` triangles that themselves
lie on a unit circle. Positions are injective. No extra geometric/counting hypothesis
or edge-disjointness hypothesis is needed.

The finite incidence-system result `exists_owner_exempt_with_bound` exposes the
three-point uniqueness and two-circles-per-pair hypotheses. Its averaging proof is
finite counting, not an assumed survival-probability estimate. Colors at the same
vertex on different circles are independent. The owner's circle is exempt, and
extraction always retains whole designated objects.

This is not a proof of Erdős 104. In particular no claim about all shadow triangles,
local linearity of the resulting shadow, or an `o(n²)` estimate is made.
-/

open scoped BigOperators

namespace OwnerExemptColoring

open Classical

/-- Binary vertex colors, separately for every circle label. -/
abbrev Coloring (C V : Type*) := C → V → Bool

section Counting

variable {C V I : Type*} [Fintype C] [Fintype V]

/-- One bichromatic pair on each of a set of distinct circle labels. -/
def Satisfies (S : Finset C) (a b : C → V) (χ : Coloring C V) : Prop :=
  ∀ c ∈ S, χ c (a c) ≠ χ c (b c)

/-- Repairing one bit on each constrained circle loses at most `2 ^ S.card`
possible inputs. This is a finite counting proof, with no probability axioms. -/
theorem coloring_count (S : Finset C) (a b : C → V)
    (hab : ∀ c ∈ S, a c ≠ b c) :
    Fintype.card (Coloring C V) ≤
      2 ^ S.card * (Finset.univ.filter (Satisfies S a b)).card := by
  classical
  let repair : Coloring C V → Coloring C V := fun χ c v =>
    if c ∈ S ∧ v = a c then !(χ c (b c)) else χ c v
  have good (χ : Coloring C V) : Satisfies S a b (repair χ) := by
    intro c hc
    have hba : b c ≠ a c := (hab c hc).symm
    simp [repair, hc, hba]
  let f : Coloring C V →
      {χ : Coloring C V // Satisfies S a b χ} × (↥S → Bool) :=
    fun χ => (⟨repair χ, good χ⟩, fun c => χ c (a c))
  have hf : Function.Injective f := by
    intro χ ψ he
    have hr : repair χ = repair ψ := congrArg (fun x => x.1.val) he
    have hs : (fun c : ↥S => χ c (a c)) = (fun c : ↥S => ψ c (a c)) :=
      congrArg Prod.snd he
    funext c v
    by_cases h : c ∈ S ∧ v = a c
    · simpa [h.2] using congrFun hs ⟨c, h.1⟩
    · have hv := congrFun (congrFun hr c) v
      simpa only [repair, if_neg h] using hv
  have h := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, Fintype.card_subtype, mul_comm] using h

/-- Averaging the independent-circle constraints retains at least one eighth of
any finite family of objects having at most three constraints each. -/
theorem exists_coloring_eighth (T : Finset I) (S : I → Finset C)
    (a b : I → C → V)
    (hab : ∀ t ∈ T, ∀ c ∈ S t, a t c ≠ b t c)
    (hthree : ∀ t ∈ T, (S t).card ≤ 3) :
    ∃ χ : Coloring C V,
      T.card ≤ 8 * (T.filter fun t => Satisfies (S t) (a t) (b t) χ).card := by
  classical
  let r : I → Coloring C V → Prop := fun t χ => Satisfies (S t) (a t) (b t) χ
  have hlocal (t : I) (ht : t ∈ T) :
      Fintype.card (Coloring C V) ≤
        8 * (Finset.univ.filter (r t)).card := by
    have hpow : 2 ^ (S t).card ≤ 8 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (hthree t ht))
    exact (coloring_count (S t) (a t) (b t) (hab t ht)).trans
      (Nat.mul_le_mul_right _ hpow)
  have hsum : T.card * Fintype.card (Coloring C V) ≤
      8 * ∑ χ : Coloring C V, (T.filter fun t => r t χ).card := by
    calc
      _ = ∑ t ∈ T, Fintype.card (Coloring C V) := by simp
      _ ≤ ∑ t ∈ T, 8 * (Finset.univ.filter (r t)).card :=
        Finset.sum_le_sum hlocal
      _ = 8 * ∑ χ : Coloring C V, (T.filter fun t => r t χ).card := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
  by_contra hn
  have hlt (χ : Coloring C V) : 8 * (T.filter fun t => r t χ).card < T.card := by
    exact Nat.lt_of_not_ge (fun h => hn ⟨χ, h⟩)
  have hstrict : (∑ χ : Coloring C V, 8 * (T.filter fun t => r t χ).card) <
      ∑ _χ : Coloring C V, T.card := by
    apply Finset.sum_lt_sum
    · intro χ _
      exact (hlt χ).le
    · exact ⟨fun _ _ => false, Finset.mem_univ _, hlt _⟩
  rw [← Finset.mul_sum] at hstrict
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hstrict
  rw [Nat.mul_comm] at hsum
  omega

end Counting

section Incidence

variable {C V I : Type*} [Fintype C]

/-- Circles other than the owner that contain a pair of the designated object. -/
noncomputable def constraintCircles (circle : C → Finset V)
    (vertices : I → Finset V) (owner : I → C) (t : I) : Finset C :=
  Finset.univ.filter fun c => c ≠ owner t ∧ 2 ≤ (vertices t ∩ circle c).card

/-- All pairs on nonowner circles must be bichromatic. No restriction is made
on the object's own circle. -/
def Survives (circle : C → Finset V) (vertices : I → Finset V)
    (owner : I → C) (χ : Coloring C V) (t : I) : Prop :=
  ∀ c, c ≠ owner t → ∀ a ∈ vertices t, ∀ b ∈ vertices t,
    a ≠ b → a ∈ circle c → b ∈ circle c → χ c a ≠ χ c b

/-- The pair multiplicity bound, including the owner, gives at most three
nonowner constraints for a three-vertex object. -/
theorem constraintCircles_card_le_three (circle : C → Finset V)
    (vertices : I → Finset V) (owner : I → C) (t : I)
    (hcard : (vertices t).card = 3) (hown : vertices t ⊆ circle (owner t))
    (hpair : ∀ p : Finset V, p.card = 2 →
      (Finset.univ.filter fun c => p ⊆ circle c).card ≤ 2) :
    (constraintCircles circle vertices owner t).card ≤ 3 := by
  classical
  let S := constraintCircles circle vertices owner t
  let B := (vertices t).powersetCard 2
  let r : C → Finset V → Prop := fun c p => p ⊆ circle c
  have hlo : ∀ c ∈ S, 1 ≤ (Finset.bipartiteAbove r B c).card := by
    intro c hc
    have hc' := (Finset.mem_filter.mp hc).2.2
    obtain ⟨p, hp, hpc⟩ := Finset.exists_subset_card_eq hc'
    apply Finset.card_pos.mpr
    refine ⟨p, Finset.mem_filter.mpr ⟨?_, hp.trans Finset.inter_subset_right⟩⟩
    exact Finset.mem_powersetCard.mpr ⟨hp.trans Finset.inter_subset_left, hpc⟩
  have hhi : ∀ p ∈ B, (Finset.bipartiteBelow r S p).card ≤ 1 := by
    intro p hp
    obtain ⟨hpv, hpc⟩ := Finset.mem_powersetCard.mp hp
    let A := Finset.univ.filter fun c => p ⊆ circle c
    have ho : owner t ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hpv.trans hown⟩
    have hsub : Finset.bipartiteBelow r S p ⊆ A.erase (owner t) := by
      intro c hc
      obtain ⟨hcS, hpc⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hcS).2.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ho] at hle
    have hb := hpair p hpc
    dsimp [A] at hle
    omega
  have h := Finset.card_mul_le_card_mul r hlo hhi
  simpa [S, B, Finset.card_powersetCard, hcard] using h

/-- Three-point uniqueness ensures that a nonowner constraint circle contains
exactly two, not all three, vertices of the object. -/
theorem constraint_inter_card (circle : C → Finset V)
    (vertices : I → Finset V) (owner : I → C) (t : I)
    (hcard : (vertices t).card = 3)
    (hunique : ∀ c, vertices t ⊆ circle c → c = owner t)
    {c : C} (hc : c ∈ constraintCircles circle vertices owner t) :
    (vertices t ∩ circle c).card = 2 := by
  have h := (Finset.mem_filter.mp hc).2
  have hle : (vertices t ∩ circle c).card ≤ 3 := by
    simpa [hcard] using Finset.card_le_card
      (Finset.inter_subset_left : vertices t ∩ circle c ⊆ vertices t)
  have hne : (vertices t ∩ circle c).card ≠ 3 := by
    intro he
    have heq : vertices t ∩ circle c = vertices t :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    apply h.1
    apply hunique
    rw [← heq]
    exact Finset.inter_subset_right
  omega

variable [Fintype V]

/-- Unconditional finite owner-exempt extraction under explicit incidence
hypotheses: three vertices per object, an incident owner, three-point uniqueness,
and at most two circles through a pair. Whole objects, not individual edges, are
retained. The inequality is the strong integral form of retaining at least `|T|/8`.
No distinct-owner or edge-disjointness assumption is needed for this extraction. -/
theorem exists_owner_exempt (T : Finset I) (circle : C → Finset V)
    (vertices : I → Finset V) (owner : I → C)
    (hcard : ∀ t ∈ T, (vertices t).card = 3)
    (hown : ∀ t ∈ T, vertices t ⊆ circle (owner t))
    (hunique : ∀ t ∈ T, ∀ c, vertices t ⊆ circle c → c = owner t)
    (hpair : ∀ p : Finset V, p.card = 2 →
      (Finset.univ.filter fun c => p ⊆ circle c).card ≤ 2) :
    ∃ (χ : Coloring C V) (R : Finset I), R ⊆ T ∧ T.card ≤ 8 * R.card ∧
      ∀ t ∈ R, Survives circle vertices owner χ t := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hT
    have hv : (vertices t₀).Nonempty := Finset.card_pos.mp (by rw [hcard t₀ ht₀]; decide)
    let : Nonempty V := ⟨hv.choose⟩
    let S := constraintCircles circle vertices owner
    have hex : ∀ t c, ∃ a b : V, t ∈ T → c ∈ S t →
        a ≠ b ∧ vertices t ∩ circle c = {a, b} := by
      intro t c
      by_cases h : t ∈ T ∧ c ∈ S t
      · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp
          (constraint_inter_card circle vertices owner t (hcard t h.1) (hunique t h.1) h.2)
        exact ⟨a, b, fun _ _ => ⟨hab, he⟩⟩
      · exact ⟨Classical.arbitrary V, Classical.arbitrary V,
          fun ht hc => (h ⟨ht, hc⟩).elim⟩
    choose a b hp using hex
    obtain ⟨χ, hχ⟩ := exists_coloring_eighth T S a b
      (fun t ht c hc => (hp t c ht hc).1)
      (fun t ht => constraintCircles_card_le_three circle vertices owner t
        (hcard t ht) (hown t ht) hpair)
    refine ⟨χ, T.filter (fun t => Satisfies (S t) (a t) (b t) χ),
      Finset.filter_subset _ _, hχ, ?_⟩
    intro t ht c hco x hx y hy hxy hxc hyc
    obtain ⟨ht, hgood⟩ := Finset.mem_filter.mp ht
    have hsub : ({x, y} : Finset V) ⊆ vertices t ∩ circle c := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hx, hxc⟩
      · exact Finset.mem_inter.mpr ⟨hy, hyc⟩
    have hc : c ∈ S t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hco, by
      simpa [Finset.card_pair hxy] using Finset.card_le_card hsub⟩
    have he := (hp t c ht hc).2
    have hxm : x = a t c ∨ x = b t c := by
      simpa [he] using (Finset.mem_inter.mpr ⟨hx, hxc⟩ : x ∈ vertices t ∩ circle c)
    have hym : y = a t c ∨ y = b t c := by
      simpa [he] using (Finset.mem_inter.mpr ⟨hy, hyc⟩ : y ∈ vertices t ∩ circle c)
    rcases hxm with rfl | rfl <;> rcases hym with rfl | rfl
    · exact (hxy rfl).elim
    · exact hgood c hc
    · exact (hgood c hc).symm
    · exact (hxy rfl).elim
  · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    subst T
    exact ⟨fun _ _ => false, ∅, by simp, by simp, by simp⟩

end Incidence

section Shadow

variable {C V I : Type*}

/-- An edge of the union of the retained whole designated triangles. -/
def ShadowEdge (vertices : I → Finset V) (R : Finset I) (a b : V) : Prop :=
  a ≠ b ∧ ∃ t ∈ R, a ∈ vertices t ∧ b ∈ vertices t

/-- An unordered three-vertex triangle in that shadow, designated or otherwise. -/
def IsShadowTriangle (vertices : I → Finset V) (R : Finset I) (u : Finset V) : Prop :=
  u.card = 3 ∧ ∀ a ∈ u, ∀ b ∈ u, a ≠ b → ShadowEdge vertices R a b

/-- Every retained designated triple remains a whole triangle in the shadow. -/
theorem retained_isShadowTriangle (vertices : I → Finset V) (R : Finset I)
    {t : I} (ht : t ∈ R) (hcard : (vertices t).card = 3) :
    IsShadowTriangle vertices R (vertices t) :=
  ⟨hcard, fun _ ha _ hb hab => ⟨hab, t, ht, ha, hb⟩⟩

/-- A monochromatic surviving edge on a circle must have an owner on that circle. -/
theorem monochromatic_edge_owned (circle : C → Finset V)
    (vertices : I → Finset V) (owner : I → C) (χ : Coloring C V) (R : Finset I)
    (hsurvive : ∀ t ∈ R, Survives circle vertices owner χ t)
    {c : C} {a b : V} (ha : a ∈ circle c) (hb : b ∈ circle c)
    (he : ShadowEdge vertices R a b) (hm : χ c a = χ c b) :
    ∃ t ∈ R, owner t = c ∧ ({a, b} : Finset V) ⊆ vertices t := by
  obtain ⟨hne, t, ht, hat, hbt⟩ := he
  refine ⟨t, ht, ?_, by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hat, hbt⟩⟩
  by_contra h
  exact hsurvive t ht c (fun he => h he.symm) a hat b hbt hne ha hb hm

/-- Every surviving shadow triangle lying on a circle contains an edge owned by
that circle. The owner's three edges are exempt; the whole circle is NOT asserted
to have a bipartite induced shadow. -/
theorem circle_triangle_has_owned_edge (circle : C → Finset V)
    (vertices : I → Finset V) (owner : I → C) (χ : Coloring C V) (R : Finset I)
    (hsurvive : ∀ t ∈ R, Survives circle vertices owner χ t)
    {c : C} {u : Finset V} (hu : IsShadowTriangle vertices R u)
    (huc : u ⊆ circle c) :
    ∃ p ∈ u.powersetCard 2, ∃ t ∈ R, owner t = c ∧ p ⊆ vertices t := by
  obtain ⟨hcard, hedge⟩ := hu
  have key (a : V) (ha : a ∈ u) (b : V) (hb : b ∈ u)
      (hab : a ≠ b) (hm : χ c a = χ c b) :
      ∃ p ∈ u.powersetCard 2, ∃ t ∈ R, owner t = c ∧ p ⊆ vertices t := by
    obtain ⟨t, ht, ho, hp⟩ := monochromatic_edge_owned circle vertices owner χ R
      hsurvive (huc ha) (huc hb) (hedge a ha b hb hab) hm
    exact ⟨{a, b}, Finset.mem_powersetCard.mpr
      ⟨by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨ha, hb⟩, Finset.card_pair hab⟩, t, ht, ho, hp⟩
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hcard
  have hm : χ c a = χ c b ∨ χ c a = χ c d ∨ χ c b = χ c d := by
    cases χ c a <;> cases χ c b <;> cases χ c d <;> simp_all
  rcases hm with hm | hm | hm
  · exact key a (by simp) b (by simp) hab hm
  · exact key a (by simp) d (by simp) had hm
  · exact key b (by simp) d (by simp) hbd hm

/-- The elementary numerical estimate used to charge three exempt edges. -/
lemma three_mul_sub_two_le_choose (r : ℕ) (hr : 3 ≤ r) :
    3 * (r - 2) ≤ r.choose 2 := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    change 3 * (r + 1 - 2) ≤ r + r.choose 2
    omega

lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    simpa [Nat.choose_one_right, Nat.mul_comm] using
      (Nat.add_one_mul_choose_eq n 1).symm

/-- All shadow triangles contained in a specified circle's vertex set. -/
noncomputable def circleTriangles (circle : C → Finset V)
    (vertices : I → Finset V) (R : Finset I) (c : C) : Finset (Finset V) :=
  ((circle c).powersetCard 3).filter (IsShadowTriangle vertices R)

/-- Distinct owners allow at most three exempt edges per circle. Counting their
possible third vertices gives the bound `choose(r,2)`. -/
theorem circleTriangles_card_le (circle : C → Finset V)
    (vertices : I → Finset V) (owner : I → C) (χ : Coloring C V) (R : Finset I)
    (hcard : ∀ t ∈ R, (vertices t).card = 3)
    (hown : ∀ t ∈ R, vertices t ⊆ circle (owner t))
    (hinj : Set.InjOn owner (R : Set I))
    (hsurvive : ∀ t ∈ R, Survives circle vertices owner χ t) (c : C) :
    (circleTriangles circle vertices R c).card ≤ (circle c).card.choose 2 := by
  classical
  let A := circleTriangles circle vertices R c
  by_cases hex : ∃ t ∈ R, owner t = c
  · obtain ⟨t, ht, hot⟩ := hex
    have htc : vertices t ⊆ circle c := hot ▸ hown t ht
    have hrich : 3 ≤ (circle c).card := by
      simpa [hcard t ht] using Finset.card_le_card htc
    let B := (vertices t).powersetCard 2
    let r : Finset V → Finset V → Prop := fun u p => p ⊆ u
    have hlo : ∀ u ∈ A, 1 ≤ (Finset.bipartiteAbove r B u).card := by
      intro u hu
      obtain ⟨hum, hshadow⟩ := Finset.mem_filter.mp hu
      obtain ⟨huc, _⟩ := Finset.mem_powersetCard.mp hum
      obtain ⟨p, hpu, t', ht', hot', hp⟩ :=
        circle_triangle_has_owned_edge circle vertices owner χ R hsurvive hshadow huc
      have he : t' = t := hinj ht' ht (hot'.trans hot.symm)
      subst t'
      apply Finset.card_pos.mpr
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨hp, (Finset.mem_powersetCard.mp hpu).2⟩,
        (Finset.mem_powersetCard.mp hpu).1⟩⟩
    have hhi : ∀ p ∈ B, (Finset.bipartiteBelow r A p).card ≤ (circle c).card - 2 := by
      intro p hp
      obtain ⟨hpt, hpc⟩ := Finset.mem_powersetCard.mp hp
      have hsub : Finset.bipartiteBelow r A p ⊆
          ((circle c).powersetCard 3).filter (p ⊆ ·) := by
        intro u hu
        obtain ⟨huA, hpu⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huA).1, hpu⟩
      have h := Finset.card_le_card hsub
      rw [Finset.card_filter_powersetCard_subset p (circle c) 3 (hpt.trans htc)
        (by omega), hpc] at h
      simpa using h
    have h := Finset.card_mul_le_card_mul r hlo hhi
    have hbound : A.card ≤ 3 * ((circle c).card - 2) := by
      simpa [B, hcard t ht, Finset.card_powersetCard] using h
    exact hbound.trans (three_mul_sub_two_le_choose _ hrich)
  · have hempty : A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨hum, hshadow⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, _, t, ht, hot, _⟩ := circle_triangle_has_owned_edge
        circle vertices owner χ R hsurvive hshadow (Finset.mem_powersetCard.mp hum).1
      exact hex ⟨t, ht, hot⟩
    change A.card ≤ _
    simp [hempty]

variable [Fintype C] [Fintype V]

/-- Summing all circle pair counts uses each ambient pair at most twice. -/
theorem pair_budget (circle : C → Finset V)
    (hpair : ∀ p : Finset V, p.card = 2 →
      (Finset.univ.filter fun c => p ⊆ circle c).card ≤ 2) :
    (∑ c, (circle c).card.choose 2) ≤ 2 * (Fintype.card V).choose 2 := by
  classical
  let B := (Finset.univ : Finset V).powersetCard 2
  let r : C → Finset V → Prop := fun c p => p ⊆ circle c
  have habove (c : C) : Finset.bipartiteAbove r B c = (circle c).powersetCard 2 := by
    ext p
    simp only [Finset.bipartiteAbove, B, r, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact and_comm
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    (s := Finset.univ) (t := B)
  simp_rw [habove, Finset.card_powersetCard] at h
  rw [h]
  calc
    _ ≤ ∑ _p ∈ B, 2 := by
      apply Finset.sum_le_sum
      intro p hp
      exact hpair p (Finset.mem_powersetCard.mp hp).2
    _ = _ := by simp [B, Nat.mul_comm]

/-- Only shadow triangles that themselves lie on one of the circles are counted.
Other shadow triangles are not removed and are not bounded here. -/
noncomputable def goodTriangles (circle : C → Finset V)
    (vertices : I → Finset V) (R : Finset I) : Finset (Finset V) :=
  ((Finset.univ : Finset V).powersetCard 3).filter fun u =>
    IsShadowTriangle vertices R u ∧ ∃ c, u ⊆ circle c

/-- The numerical good-triangle bound for any owner-exempt surviving family. -/
theorem goodTriangles_card_le (circle : C → Finset V)
    (vertices : I → Finset V) (owner : I → C) (χ : Coloring C V) (R : Finset I)
    (hcard : ∀ t ∈ R, (vertices t).card = 3)
    (hown : ∀ t ∈ R, vertices t ⊆ circle (owner t))
    (hinj : Set.InjOn owner (R : Set I))
    (hsurvive : ∀ t ∈ R, Survives circle vertices owner χ t)
    (hpair : ∀ p : Finset V, p.card = 2 →
      (Finset.univ.filter fun c => p ⊆ circle c).card ≤ 2) :
    (goodTriangles circle vertices R).card ≤ Fintype.card V * (Fintype.card V - 1) := by
  have hsub : goodTriangles circle vertices R ⊆
      Finset.univ.biUnion (circleTriangles circle vertices R) := by
    intro u hu
    obtain ⟨_, hs, c, hc⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hc, hs.1⟩, hs⟩⟩
  calc
    _ ≤ (Finset.univ.biUnion (circleTriangles circle vertices R)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ c, (circleTriangles circle vertices R c).card := Finset.card_biUnion_le
    _ ≤ ∑ c, (circle c).card.choose 2 := Finset.sum_le_sum fun c _ =>
      circleTriangles_card_le circle vertices owner χ R hcard hown hinj hsurvive c
    _ ≤ 2 * (Fintype.card V).choose 2 := pair_budget circle hpair
    _ = _ := two_mul_choose_two _

/-- Complete finite incidence-system version of owner-exempt coloring, extraction,
and the quadratic bound on circle-triangles. All hypotheses are incidence/owner
conditions, not a probability estimate or a triangle-count assumption. -/
theorem exists_owner_exempt_with_bound (T : Finset I) (circle : C → Finset V)
    (vertices : I → Finset V) (owner : I → C)
    (hcard : ∀ t ∈ T, (vertices t).card = 3)
    (hown : ∀ t ∈ T, vertices t ⊆ circle (owner t))
    (hunique : ∀ t ∈ T, ∀ c, vertices t ⊆ circle c → c = owner t)
    (hinj : Set.InjOn owner (T : Set I))
    (hpair : ∀ p : Finset V, p.card = 2 →
      (Finset.univ.filter fun c => p ⊆ circle c).card ≤ 2) :
    ∃ (χ : Coloring C V) (R : Finset I), R ⊆ T ∧ T.card ≤ 8 * R.card ∧
      (∀ t ∈ R, Survives circle vertices owner χ t) ∧
      (goodTriangles circle vertices R).card ≤ Fintype.card V * (Fintype.card V - 1) := by
  obtain ⟨χ, R, hRT, hsize, hsurvive⟩ :=
    exists_owner_exempt T circle vertices owner hcard hown hunique hpair
  refine ⟨χ, R, hRT, hsize, hsurvive, ?_⟩
  exact goodTriangles_card_le circle vertices owner χ R
    (fun t ht => hcard t (hRT ht)) (fun t ht => hown t (hRT ht))
    (fun _ ht _ ht' he => hinj (hRT ht) (hRT ht') he) hsurvive hpair

end Shadow

section Geometry

open EuclideanGeometry UnitCircleBounds

variable {V I : Type*} [Fintype V]

/-- All actual unit circles containing a pair of distinct input vertices.
This includes circles with only two input points, not just rich circles. -/
def relevantUnitCircles (pos : V → Plane) : Set (Sphere Plane) :=
  {s | s.radius = 1 ∧ ∃ a b : V, a ≠ b ∧ pos a ∈ s ∧ pos b ∈ s}

/-- There are finitely many relevant circles, by the two-circle bound per pair. -/
theorem relevantUnitCircles_finite (pos : V → Plane) (hpos : Function.Injective pos) :
    (relevantUnitCircles pos).Finite := by
  have hf : (⋃ a : V, ⋃ b : V,
      {s : Sphere Plane | a ≠ b ∧ s ∈ throughPair (pos a) (pos b)}).Finite := by
    apply Set.finite_iUnion
    intro a
    apply Set.finite_iUnion
    intro b
    by_cases hab : a = b
    · simp [hab]
    · exact (throughPair_finite_bound (hpos.ne hab)).1.subset (fun _ h => h.2)
  apply hf.subset
  rintro s ⟨hr, a, b, hab, ha, hb⟩
  exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, hab, hr, ha, hb⟩⟩

/-- Owner-exempt survival against every actual unit circle through the pair. -/
def UnitSurvives (pos : V → Plane) (vertices : I → Finset V)
    (owner : I → Sphere Plane) (χ : Coloring (Sphere Plane) V) (t : I) : Prop :=
  ∀ c : Sphere Plane, c.radius = 1 → c ≠ owner t →
    ∀ a ∈ vertices t, ∀ b ∈ vertices t, a ≠ b →
      pos a ∈ c → pos b ∈ c → χ c a ≠ χ c b

/-- Unordered shadow triangles whose actual positions lie on a unit circle. -/
noncomputable def unitCircleTriangles (pos : V → Plane)
    (vertices : I → Finset V) (R : Finset I) : Finset (Finset V) :=
  ((Finset.univ : Finset V).powersetCard 3).filter fun u =>
    IsShadowTriangle vertices R u ∧
      ∃ c : Sphere Plane, c.radius = 1 ∧ ∀ v ∈ u, pos v ∈ c

/-- Geometric owner-exempt coloring and whole-triangle extraction.

`V` is the finite vertex set, with injective actual positions in the plane; `I`
indexes the designated triples. Owners are distinct actual unit circles containing
those triples. No incidence-count or independence hypotheses are left to the caller.
Edge-disjointness of designated triples is not needed for this conclusion (so the
result also applies to the linear triangle systems in the audit).

Only triangles that themselves lie on a unit circle are counted. There is no bound
here on all other shadow triangles, and no asymptotic conclusion for Erdős 104. -/
theorem exists_unitCircle_owner_exempt [Fintype I]
    (pos : V → Plane) (hpos : Function.Injective pos)
    (vertices : I → Finset V) (owner : I → Sphere Plane)
    (hcard : ∀ t, (vertices t).card = 3)
    (hrad : ∀ t, (owner t).radius = 1)
    (hincident : ∀ t, ∀ v ∈ vertices t, pos v ∈ owner t)
    (hinj : Function.Injective owner) :
    ∃ (χ : Coloring (Sphere Plane) V) (R : Finset I),
      Fintype.card I ≤ 8 * R.card ∧
      (∀ t ∈ R, UnitSurvives pos vertices owner χ t) ∧
      (unitCircleTriangles pos vertices R).card ≤
        Fintype.card V * (Fintype.card V - 1) := by
  classical
  let C := ↥(relevantUnitCircles pos)
  let : Fintype C := (relevantUnitCircles_finite pos hpos).fintype
  let circle : C → Finset V := fun c => Finset.univ.filter fun v => pos v ∈ c.val
  have hrel (t : I) : owner t ∈ relevantUnitCircles pos := by
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (by rw [hcard t]; decide)
    exact ⟨hrad t, a, b, hab, hincident t a ha, hincident t b hb⟩
  let own : I → C := fun t => ⟨owner t, hrel t⟩
  have hown (t : I) : vertices t ⊆ circle (own t) := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hincident t v hv⟩
  have hunique (t : I) (c : C) (hc : vertices t ⊆ circle c) : c = own t := by
    obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ :=
      Finset.two_lt_card_iff.mp (by rw [hcard t]; decide)
    apply Subtype.ext
    exact circle_eq_of_three (hpos.ne hab) (hpos.ne had) (hpos.ne hbd)
      (Finset.mem_filter.mp (hc ha)).2 (Finset.mem_filter.mp (hc hb)).2
      (Finset.mem_filter.mp (hc hd)).2
      (hincident t a ha) (hincident t b hb) (hincident t d hd)
  have hpair (p : Finset V) (hp : p.card = 2) :
      (Finset.univ.filter fun c : C => p ⊆ circle c).card ≤ 2 := by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp
    let Q := (throughPair_finite_bound (hpos.ne hab)).1.toFinset
    have hle : (Finset.univ.filter fun c : C => ({a, b} : Finset V) ⊆ circle c).card ≤
        Q.card := by
      apply Finset.card_le_card_of_injOn (fun c : C => c.val)
      · intro c hc
        have hc' := (Finset.mem_filter.mp hc).2
        apply (Set.Finite.mem_toFinset _).mpr
        exact ⟨c.property.1,
          (Finset.mem_filter.mp (hc' (by simp : a ∈ ({a, b} : Finset V)))).2,
          (Finset.mem_filter.mp (hc' (by simp : b ∈ ({a, b} : Finset V)))).2⟩
      · intro c _ d _ he
        exact Subtype.ext he
    have hQ : Q.card ≤ 2 := by
      dsimp [Q]
      rw [← Set.ncard_eq_toFinset_card (throughPair (pos a) (pos b))
        (throughPair_finite_bound (hpos.ne hab)).1]
      exact (throughPair_finite_bound (hpos.ne hab)).2
    exact hle.trans hQ
  have howninj : Function.Injective own := by
    intro t u he
    exact hinj (congrArg Subtype.val he)
  obtain ⟨χ, R, _, hsize, hsurvive, hbound⟩ :=
    exists_owner_exempt_with_bound Finset.univ circle vertices own
      (fun t _ => hcard t) (fun t _ => hown t) (fun t _ => hunique t)
      howninj.injOn hpair
  let χall : Coloring (Sphere Plane) V := fun c =>
    if hc : c ∈ relevantUnitCircles pos then χ ⟨c, hc⟩ else fun _ => false
  refine ⟨χall, R, by simpa using hsize, ?_, ?_⟩
  · intro t ht c hrc hco a ha b hb hab hac hbc
    have hc : c ∈ relevantUnitCircles pos := ⟨hrc, a, b, hab, hac, hbc⟩
    have hne : (⟨c, hc⟩ : C) ≠ own t := fun he => hco (congrArg Subtype.val he)
    have hs := hsurvive t ht ⟨c, hc⟩ hne a ha b hb hab
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩)
    simpa [χall, hc] using hs
  · have hsub : unitCircleTriangles pos vertices R ⊆ goodTriangles circle vertices R := by
      intro u hu
      obtain ⟨hum, hshadow, c, hrc, huc⟩ := Finset.mem_filter.mp hu
      obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (by rw [hshadow.1]; decide)
      have hc : c ∈ relevantUnitCircles pos := ⟨hrc, a, b, hab, huc a ha, huc b hb⟩
      refine Finset.mem_filter.mpr ⟨hum, hshadow, ⟨c, hc⟩, ?_⟩
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc v hv⟩
    exact (Finset.card_le_card hsub).trans hbound

end Geometry

end OwnerExemptColoring
