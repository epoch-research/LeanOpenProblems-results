import Submission.ExactThree

/-! # Enlargement by complementary unit circles

The other circle through a pair on a rich circle can be ordinary (have just the two
old input points). If it acquires a third point on enlargement then it contributes
a new rich circle. Its two old points determine *at most one* original rich circle
other than itself, which prevents any reuse of the gain from different originals.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos104.Partners

noncomputable section
open ExactThree

abbrev onPoints (P : Finset ℝ²) (s : Sphere ℝ²) : Set ℝ² := {p ∈ (P : Set ℝ²) | p ∈ s}

def richFin (P : Finset ℝ²) : Finset (Sphere ℝ²) :=
  (richObjectsIn_finite P {s : Sphere ℝ² | s.radius = 1} (fun s p ↦ p ∈ s) (by decide : 2 ≤ 3)
    @unitSpheresThroughPair_finite).toFinset

@[simp] theorem mem_richFin {P : Finset ℝ²} {s : Sphere ℝ²} :
    s ∈ richFin P ↔ s.radius = 1 ∧ 3 ≤ (onPoints P s).ncard := Set.Finite.mem_toFinset _

theorem card_richFin (P : Finset ℝ²) : (richFin P).card = (richCircles P 3).ncard :=
  (Set.ncard_eq_toFinset_card _ _).symm

theorem mono_richFin {P U : Finset ℝ²} (hPU : P ⊆ U) : richFin P ⊆ richFin U := by
  intro s hs
  obtain ⟨hρ, hk⟩ := mem_richFin.mp hs
  exact mem_richFin.mpr ⟨hρ, hk.trans (Set.ncard_le_ncard (fun _ hp ↦ ⟨hPU hp.1, hp.2⟩)
    (U.finite_toSet.sep _))⟩

/-- Circles ordinary on `P` but rich on `P ∪ Q`. -/
def promoted (P Q : Finset ℝ²) : Finset (Sphere ℝ²) := by
  classical
  exact (richFin (P ∪ Q)).filter fun t ↦ (onPoints P t).ncard = 2

@[simp] theorem mem_promoted {P Q : Finset ℝ²} {t : Sphere ℝ²} : t ∈ promoted P Q ↔
    t ∈ richFin (P ∪ Q) ∧ (onPoints P t).ncard = 2 := Finset.mem_filter

theorem gain_le (P Q : Finset ℝ²) : (promoted P Q).card + (richFin P).card ≤ (richFin (P ∪ Q)).card := by
  classical
  have hd : Disjoint (promoted P Q) (richFin P) := by
    refine Finset.disjoint_left.mpr fun t ht ht' ↦ ?_
    have := (mem_richFin.mp ht').2
    rw [(mem_promoted.mp ht).2] at this
    omega
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset ..) (mono_richFin (Finset.subset_union_left)))

/-- Each promoted circle has at least two mixed pairs (old point, new point).
Each mixed pair has distinct endpoints, so supports at most two circles. -/
theorem promoted_card_le (P Q : Finset ℝ²) : (promoted P Q).card ≤ P.card * (Q \ P).card := by
  classical
  let B := P ×ˢ (Q \ P)
  let R := fun (t : Sphere ℝ²) (z : ℝ² × ℝ²) ↦ z.1 ∈ t ∧ z.2 ∈ t
  have habove (t : Sphere ℝ²) (ht : t ∈ promoted P Q) : 2 ≤ (B.bipartiteAbove R t).card := by
    obtain ⟨hrich, ht₂⟩ := mem_promoted.mp ht
    obtain ⟨p,q,hpq,he⟩ := Set.ncard_eq_two.mp ht₂
    have hp : p ∈ onPoints P t := he ▸ Set.mem_insert p _
    have hq : q ∈ onPoints P t := he ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have hex : ∃ x ∈ Q \ P, x ∈ t := by
      by_contra! hno
      have hsub : onPoints (P ∪ Q) t ⊆ onPoints P t := by
        rintro x ⟨hx, hxt⟩
        refine ⟨?_, hxt⟩
        rcases Finset.mem_union.mp hx with hx|hx
        · exact hx
        · by_contra hn
          exact hno x (Finset.mem_sdiff.mpr ⟨hx, hn⟩) hxt
      have := ((mem_richFin.mp hrich).2).trans (Set.ncard_le_ncard hsub (P.finite_toSet.sep _))
      omega
    obtain ⟨x, hx, hxt⟩ := hex
    refine Finset.one_lt_card.mpr ⟨(p,x), (Finset.mem_bipartiteAbove R).mpr ⟨Finset.mem_product.mpr ⟨hp.1,hx⟩, hp.2,hxt⟩,
      (q,x), (Finset.mem_bipartiteAbove R).mpr ⟨Finset.mem_product.mpr ⟨hq.1,hx⟩, hq.2,hxt⟩, fun h ↦ hpq (congrArg Prod.fst h)⟩
  have hbelow (z : ℝ² × ℝ²) (hz : z ∈ B) : ((promoted P Q).bipartiteBelow R z).card ≤ 2 := by
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hz
    have hne : z.1 ≠ z.2 := fun h ↦ (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard ?_ (unitSpheresThroughPair_finite hne)).trans (unitSpheresThroughPair_ncard_le_two hne)
    intro t ht
    obtain ⟨ht, hz⟩ := (Finset.mem_bipartiteBelow R).mp ht
    exact ⟨(mem_richFin.mp (mem_promoted.mp ht).1).1, hz⟩
  have := Finset.card_mul_le_card_mul R habove hbelow
  simp only [B, Finset.card_product] at this
  omega

/-- For an ordinary `t`, all its old points are specified; any *other* unit circle
containing both of them is unique. -/
theorem source_unique {P : Finset ℝ²} {s s' t : Sphere ℝ²}
    (ht : t.radius = 1) (ht₂ : (onPoints P t).ncard = 2)
    (hs : s.radius = 1) (hs' : s'.radius = 1) (hne : s ≠ t) (hne' : s' ≠ t)
    (h : onPoints P t ⊆ (s : Set ℝ²)) (h' : onPoints P t ⊆ (s' : Set ℝ²)) : s = s' := by
  classical
  obtain ⟨p,q,hpq,he⟩ := Set.ncard_eq_two.mp ht₂
  have hp : p ∈ onPoints P t := he ▸ Set.mem_insert p _
  have hq : q ∈ onPoints P t := he ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
  let hf := (unitSpheresThroughPair_finite hpq).toFinset
  have hcard : hf.card ≤ 2 := (Set.ncard_eq_toFinset_card _ _).symm.trans_le (unitSpheresThroughPair_ncard_le_two hpq)
  have hmem (a : Sphere ℝ²) (hρ : a.radius = 1) (hp : p ∈ a) (hq : q ∈ a) :
      a ∈ hf := (unitSpheresThroughPair_finite hpq).mem_toFinset.mpr ⟨hρ,hp,hq⟩
  by_contra hv
  have hsub : {s, s', t} ⊆ hf := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hmem _ hs (h hp) (h hq), hmem _ hs' (h' hp) (h' hq), hmem _ ht hp.2 hq.2⟩
  have hle := (Finset.card_le_card hsub).trans hcard
  simp [hv, hne, hne'] at hle

/-- The complementary circle obtained by reflection in the midpoint of `p,q`. -/
def mate (s : Sphere ℝ²) (p q : ℝ²) : Sphere ℝ² := ⟨p+q-s.center, 1⟩

theorem orth_mem_mate {s : Sphere ℝ²} {p q r : ℝ²} (hρ : s.radius = 1) (hr : r ∈ s) :
    p+q+r-(2:ℕ) • s.center ∈ mate s p q := by
  apply mem_sphere.mpr
  rw [dist_eq_norm]
  change ‖p+q+r-(2:ℕ) • s.center - (p+q-s.center)‖ = 1
  have h : p+q+r-(2:ℕ) • s.center - (p+q-s.center) = r-s.center := by abel
  rw [h, ← dist_eq_norm, mem_sphere.mp hr, hρ]

theorem image_mem_mate {s : Sphere ℝ²} {p q r : ℝ²} (hρ : s.radius = 1) (hr : r ∈ s) :
    p+q-r ∈ mate s p q := by
  apply mem_sphere.mpr
  change dist (p+q-r) (p+q-s.center) = 1
  simpa only [dist_sub_left] using (mem_sphere.mp hr).trans hρ

/-- Promoted partners of `s` supply genuinely new circles, with no reuse by other `s`. -/
def covered (P Q : Finset ℝ²) (s : Sphere ℝ²) : Finset (Sphere ℝ²) := by
  classical
  exact (promoted P Q).filter fun t ↦ s ≠ t ∧ onPoints P t ⊆ (s : Set ℝ²)

/-- Count an arbitrary family of original unit circles having at least `b` promoted
partners each. This works even if a different added point is used for every partner. -/
theorem transfer {P Q : Finset ℝ²} {S : Finset (Sphere ℝ²)} {b : ℕ}
    (hs : ∀ s ∈ S, s.radius = 1) (hc : ∀ s ∈ S, b ≤ (covered P Q s).card) :
    b * S.card ≤ (promoted P Q).card := by
  classical
  let R := fun (s t : Sphere ℝ²) ↦ s ≠ t ∧ onPoints P t ⊆ (s : Set ℝ²)
  have habove (s) (hs : s ∈ S) : b ≤ ((promoted P Q).bipartiteAbove R s).card := hc s hs
  have hbelow (t) (ht : t ∈ promoted P Q) : (S.bipartiteBelow R t).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s h s' h'
    obtain ⟨hsS, hst, hsub⟩ := (Finset.mem_bipartiteBelow R).mp h
    obtain ⟨hsS', hst', hsub'⟩ := (Finset.mem_bipartiteBelow R).mp h'
    exact source_unique (mem_richFin.mp (mem_promoted.mp ht).1).1 (mem_promoted.mp ht).2
      (hs s hsS) (hs s' hsS') hst hst' hsub hsub'
  simpa [Nat.mul_comm] using Finset.card_mul_le_card_mul R habove hbelow

/-- An ordinary mate is promoted when any third point on it is added. -/
theorem covered_mate {P Q : Finset ℝ²} {s : Sphere ℝ²} (hs : s ∈ richFin P)
    {p q x : ℝ²} (hpq : p ≠ q) (hps : p ∈ s) (hqs : q ∈ s)
    (ht : onPoints P (mate s p q) = {p,q}) (hx : x ∈ Q) (hpx : x ≠ p) (hqx : x ≠ q)
    (hxt : x ∈ mate s p q) : mate s p q ∈ covered P Q s := by
  classical
  let t := mate s p q
  have ht₂ : (onPoints P t).ncard = 2 := ht ▸ Set.ncard_pair hpq
  have hne : s ≠ t := by
    intro he
    have := (mem_richFin.mp hs).2
    rw [he, ht₂] at this
    omega
  apply Finset.mem_filter.mpr
  refine ⟨mem_promoted.mpr ⟨mem_richFin.mpr ⟨rfl, ?_⟩, ht₂⟩, hne, ?_⟩
  · have hsub : insert x (onPoints P t) ⊆ onPoints (P ∪ Q) t := by
      rintro y (rfl|hy)
      · exact ⟨Finset.mem_union_right _ hx, hxt⟩
      · exact ⟨Finset.mem_union_left _ hy.1, hy.2⟩
    have hnot : x ∉ onPoints P t := by rw [ht]; simp [hpx,hqx]
    have := Set.ncard_le_ncard hsub ((P ∪ Q).finite_toSet.sep _)
    simpa [Set.ncard_insert_of_notMem hnot (P.finite_toSet.sep _), ht₂] using this
  · rw [ht]; exact Set.insert_subset hps (Set.singleton_subset_iff.mpr hqs)

/-- A triple together with its three ordinary complements and an orthocenter in `Q`. -/
def HardAt (Q P : Finset ℝ²) (s : Sphere ℝ²) : Prop :=
  ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, p ≠ q ∧ q ≠ r ∧ r ≠ p ∧ p ∈ s ∧ q ∈ s ∧ r ∈ s ∧
    p+q+r-(2:ℕ) • s.center ∈ Q ∧ onPoints P (mate s p q) = {p,q} ∧
    onPoints P (mate s q r) = {q,r} ∧ onPoints P (mate s r p) = {r,p}

/-- The orthocenter promotes three distinct ordinary complements in this case. -/
theorem three_le_covered {P Q : Finset ℝ²} {s : Sphere ℝ²} (hs : s ∈ richFin P)
    (hT : HardAt Q P s) : 3 ≤ (covered P Q s).card := by
  classical
  obtain ⟨p,hp,q,hq,r,hr,hpq,hqr,hrp,hps,hqs,hrs,hh,ht₁,ht₂,ht₃⟩ := hT
  let h := p+q+r-(2:ℕ) • s.center
  have h₁ : h ∈ mate s p q := orth_mem_mate (mem_richFin.mp hs).1 hrs
  have h₂ : h ∈ mate s q r := by
    simpa only [h, add_assoc, add_left_comm, add_comm] using
      (orth_mem_mate (p := q) (q := r) (mem_richFin.mp hs).1 hps)
  have h₃ : h ∈ mate s r p := by
    simpa only [h, add_assoc, add_left_comm, add_comm] using
      (orth_mem_mate (p := r) (q := p) (mem_richFin.mp hs).1 hqs)
  have key {v a b : ℝ²} (hv : v ∈ P) (hab : onPoints P (mate s a b) = {a,b})
      (h' : h ∈ mate s a b) (hna : v ≠ a) (hnb : v ≠ b) : h ≠ v := by
    rintro he
    have hv' : v ∈ onPoints P (mate s a b) := ⟨hv, he ▸ h'⟩
    simp [hab,hna,hnb] at hv'
  have hnp := key hp ht₂ h₂ hpq hrp.symm
  have hnq := key hq ht₃ h₃ hqr hpq.symm
  have hnr := key hr ht₁ h₁ hrp hqr.symm
  have sub : {mate s p q, mate s q r, mate s r p} ⊆ covered P Q s := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨covered_mate hs hpq hps hqs ht₁ hh hnp hnq h₁,
      covered_mate hs hqr hqs hrs ht₂ hh hnq hnr h₂, covered_mate hs hrp hrs hps ht₃ hh hnr hnp h₃⟩
  have ne {a b c : ℝ²} (hac : a ≠ c) : mate s a b ≠ mate s b c := by
    intro he
    have he' : a+b = b+c := sub_left_inj.mp (congrArg Sphere.center he)
    rw [add_comm b c] at he'
    exact hac (add_right_cancel he')
  simpa [ne hrp.symm, (ne hqr.symm).symm, ne hpq.symm] using Finset.card_le_card sub

/-- The full sparse-partner transfer: gain three distinct circles per selected original;
at most `n |Q ∖ P|` distinct ordinary partners can be promoted altogether. -/
theorem hard_transfer (P Q : Finset ℝ²) (C : Finset (Sphere ℝ²)) (hr : C ⊆ richFin P)
    (hh : ∀ s ∈ C, HardAt Q P s) :
    3 * C.card + (richFin P).card ≤ (richFin (P ∪ Q)).card ∧ 3 * C.card ≤ P.card * (Q \ P).card := by
  have h := transfer (fun s h ↦ (mem_richFin.mp (hr h)).1)
    (fun s h ↦ three_le_covered (hr h) (hh s h))
  exact ⟨(Nat.add_le_add_right h _).trans (gain_le P Q), h.trans (promoted_card_le P Q)⟩

/-- Count rich circles certified by at least one ordinary-complement triple with an
orthocenter among the added points. There is no multiplicity from choosing a triple. -/
def hardCount (Q P : Finset ℝ²) : ℕ := by
  classical
  exact ((richFin P).filter (HardAt Q P)).card

theorem hardCount_gain (Q P : Finset ℝ²) :
    3 * hardCount Q P + (richFin P).card ≤ (richFin (P ∪ Q)).card ∧
      3 * hardCount Q P ≤ P.card * (Q \ P).card := by
  classical
  exact hard_transfer P Q ((richFin P).filter (HardAt Q P)) (Finset.filter_subset ..)
    (fun _ h ↦ (Finset.mem_filter.mp h).2)

/-- Subsample all circles at once. A local certificate specifies a pattern `W ⊆ B`
on at most `b` input points; keeping `W` and dropping `B ∖ W` suffices to make
the complementary circles ordinary. The other input points can be kept freely. -/
theorem subsample_certificates (P L : Finset ℝ²) (C : Finset (Sphere ℝ²)) (b : ℕ)
    (cert : ∀ s ∈ C, ∃ B ⊆ P, ∃ W ⊆ B, B.card ≤ b ∧ ∀ X ⊆ P,
      X ∩ B = W → s ∈ richFin X ∧ HardAt L X s) :
    ∃ X ⊆ P, C.card ≤ 2 ^ b * hardCount L X := by
  classical
  let R := fun (s : Sphere ℝ²) (X : Finset ℝ²) ↦ s ∈ richFin X ∧ HardAt L X s
  obtain ⟨X,hX,hmax⟩ := P.powerset.exists_max_image (hardCount L) P.powerset_nonempty
  refine ⟨X, Finset.mem_powerset.mp hX, ?_⟩
  have ha (s) (hs : s ∈ C) : 2 ^ (P.card - b) ≤ (P.powerset.bipartiteAbove R s).card := by
    obtain ⟨B,hB,W,hW,hb,h⟩ := cert s hs
    calc
      _ ≤ 2 ^ (P \ B).card := Nat.pow_le_pow_right (by decide) (by rw [Finset.card_sdiff_of_subset hB]; omega)
      _ = (P \ B).powerset.card := (Finset.card_powerset _).symm
      _ ≤ _ := by
        apply Finset.card_le_card_of_injOn (fun U ↦ W ∪ U)
        · intro U hU
          have hu := Finset.mem_powerset.mp hU
          have hp := Finset.union_subset (hW.trans hB) (hu.trans Finset.sdiff_subset)
          refine (Finset.mem_bipartiteAbove R).mpr ⟨Finset.mem_powerset.mpr hp, h _ hp ?_⟩
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hw|hx,hb'⟩
            · exact hw
            · exact ((Finset.mem_sdiff.mp (hu hx)).2 hb').elim
          · exact fun hw ↦ ⟨Or.inl hw, hW hw⟩
        · intro U hU V hV heq
          change W ∪ U = W ∪ V at heq
          ext x
          by_cases hw : x ∈ W
          · have f {A : Finset ℝ²} (ha : A ⊆ P \ B) : x ∉ A := fun hx ↦ (Finset.mem_sdiff.mp (ha hx)).2 (hW hw)
            simp [f (Finset.mem_powerset.mp hU), f (Finset.mem_powerset.mp hV)]
          · have hh : x ∈ W ∪ U ↔ x ∈ W ∪ V := by rw [heq]
            simpa [hw] using hh
  have hz (Y) (hY : Y ∈ P.powerset) : (C.bipartiteBelow R Y).card ≤ hardCount L X := by
    apply le_trans _ (hmax Y hY)
    apply Finset.card_le_card
    intro s hs
    exact Finset.mem_filter.mpr ((Finset.mem_bipartiteBelow R).mp hs).2
  have hc := Finset.card_mul_le_card_mul R ha hz
  rw [Finset.card_powerset] at hc
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ (P.card - b)) _ (by positivity)
  calc
    _ ≤ 2 ^ P.card * hardCount L X := hc
    _ ≤ 2 ^ (b + (P.card-b)) * hardCount L X := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [pow_add]; ac_rfl

end
end Erdos104.Partners
