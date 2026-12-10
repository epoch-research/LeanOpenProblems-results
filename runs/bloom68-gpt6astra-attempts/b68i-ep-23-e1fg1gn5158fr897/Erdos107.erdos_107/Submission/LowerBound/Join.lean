import FormalConjecturesUtil
import Submission.LowerBound.Translate

/-! Geometric and extremal bounds under high-separated joins. -/
open scoped EuclideanGeometry
open EuclideanGeometry

namespace ErdosSzekeresLower
noncomputable section

lemma HighSeparated.disjoint {A B : Finset ℝ²} (h : HighSeparated A B) : Disjoint A B := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact lt_irrefl _ (h.left_right p hp p hq)

lemma HighSeparated.distinctX {A B : Finset ℝ²} (h : HighSeparated A B)
    (ha : DistinctX A) (hb : DistinctX B) : DistinctX (A ∪ B) := by
  classical
  intro a h₁ b h₂ heq
  rcases Finset.mem_union.mp h₁ with h₁ | h₁ <;>
    rcases Finset.mem_union.mp h₂ with h₂ | h₂
  · exact ha a h₁ b h₂ heq
  · have := h.left_right a h₁ b h₂
    linarith
  · have := h.left_right b h₂ a h₁
    linarith
  · exact hb a h₁ b h₂ heq

lemma HighSeparated.orderedGP {A B : Finset ℝ²} (h : HighSeparated A B)
    (ha : OrderedGP A) (hb : OrderedGP B) : OrderedGP (A ∪ B) := by
  classical
  intro a h₁ b h₂ c h₃ hab hbc
  rcases Finset.mem_union.mp h₁ with h₁ | h₁ <;>
    rcases Finset.mem_union.mp h₂ with h₂ | h₂ <;>
    rcases Finset.mem_union.mp h₃ with h₃ | h₃
  · exact ha a h₁ b h₂ c h₃ hab hbc
  · exact ne_of_gt (h.left_turn a h₁ b h₂ c h₃ hab)
  · have := h.left_right c h₃ b h₂
    linarith
  · exact ne_of_lt (h.right_turn a h₁ b h₂ c h₃ hbc)
  · have := h.left_right b h₂ a h₁
    linarith
  · have := h.left_right b h₂ a h₁
    linarith
  · have := h.left_right c h₃ b h₂
    linarith
  · exact hb a h₁ b h₂ c h₃ hab hbc

lemma HighSeparated.card_split {A B S : Finset ℝ²} (h : HighSeparated A B) (hs : S ⊆ A ∪ B) :
    S.card = (S ∩ A).card + (S ∩ B).card := by
  classical
  have heq : S = (S ∩ A) ∪ (S ∩ B) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter]
    have hh : p ∈ S → p ∈ A ∨ p ∈ B := fun hp => Finset.mem_union.mp (hs hp)
    tauto
  nth_rw 1 [heq]
  rw [Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro p ha hb
  exact Finset.disjoint_left.mp h.disjoint (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2

lemma HighSeparated.cup_left {A B S : Finset ℝ²} (h : HighSeparated A B)
    (hs : ConvexLike S) (hb : (S ∩ B).Nonempty) : Cup (S ∩ A) := by
  classical
  obtain ⟨d, hd⟩ := hb
  obtain ⟨hds, hdb⟩ := Finset.mem_inter.mp hd
  intro a ha b hb c hc hab hbc
  obtain ⟨has, haa⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbs, hba⟩ := Finset.mem_inter.mp hb
  obtain ⟨hcs, hca⟩ := Finset.mem_inter.mp hc
  exact (hs a has b hbs c hcs d hds hab hbc (h.left_right c hca d hdb)).1
    (h.left_turn a haa b hba d hdb hab)
    (h.left_turn a haa c hca d hdb (hab.trans hbc))
    (h.left_turn b hba c hca d hdb hbc)

lemma HighSeparated.cap_right {A B S : Finset ℝ²} (h : HighSeparated A B)
    (hs : ConvexLike S) (ha : (S ∩ A).Nonempty) : Cap (S ∩ B) := by
  classical
  obtain ⟨a, ha⟩ := ha
  obtain ⟨has, haa⟩ := Finset.mem_inter.mp ha
  intro b hb c hc d hd hbc hcd
  obtain ⟨hbs, hbb⟩ := Finset.mem_inter.mp hb
  obtain ⟨hcs, hcb⟩ := Finset.mem_inter.mp hc
  obtain ⟨hds, hdb⟩ := Finset.mem_inter.mp hd
  exact (hs a has b hbs c hcs d hds (h.left_right a haa b hbb) hbc hcd).2
    (h.right_turn a haa b hbb c hcb hbc)
    (h.right_turn a haa b hbb d hdb (hbc.trans hcd))
    (h.right_turn a haa c hcb d hdb hcd)

lemma HighSeparated.cup_right_card {A B S : Finset ℝ²} (h : HighSeparated A B)
    (hx : DistinctX B) (hs : Cup S) (ha : (S ∩ A).Nonempty) : (S ∩ B).card ≤ 1 := by
  classical
  obtain ⟨a, ha⟩ := ha
  obtain ⟨has, haa⟩ := Finset.mem_inter.mp ha
  apply Finset.card_le_one.mpr
  intro b hb c hc
  obtain ⟨hbs, hbb⟩ := Finset.mem_inter.mp hb
  obtain ⟨hcs, hcb⟩ := Finset.mem_inter.mp hc
  rcases lt_trichotomy (b 0) (c 0) with hbc | heq | hcbx
  · have h₁ := hs a has b hbs c hcs (h.left_right a haa b hbb) hbc
    have h₂ := h.right_turn a haa b hbb c hcb hbc
    linarith
  · exact hx b hbb c hcb heq
  · have h₁ := hs a has c hcs b hbs (h.left_right a haa c hcb) hcbx
    have h₂ := h.right_turn a haa c hcb b hbb hcbx
    linarith

lemma HighSeparated.cap_left_card {A B S : Finset ℝ²} (h : HighSeparated A B)
    (hx : DistinctX A) (hs : Cap S) (hb : (S ∩ B).Nonempty) : (S ∩ A).card ≤ 1 := by
  classical
  obtain ⟨c, hc⟩ := hb
  obtain ⟨hcs, hcb⟩ := Finset.mem_inter.mp hc
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨has, haa⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbs, hba⟩ := Finset.mem_inter.mp hb
  rcases lt_trichotomy (a 0) (b 0) with hab | heq | hba'
  · have h₁ := hs a has b hbs c hcs hab (h.left_right b hba c hcb)
    have h₂ := h.left_turn a haa b hba c hcb hab
    linarith
  · exact hx a haa b hba heq
  · have h₁ := hs b hbs a has c hcs hba' (h.left_right a haa c hcb)
    have h₂ := h.left_turn b hba a haa c hcb hba'
    linarith

/-- Bounds on cups, caps, and the four-point convexity condition. -/
structure Bounds (P : Finset ℝ²) (U V H : ℕ) : Prop where
  distinctX : DistinctX P
  gp : OrderedGP P
  cup : ∀ S ⊆ P, Cup S → S.card ≤ U
  cap : ∀ S ⊆ P, Cap S → S.card ≤ V
  convex : ∀ S ⊆ P, ConvexLike S → S.card ≤ H

lemma Bounds.mono {P : Finset ℝ²} {u v h U V H : ℕ} (hp : Bounds P u v h)
    (hu : u ≤ U) (hv : v ≤ V) (hh : h ≤ H) : Bounds P U V H := by
  refine ⟨hp.distinctX, hp.gp, ?_, ?_, ?_⟩
  · intro S hs hS
    exact (hp.cup S hs hS).trans hu
  · intro S hs hS
    exact (hp.cap S hs hS).trans hv
  · intro S hs hS
    exact (hp.convex S hs hS).trans hh

lemma Bounds.translate {P : Finset ℝ²} {U V H : ℕ} (hp : Bounds P U V H) (t : ℝ²) :
    Bounds (translate t P) U V H := by
  refine ⟨hp.distinctX.translate t, hp.gp.translate t, ?_, ?_, ?_⟩
  · intro S hs hS
    have hsub : ErdosSzekeresLower.translate (-t) S ⊆ P := by simpa using translate_mono (-t) hs
    have hh := hp.cup _ hsub (hS.translate (-t))
    simpa using hh
  · intro S hs hS
    have hsub : ErdosSzekeresLower.translate (-t) S ⊆ P := by simpa using translate_mono (-t) hs
    have hh := hp.cap _ hsub (hS.translate (-t))
    simpa using hh
  · intro S hs hS
    have hsub : ErdosSzekeresLower.translate (-t) S ⊆ P := by simpa using translate_mono (-t) hs
    have hh := hp.convex _ hsub (hS.translate (-t))
    simpa using hh

lemma Bounds.singleton (p : ℝ²) : Bounds {p} 1 1 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb heq
    simp only [Finset.mem_singleton] at ha hb
    exact ha.trans hb.symm
  · intro a ha b hb c hc hab hbc
    simp only [Finset.mem_singleton] at ha hb
    subst a
    subst b
    exact (lt_irrefl _ hab).elim
  all_goals
    intro S hs _
    simpa using Finset.card_le_card hs

/-- The standard upper statistics for a high-separated join. -/
lemma Bounds.high_union {A B : Finset ℝ²} {ua va ha ub vb hb : ℕ}
    (hA : Bounds A ua va ha) (hB : Bounds B ub vb hb) (h : HighSeparated A B) :
    Bounds (A ∪ B) (max (ua + 1) ub) (max va (vb + 1)) (max (max ha hb) (ua + vb)) := by
  classical
  refine ⟨h.distinctX hA.distinctX hB.distinctX, h.orderedGP hA.gp hB.gp, ?_, ?_, ?_⟩
  · intro S hs hS
    by_cases hnon : (S ∩ A).Nonempty
    · have h₁ := hA.cup (S ∩ A) Finset.inter_subset_right (hS.mono Finset.inter_subset_left)
      have h₂ := h.cup_right_card hB.distinctX hS hnon
      rw [h.card_split hs]
      exact (Nat.add_le_add h₁ h₂).trans (le_max_left _ _)
    · have hsub : S ⊆ B := by
        intro p hp
        rcases Finset.mem_union.mp (hs hp) with hpa | hpb
        · exact (hnon ⟨p, Finset.mem_inter.mpr ⟨hp, hpa⟩⟩).elim
        · exact hpb
      exact (hB.cup S hsub hS).trans (le_max_right _ _)
  · intro S hs hS
    by_cases hnon : (S ∩ B).Nonempty
    · have h₁ := h.cap_left_card hA.distinctX hS hnon
      have h₂ := hB.cap (S ∩ B) Finset.inter_subset_right (hS.mono Finset.inter_subset_left)
      rw [h.card_split hs]
      have hh : (S ∩ A).card + (S ∩ B).card ≤ vb + 1 := by omega
      exact hh.trans (le_max_right _ _)
    · have hsub : S ⊆ A := by
        intro p hp
        rcases Finset.mem_union.mp (hs hp) with hpa | hpb
        · exact hpa
        · exact (hnon ⟨p, Finset.mem_inter.mpr ⟨hp, hpb⟩⟩).elim
      exact (hA.cap S hsub hS).trans (le_max_left _ _)
  · intro S hs hS
    by_cases hna : (S ∩ A).Nonempty
    · by_cases hnb : (S ∩ B).Nonempty
      · have h₁ := hA.cup (S ∩ A) Finset.inter_subset_right (h.cup_left hS hnb)
        have h₂ := hB.cap (S ∩ B) Finset.inter_subset_right (h.cap_right hS hna)
        rw [h.card_split hs]
        exact (Nat.add_le_add h₁ h₂).trans (le_max_right _ _)
      · have hsub : S ⊆ A := by
          intro p hp
          rcases Finset.mem_union.mp (hs hp) with hpa | hpb
          · exact hpa
          · exact (hnb ⟨p, Finset.mem_inter.mpr ⟨hp, hpb⟩⟩).elim
        exact (hA.convex S hsub hS).trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hsub : S ⊆ B := by
        intro p hp
        rcases Finset.mem_union.mp (hs hp) with hpa | hpb
        · exact (hna ⟨p, Finset.mem_inter.mpr ⟨hp, hpa⟩⟩).elim
        · exact hpb
      exact (hB.convex S hsub hS).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- Joining is realizable without changing the two child cardinalities. -/
lemma exists_join {A B : Finset ℝ²} {ua va ha ub vb hb : ℕ}
    (hA : Bounds A ua va ha) (hB : Bounds B ub vb hb) :
    ∃ P : Finset ℝ², P.card = A.card + B.card ∧
      Bounds P (max (ua + 1) ub) (max va (vb + 1)) (max (max ha hb) (ua + vb)) := by
  classical
  obtain ⟨t, ht⟩ := exists_highSeparated_translate A B
  refine ⟨A ∪ translate t B, ?_, hA.high_union (hB.translate t) ht⟩
  rw [Finset.card_union_of_disjoint ht.disjoint, card_translate]

end
end ErdosSzekeresLower
