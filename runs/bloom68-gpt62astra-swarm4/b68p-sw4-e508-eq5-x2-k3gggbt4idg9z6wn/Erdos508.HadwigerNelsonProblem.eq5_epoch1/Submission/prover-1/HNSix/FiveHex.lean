import Mathlib

/-! Six opposite-intersecting pairs, fully combinatorial sublemma for a fivefold junction. -/
namespace HNSix.FiveHex
abbrev Hue := Fin 5

private lemma splitPair {s : Finset Hue} {a : Hue} (hc : s.card = 2) (ha : a ∈ s) :
    ∃ b, a ≠ b ∧ b ∈ s ∧ s = {a,b} := by
  obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ⟨v,huv,by simp,rfl⟩
  · exact ⟨u,huv.symm,by simp,Finset.pair_comm _ _⟩

/-- The weak graph contains a spanning K_{2,3}; the hypotheses are the
adjacent-disjoint/opposite-intersecting angular word, *not* assumed for all coverings. -/
theorem contains_biclique (v : Fin 6 → Finset Hue) (sz : ∀ j, (v j).card = 2)
    (adj : ∀ j, Disjoint (v j) (v (j+1))) (opp : ∀ j, ¬Disjoint (v j) (v (j+3))) :
    ∃ H : Finset Hue, H.card=2 ∧ ∀ a ∈ H, ∀ b : Hue, b ∉ H → ∃ j, v j = {a,b} := by
  classical
  have apart {a b : Hue} {i j : Fin 6} (h : j=i+1) (h₁ : a ∈ v i) (h₂ : b ∈ v j) : a ≠ b := by
    subst j
    rintro rfl
    exact Finset.disjoint_left.mp (adj i) h₁ h₂
  obtain ⟨l0,hl0,hl3'⟩ := Finset.not_disjoint_iff.mp (opp 0)
  have hl3 : l0 ∈ v 3 := hl3'
  obtain ⟨l1,hl1,hl4'⟩ := Finset.not_disjoint_iff.mp (opp 1)
  have hl4 : l1 ∈ v 4 := hl4'
  obtain ⟨l2,hl2,hl5'⟩ := Finset.not_disjoint_iff.mp (opp 2)
  have hl5 : l2 ∈ v 5 := hl5'
  obtain ⟨h0,n0,hh0,ev0⟩ := splitPair (sz 0) hl0
  obtain ⟨h1,n1,hh1,ev1⟩ := splitPair (sz 1) hl1
  obtain ⟨h2,n2,hh2,ev2⟩ := splitPair (sz 2) hl2
  obtain ⟨h3,n3,hh3,ev3⟩ := splitPair (sz 3) hl3
  obtain ⟨h4,n4,hh4,ev4⟩ := splitPair (sz 4) hl4
  obtain ⟨h5,n5,hh5,ev5⟩ := splitPair (sz 5) hl5
  have ll01 : l0 ≠ l1 := apart (i:=0) (j:=1) rfl hl0 hl1
  have ll12 : l1 ≠ l2 := apart (i:=1) (j:=2) rfl hl1 hl2
  have ll20 : l2 ≠ l0 := apart (i:=2) (j:=3) rfl hl2 hl3
  have left0 : l2 ≠ h0 := apart (i:=5) (j:=0) rfl hl5 hh0
  have right0 : l1 ≠ h0 := (apart (i:=0) (j:=1) rfl hh0 hl1).symm
  have next0 : h0 ≠ h1 := apart (i:=0) (j:=1) rfl hh0 hh1
  have left1 : l0 ≠ h1 := apart (i:=0) (j:=1) rfl hl0 hh1
  have right1 : l2 ≠ h1 := (apart (i:=1) (j:=2) rfl hh1 hl2).symm
  have next1 : h1 ≠ h2 := apart (i:=1) (j:=2) rfl hh1 hh2
  have left2 : l1 ≠ h2 := apart (i:=1) (j:=2) rfl hl1 hh2
  have right2 : l0 ≠ h2 := (apart (i:=2) (j:=3) rfl hh2 hl3).symm
  have next2 : h2 ≠ h3 := apart (i:=2) (j:=3) rfl hh2 hh3
  have left3 : l2 ≠ h3 := apart (i:=2) (j:=3) rfl hl2 hh3
  have right3 : l1 ≠ h3 := (apart (i:=3) (j:=4) rfl hh3 hl4).symm
  have next3 : h3 ≠ h4 := apart (i:=3) (j:=4) rfl hh3 hh4
  have left4 : l0 ≠ h4 := apart (i:=3) (j:=4) rfl hl3 hh4
  have right4 : l2 ≠ h4 := (apart (i:=4) (j:=5) rfl hh4 hl5).symm
  have next4 : h4 ≠ h5 := apart (i:=4) (j:=5) rfl hh4 hh5
  have left5 : l1 ≠ h5 := apart (i:=4) (j:=5) rfl hl4 hh5
  have right5 : l0 ≠ h5 := (apart (i:=5) (j:=0) rfl hh5 hl0).symm
  have next5 : h5 ≠ h0 := apart (i:=5) (j:=0) rfl hh5 hh0
  have allH : ({l0,l1,l2,h0,h1} : Finset Hue) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [Finset.card_insert_of_notMem, ll01, ll20.symm, ll12, n0, n1, right0, left0,
      left1, right1, next0, Hue]
  have exhaustive (z : Hue) : z=l0 ∨ z=l1 ∨ z=l2 ∨ z=h0 ∨ z=h1 := by
    have hz : z ∈ ({l0,l1,l2,h0,h1} : Finset Hue) := by rw [allH]; simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
  have eq2 : h2=h0 := by
    rcases exhaustive h2 with q|q|q|q|q <;> first | exact q | grind only
  have eq3 : h3=h1 := by
    rcases exhaustive h3 with q|q|q|q|q <;> first | exact q | grind only
  have eq4 : h4=h0 := by
    rcases exhaustive h4 with q|q|q|q|q <;> first | exact q | grind only
  have eq5 : h5=h1 := by
    rcases exhaustive h5 with q|q|q|q|q <;> first | exact q | grind only
  refine ⟨{h0,h1}, by simp [next0], ?_⟩
  intro a ha b hb
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  have hb' : b=l0 ∨ b=l1 ∨ b=l2 := by rcases exhaustive b with h|h|h|h|h <;> tauto
  rcases ha with rfl|rfl <;> rcases hb' with rfl|rfl|rfl
  · exact ⟨0, by rw [ev0,Finset.pair_comm]⟩
  · exact ⟨4, by rw [ev4,eq4,Finset.pair_comm]⟩
  · exact ⟨2, by rw [ev2,eq2,Finset.pair_comm]⟩
  · exact ⟨3, by rw [ev3,eq3,Finset.pair_comm]⟩
  · exact ⟨1, by rw [ev1,Finset.pair_comm]⟩
  · exact ⟨5, by rw [ev5,eq5,Finset.pair_comm]⟩

#print axioms contains_biclique
end HNSix.FiveHex
