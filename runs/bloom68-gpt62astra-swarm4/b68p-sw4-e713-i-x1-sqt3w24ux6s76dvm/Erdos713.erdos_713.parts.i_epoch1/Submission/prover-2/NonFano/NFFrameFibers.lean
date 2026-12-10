import Submission.NonFano.NFFrameEnumerate

/-! Re-rooting estimates for the four types of tests on ordered bases. In
particular the estimates for adjacent sides and for a base and a diagonal
use a **marked common neighbor**, not an assumption of ambient linearity. -/
namespace NonFano.Geo.FrameCount
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}

def unitCost (G : SimpleGraph V) (D : ℕ) :=
  (badMass G + Fintype.card V * D) * ((Fintype.card V)^2 + D^4)

private lemma rooted {R K : Type*} [Fintype R] [Fintype K] (p : Base V → Prop) {a b c d}
    (ord : Covers a b c d) (hr : Fintype.card R ≤ badMass G + Fintype.card V * D)
    (hk : Fintype.card K ≤ (Fintype.card V)^2 + D^4) (f : R → K → Four V)
    (hf : ∀ q, p q → ∃ r k, f r k = view4 q a b c d) : count p ≤ unitCost G D := by
  refine (describe_base p ord (fun t : R × K => f t.1 t.2) ?_).trans ?_
  · intro q hq; obtain ⟨r,k,h⟩ := hf q hq; exact ⟨(r,k),h⟩
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul hr hk

private lemma four_slots : Fintype.card (Four (Fin D)) ≤ (Fintype.card V)^2 + D^4 := by
  simp only [Four, Fintype.card_prod, Fintype.card_fin]
  calc D * (D * (D * D)) = D^4 := by ring
       _ ≤ _ := Nat.le_add_left _ _

private lemma mixed_slots : Fintype.card (Fin D × Fin D × V) ≤ (Fintype.card V)^2 + D^4 := by
  simp only [Fintype.card_prod,Fintype.card_fin]
  let n := Fintype.card V
  change D * (D*n) ≤ n^2+D^4
  by_cases h : n ≤ D^2
  · calc D * (D*n) = D^2*n := by ring
         _ ≤ D^2*D^2 := Nat.mul_le_mul_left _ h
         _ ≤ _ := by ring_nf; omega
  · calc D * (D*n) = D^2*n := by ring
         _ ≤ n*n := Nat.mul_le_mul_right _ (Nat.le_of_not_ge h)
         _ ≤ _ := by rw [← sq]; omega

variable (deg : ∀ x, G.degree x ≤ D) (L : Listing G D)
include deg

/-- Two prescribed base positions leave two arbitrary base labels. -/
lemma base_fiber (a b : Fin 4) :
    count (fun q : Base V => a ≠ b ∧ ¬ Safe G (q a) (q b)) ≤ unitCost G D := by
  by_cases hab : a = b
  · simp [count,hab]
  obtain ⟨c,d,ord⟩ := complete_pair a b hab
  apply rooted _ ord (card_mark G deg) (K := V × V) (by simp [pow_two])
    (fun r k => (r.val.1,r.val.2,k.1,k.2))
  intro q hq
  exact ⟨⟨(q a,q b),hq.2⟩,(q c,q d),rfl⟩

include L

/-- Opposite sides cost four endpoint slots. For adjacent sides retain a
common endpoint in the marked alphabet, then use two slots and a free base.
This includes the case where the two side *values* coincide. -/
lemma side_fiber (s t : Fin 6) :
    count (fun q : Base V => BaseOK G q ∧ s ≠ t ∧ ¬ Safe G (side G q s) (side G q t)) ≤ unitCost G D := by
  by_cases hst : s = t
  · simp [count,hst]
  rcases side_cases s t hst with ord | ⟨a,b,c,d,ord,has,hat,hbs,hct⟩
  · apply rooted _ ord (card_mark G deg) four_slots (fun m k =>
      (L.atSlot m.val.1 k.1, L.atSlot m.val.1 k.2.1, L.atSlot m.val.2 k.2.2.1, L.atSlot m.val.2 k.2.2.2))
    rintro q ⟨hb,_,hf⟩
    obtain ⟨i,ei⟩ := L.covers (base_on hb (Or.inl rfl : OnBase (leftEnd s) s)).symm
    obtain ⟨j,ej⟩ := L.covers (base_on hb (Or.inr rfl : OnBase (rightEnd s) s)).symm
    obtain ⟨k,ek⟩ := L.covers (base_on hb (Or.inl rfl : OnBase (leftEnd t) t)).symm
    obtain ⟨l,el⟩ := L.covers (base_on hb (Or.inr rfl : OnBase (rightEnd t) t)).symm
    exact ⟨⟨(side G q s,side G q t),hf⟩,(i,j,k,l),Prod.ext ei (Prod.ext ej (Prod.ext ek el))⟩
  · apply rooted _ ord (card_markAt G deg) mixed_slots (fun w k =>
      (w.2.val, L.atSlot w.1.1 k.1, L.atSlot w.1.2 k.2.1,k.2.2))
    rintro q ⟨hb,_,hf⟩
    obtain ⟨i,ei⟩ := L.covers (base_on hb hbs).symm
    obtain ⟨j,ej⟩ := L.covers (base_on hb hct).symm
    exact ⟨⟨(side G q s,side G q t),⟨q a,hf,(base_on hb has).symm,(base_on hb hat).symm⟩⟩,
      (i,j,q d),Prod.ext rfl (Prod.ext ei (Prod.ext ej rfl))⟩

/-- Prescribe a base and a diagonal point, retaining the side they share.
Choose the other base on this side, the other side at the diagonal point,
and the two bases on the latter side. -/
lemma mix_fiber (a : Fin 4) (t : Fin 3) :
    count (fun q : Base V => BaseOK G q ∧ SideOK G q ∧ ¬ Safe G (q a) (diag G q t)) ≤ unitCost G D := by
  obtain ⟨s,v,b,hts,htv,has,hbs,ord⟩ := mix_order a t
  apply rooted _ ord (card_markAt G deg) four_slots (fun w k =>
    let other := L.atSlot w.1.2 k.2.1
    (w.1.1,L.atSlot w.2.val k.1,L.atSlot other k.2.2.1,L.atSlot other k.2.2.2))
  rintro q ⟨hb,hs,hf⟩
  obtain ⟨i,ei⟩ := L.covers (base_on hb hbs).symm
  obtain ⟨j,ej⟩ := L.covers (diag_on hs htv)
  obtain ⟨k,ek⟩ := L.covers (base_on hb (Or.inl rfl : OnBase (leftEnd v) v)).symm
  obtain ⟨l,el⟩ := L.covers (base_on hb (Or.inr rfl : OnBase (rightEnd v) v)).symm
  refine ⟨⟨(q a,diag G q t),⟨side G q s,hf,base_on hb has,diag_on hs hts⟩⟩,(i,j,k,l),?_⟩
  dsimp only; rw [ei,ej,ek,el]

/-- For two diagonal point values, choose their four sides. Their cross
meets are now unique, since the side tests passed *before* this count. -/
lemma diag_fiber (t u : Fin 3) :
    count (fun q : Base V => BaseOK G q ∧ SideOK G q ∧ t ≠ u ∧ ¬ Safe G (diag G q t) (diag G q u)) ≤ unitCost G D := by
  by_cases htu : t = u
  · simp [count,htu]
  obtain ⟨a,b,c,d,ord,ha,hb,hc,hd⟩ := cross_order t u htu
  apply rooted _ ord (card_mark G deg) four_slots (fun m k =>
    let s := L.atSlot m.val.1 k.1
    let s' := L.atSlot m.val.1 k.2.1
    let v := L.atSlot m.val.2 k.2.2.1
    let v' := L.atSlot m.val.2 k.2.2.2
    (pick G s v, pick G s v', pick G s' v, pick G s' v'))
  rintro q ⟨hbase,hs,_,hf⟩
  have ht₁ : OnDiag t (firstSide t) := Or.inl rfl
  have ht₂ : OnDiag t (secondSide t) := Or.inr rfl
  have hu₁ : OnDiag u (firstSide u) := Or.inl rfl
  have hu₂ : OnDiag u (secondSide u) := Or.inr rfl
  obtain ⟨i,ei⟩ := L.covers (diag_on hs ht₁)
  obtain ⟨j,ej⟩ := L.covers (diag_on hs ht₂)
  obtain ⟨k,ek⟩ := L.covers (diag_on hs hu₁)
  obtain ⟨l,el⟩ := L.covers (diag_on hs hu₂)
  refine ⟨⟨(diag G q t,diag G q u),hf⟩,(i,j,k,l),?_⟩
  dsimp only; rw [ei,ej,ek,el]
  exact Prod.ext (cross_pick hbase hs htu ht₁ hu₁ ha)
    (Prod.ext (cross_pick hbase hs htu ht₁ hu₂ hb)
      (Prod.ext (cross_pick hbase hs htu ht₂ hu₁ hc) (cross_pick hbase hs htu ht₂ hu₂ hd)))

end
end NonFano.Geo.FrameCount
