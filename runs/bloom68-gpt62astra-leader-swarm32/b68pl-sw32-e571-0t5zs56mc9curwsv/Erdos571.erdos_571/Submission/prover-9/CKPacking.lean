import FormalConjecturesUtil

/-!
# Selection from families of paths with small disjoint interiors

The argument only uses finite footprints and a forbidden set.  It is stated
for arbitrary witnesses, so the index type can be the oriented edges of the
finite graph whose paths are to be realized.
-/

namespace Erdos571.CK.Packing
open Finset
open scoped Classical
noncomputable section

universe u v w

variable {V : Type u} {T : Type v} {E : Type w}

/-- Fewer forbidden vertices than pairwise disjoint interiors leave an available witness. -/
theorem avoid_of_packed {P : Finset T} (foot : T → Finset V)
    (hp : (P : Set T).Pairwise fun p q ↦ Disjoint (foot p) (foot q))
    (bad : Finset V) (hc : #bad < #P) : ∃ p ∈ P, Disjoint (foot p) bad := by
  classical
  by_contra h
  push Not at h
  have hex (p : P) : ∃ z, z ∈ foot p ∧ z ∈ bad :=
    Finset.not_disjoint_iff.mp (h p p.2)
  let f (p : P) : bad := ⟨Classical.choose (hex p), (Classical.choose_spec (hex p)).2⟩
  have hf (p : P) : (f p : V) ∈ foot p := (Classical.choose_spec (hex p)).1
  have hinj : Function.Injective f := by
    intro p q he
    by_contra hne
    have hpq := hp p.2 q.2 (Subtype.coe_injective.ne hne)
    exact Finset.disjoint_left.mp hpq (hf p) (he ▸ hf q)
  have hh := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe] at hh
  omega

/-- If every path meets a given boundary set through its interior, a
rich-path avoidance oracle forces the boundary set to have at least `M`
elements. In the heavy case the boundary set is the set of neighbors of a
fixed endpoint lying in a prescribed reachability layer. -/
theorem card_ge_of_avoid (valid : T → Prop) (foot : T → Finset V) (M : ℕ)
    (hor : ∀ F : Finset V, #F < M → ∃ p, valid p ∧ Disjoint (foot p) F)
    (Z : Finset V) (hz : ∀ p, valid p → ∃ z, z ∈ foot p ∧ z ∈ Z) :
    M ≤ #Z := by
  by_contra! h
  obtain ⟨p,hp,hdis⟩ := hor Z h
  obtain ⟨z,hz₁,hz₂⟩ := hz p hp
  exact Finset.disjoint_left.mp hdis hz₁ hz₂

/-- Greedily choose one representative per role; all chosen footprints avoid
`bad` and are pairwise disjoint. Each individual avoidance oracle only needs
to handle sets of cardinality strictly less than `M`.  The witness type is
allowed to depend on the role. -/
theorem choose_disjoint [Fintype E] {W : E → Type v}
    (valid : (e : E) → W e → Prop) (foot : (e : E) → W e → Finset V)
    (bad : Finset V) (s M : ℕ)
    (hs : ∀ e p, valid e p → #(foot e p) ≤ s)
    (hM : #bad + Fintype.card E * s < M)
    (hor : ∀ e (F : Finset V), #F < M → ∃ p, valid e p ∧ Disjoint (foot e p) F) :
    ∃ f : (e : E) → W e, (∀ e, valid e (f e)) ∧
      (∀ e, Disjoint (foot e (f e)) bad) ∧
      Pairwise fun e e' ↦ Disjoint (foot e (f e)) (foot e' (f e')) := by
  classical
  have h0 : #(∅ : Finset V) < M := by simpa using (show 0 < M by omega)
  let f0 : (e : E) → W e := fun e ↦ Classical.choose (hor e ∅ h0)
  have aux (S : Finset E) : ∃ f : (e : E) → W e,
      (∀ e ∈ S, valid e (f e)) ∧ (∀ e ∈ S, Disjoint (foot e (f e)) bad) ∧
      (S : Set E).Pairwise fun e e' ↦ Disjoint (foot e (f e)) (foot e' (f e')) := by
    induction S using Finset.induction with
    | empty => exact ⟨f0, by simp, by simp, by simp⟩
    | @insert e S he ih =>
      obtain ⟨f,hv,hd,hpair⟩ := ih
      let F := bad ∪ S.biUnion (fun i ↦ foot i (f i))
      have hS : #(S.biUnion fun i ↦ foot i (f i)) ≤ Fintype.card E * s := calc
        _ ≤ ∑ i ∈ S, #(foot i (f i)) := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ S, s := Finset.sum_le_sum fun i hi ↦ hs i _ (hv i hi)
        _ = #S * s := by simp
        _ ≤ _ := Nat.mul_le_mul_right s (Finset.card_le_univ _)
      have hF : #F < M := by
        refine lt_of_le_of_lt ((Finset.card_union_le _ _).trans ?_) hM
        exact Nat.add_le_add_left hS _
      obtain ⟨p,hp,havo⟩ := hor e F hF
      have havoe : Disjoint (foot e p) bad := havo.mono_right Finset.subset_union_left
      have havoS {i : E} (hi : i ∈ S) : Disjoint (foot e p) (foot i (f i)) := by
        apply havo.mono_right
        exact (Finset.subset_biUnion_of_mem (fun i ↦ foot i (f i)) hi).trans Finset.subset_union_right
      let g : (i : E) → W i := Function.update f e p
      have ge : g e = p := Function.update_self ..
      have gS {i : E} (hi : i ∈ S) : g i = f i := by
        exact Function.update_of_ne (ne_of_mem_of_not_mem hi he) ..
      refine ⟨g, ?_, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simpa only [ge] using hp
        · simpa only [gS hi] using hv _ hi
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simpa only [ge] using havoe
        · simpa only [gS hi] using hd _ hi
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with hi' | hi' <;> rcases Finset.mem_insert.mp hj with hj' | hj'
        · exact (hij (hi'.trans hj'.symm)).elim
        · subst i; simpa only [ge, gS hj'] using havoS hj'
        · subst j; simpa only [ge, gS hi'] using (havoS hi').symm
        · simpa only [gS hi', gS hj'] using hpair hi' hj' hij
  obtain ⟨f,hv,hd,hpair⟩ := aux univ
  exact ⟨f, fun e ↦ hv _ (mem_univ e), fun e ↦ hd _ (mem_univ e),
    fun i j hij ↦ hpair (mem_univ i) (mem_univ j) hij⟩

end
end Erdos571.CK.Packing
