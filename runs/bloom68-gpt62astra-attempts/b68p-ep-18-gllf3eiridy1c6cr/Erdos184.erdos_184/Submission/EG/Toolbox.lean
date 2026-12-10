import Submission.EG.Basic

namespace EG
open Finset
noncomputable section

@[simp] theorem adj_inside {E : Ed} {U : Vs} {x y : ℕ} :
    s(x,y) ∈ inside E U ↔ s(x,y) ∈ E ∧ x ∈ U ∧ y ∈ U := by
  simp only [inside,cross,mem_filter]
  constructor
  · rintro ⟨he,a,ha,b,hb,h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨he,ha,hb⟩
    · exact ⟨he,hb,ha⟩
  · rintro ⟨he,hx,hy⟩; exact ⟨he,x,hx,y,hy,rfl⟩

theorem adj_cross {E : Ed} {A B : Vs} {x y : ℕ} : s(x,y) ∈ cross E A B ↔
    s(x,y) ∈ E ∧ (x ∈ A ∧ y ∈ B ∨ y ∈ A ∧ x ∈ B) := by
  simp only [cross,mem_filter]; apply and_congr_right; intro he
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr ⟨ha,hb⟩
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact ⟨x,ha,y,hb,rfl⟩
    · exact ⟨y,ha,x,hb,Sym2.eq_swap⟩

theorem On.mono {U V : Vs} {E F : Ed} (h : On V E) (hu : V ⊆ U) (he : F ⊆ E) : On U F := by
  intro x y hxy; obtain ⟨hx,hy,hn⟩ := h _ _ (he hxy); exact ⟨hu hx,hu hy,hn⟩
theorem On.inside {V : Vs} {E : Ed} (h : On V E) (U : Vs) : On U (inside E U) := by
  intro x y hxy; obtain ⟨he,hx,hy⟩ := adj_inside.mp hxy; exact ⟨hx,hy,(h _ _ he).2.2⟩

theorem covers_of_pieces {ι : Type*} (I : Finset ι) (e : ι → Ed) (he : ∀ i ∈ I, Piece (e i))
    (hd : (I : Set ι).PairwiseDisjoint e) : Covers (I.biUnion e) I.card := by
  classical
  refine ⟨I.image e,?_,?_,?_,card_image_le⟩
  · simpa using he
  · rintro a ha b hb hn; obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact hd hi hj (fun h => hn (congrArg e h))
  · ext u; simp [id]

theorem Covers.mono {E : Ed} {k m : ℕ} (h : Covers E k) (hkm : k ≤ m) : Covers E m := by
  rcases h with ⟨D,hp,hd,hu,hk⟩; exact ⟨D,hp,hd,hu,hk.trans hkm⟩

theorem covers_singles (E : Ed) : Covers E E.card := by
  have h := covers_of_pieces E (fun e => {e}) (fun e _ => Or.inl (card_singleton _)) (by
    intro e _ f _ hne; exact disjoint_singleton.mpr (by simpa using hne))
  simpa using h

theorem Covers.union {E F : Ed} {k m : ℕ} (h : Covers E k) (h' : Covers F m) (hd : Disjoint E F) :
    Covers (E ∪ F) (k+m) := by
  obtain ⟨D,hp,hD,hU,hk⟩ := h
  obtain ⟨T,ht,hT,hV,hm⟩ := h'
  have hDT : ∀ d ∈ D, ∀ e ∈ T, Disjoint d e := by
    intro d hd' e he
    exact hd.mono (hU ▸ subset_biUnion_of_mem id hd') (hV ▸ subset_biUnion_of_mem id he)
  refine ⟨D ∪ T,?_,?_,?_,(card_union_le ..).trans (Nat.add_le_add hk hm)⟩
  · intro e he; exact (mem_union.mp he).elim (hp _) (ht _)
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hD ha hb hab
    · exact hDT _ ha _ hb
    · exact (hDT _ hb _ ha).symm
    · exact hT ha hb hab
  · ext u; simp [← hU, ← hV, or_and_right, exists_or]

/-- Peeling premise at a fixed ambient scale. The output includes a certificate for all
edges outside the recursive remainder. -/
def PeelAt (n b s : ℕ) : Prop := ∀ {V : Vs} {E : Ed}, V.card ≤ n → On V E → Robust V E b s →
  ∃ W ⊆ V, ∃ R ⊆ E, On W R ∧ Covers (E \ R) (10*V.card) ∧ 100*W.card ≤ 99*V.card

def Routable (V : Vs) (E : Ed) (D : ℕ) : Prop := ∀ {ι : Type} (I : Finset ι) (x y : ι → ℕ),
  (∀ i ∈ I, x i ∈ V ∧ y i ∈ V) → (∀ v ∈ V, Load I x y v ≤ D) → Routes V E I x y

/-- The boundary scale for the local cleanup. -/
def betaDen (n : ℕ) := (lg n)^12
def cleanWidth (n : ℕ) := (lg n)^500
def initialWidth (n : ℕ) := (lg n)^2000

end
end EG
