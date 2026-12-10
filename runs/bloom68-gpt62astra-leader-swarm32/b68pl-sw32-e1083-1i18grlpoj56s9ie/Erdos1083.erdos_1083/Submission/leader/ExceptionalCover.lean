import FormalConjecturesUtil

/-! # Finite covers by exceptional motion matches for the retained-pair estimate -/

noncomputable section
namespace Erdos1083.ExceptionalCover

variable {X γ : Type*}

/-- A motion's graph contains the source-target label `p`. -/
def Hits (act : γ → X → X) (g : γ) (p : X × X) : Prop := act g p.1 = p.2

/-- The motion labels matched inside a fixed cloud. -/
def matchLabels (P : Finset X) (act : γ → X → X) (g : γ) : Finset (X × X) := by
  classical exact (P ×ˢ P).filter (Hits act g)

/-- Unordered-as-a-set but ordered-as-labels; this is exactly the mass used in
`ColoredLocalization`, also when the source cloud equals the target cloud. -/
def mass (A B : Finset X) (f : X → X) : ℕ := by classical exact (A.filter fun x => f x ∈ B).card

@[simp] theorem mem_matchLabels (P : Finset X) (act : γ → X → X) (g : γ) (p : X × X) :
    p ∈ matchLabels P act g ↔ p ∈ P ×ˢ P ∧ Hits act g p := by
  classical exact Finset.mem_filter

@[simp] theorem card_matchLabels (P : Finset X) (act : γ → X → X) (g : γ) :
    (matchLabels P act g).card = mass P P (act g) := by
  classical
  unfold mass
  have he : matchLabels P act g = (P.filter fun x => act g x ∈ P).image (fun x => (x, act g x)) := by
    ext ⟨x,y⟩
    simp only [mem_matchLabels, Finset.mem_product, Hits, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,hy⟩,rfl⟩; exact ⟨x,⟨hx,hy⟩,rfl,rfl⟩
    · rintro ⟨_,⟨hx,hy⟩,rfl,rfl⟩; exact ⟨⟨hx,hy⟩,rfl⟩
  rw [he, Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]

/-- All endpoints *not* covered together with the anchor `p` by a high motion.
The quantifier is over every high motion, not over a prematurely chosen finite list. -/
def unhit (P : Finset X) (act : γ → X → X) (High : γ → Prop) (p : X × X) : Finset (X × X) := by
  classical exact (P ×ˢ P).filter (fun q => ¬ ∃ g, High g ∧ Hits act g p ∧ Hits act g q)

@[simp] theorem mem_unhit (P : Finset X) (act : γ → X → X) (High : γ → Prop) (p q : X × X) :
    q ∈ unhit P act High p ↔ q ∈ P ×ˢ P ∧ ¬ ∃ g, High g ∧ Hits act g p ∧ Hits act g q := by
  classical exact Finset.mem_filter

/-- A finite exceptional list suffices without any prior finiteness assumption
on the high motions: select *one witness per hit pair*. Thus a moment estimate
on arbitrary finite subfamilies suffices in `EdgeCap`. -/
theorem exists_cover (P : Finset X) (act : γ → X → X) (High : γ → Prop) :
    ∃ G : Finset γ, (∀ g ∈ G, High g) ∧ ∀ p ∈ P ×ˢ P, ∀ q ∈ P ×ˢ P,
      q ∈ unhit P act High p ∨ ∃ g ∈ G, p ∈ matchLabels P act g ∧ q ∈ matchLabels P act g := by
  classical
  let S := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun t => ∃ g, High g ∧ Hits act g t.1 ∧ Hits act g t.2
  have h (t : S) : ∃ g, High g ∧ Hits act g t.val.1 ∧ Hits act g t.val.2 := (Finset.mem_filter.mp t.property).2
  let f (t : S) := (h t).choose
  have hf (t : S) : High (f t) ∧ Hits act (f t) t.val.1 ∧ Hits act (f t) t.val.2 := (h t).choose_spec
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro g hg
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hg
    exact (hf t).1
  intro p hp q hq
  by_cases hh : ∃ g, High g ∧ Hits act g p ∧ Hits act g q
  · let t : S := ⟨(p,q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hh⟩⟩
    exact Or.inr ⟨f t, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (mem_matchLabels _ _ _ _).mpr ⟨hp,(hf t).2.1⟩, (mem_matchLabels _ _ _ _).mpr ⟨hq,(hf t).2.2⟩⟩
  · exact Or.inl ((mem_unhit _ _ _ _ _).mpr ⟨hq,hh⟩)

/-- Costed form matching the square-sum term of the retained-pair certificate. -/
theorem exists_cover_of_moment (P : Finset X) (act : γ → X → X) (High : γ → Prop) (B : ℝ)
    (hM : ∀ G : Finset γ, (∀ g ∈ G, High g) → (∑ g ∈ G, (mass P P (act g) : ℝ)^2) ≤ B) :
    ∃ G : Finset γ, (∀ g ∈ G, High g) ∧ (∑ g ∈ G, ((matchLabels P act g).card : ℝ)^2) ≤ B ∧
      ∀ p ∈ P ×ˢ P, ∀ q ∈ P ×ˢ P, q ∈ unhit P act High p ∨
        ∃ g ∈ G, p ∈ matchLabels P act g ∧ q ∈ matchLabels P act g := by
  obtain ⟨G, hg, hc⟩ := exists_cover P act High
  exact ⟨G,hg,by simpa only [card_matchLabels] using hM G hg,hc⟩

/-- The high-motion subfamily is filtered at the real threshold of the geometric
moment estimate. A floor of that threshold is an admissible integer mass bound. -/
def highAt (P : Finset X) (act : γ → X → X) (T : ℝ) (g : γ) : Prop := T ≤ (mass P P (act g) : ℝ)

theorem low_le_floor (P : Finset X) (act : γ → X → X) (T : ℝ) (g : γ) (h : ¬ highAt P act T g) :
    mass P P (act g) ≤ ⌊T⌋₊ := Nat.le_floor (le_of_not_ge h)

/-- Drop-in costed finite cover for a dyadic/threshold second-moment estimate. -/
theorem cover_at (P : Finset X) (act : γ → X → X) (T B : ℝ)
    (hm : ∀ G : Finset γ, (∑ g ∈ G with T ≤ (mass P P (act g) : ℝ), (mass P P (act g) : ℝ)^2) ≤ B) :
    ∃ G : Finset γ, (∀ g ∈ G, highAt P act T g) ∧ (∑ g ∈ G, ((matchLabels P act g).card : ℝ)^2) ≤ B ∧
      ∀ p ∈ P ×ˢ P, ∀ q ∈ P ×ˢ P, q ∈ unhit P act (highAt P act T) p ∨
        ∃ g ∈ G, p ∈ matchLabels P act g ∧ q ∈ matchLabels P act g := by
  apply exists_cover_of_moment
  intro G hG
  have h : G.filter (fun g => T ≤ (mass P P (act g) : ℝ)) = G := Finset.filter_true_of_mem hG
  simpa only [h] using hm G

/-- Occupancy of an exceptional plane's remaining marks cannot exceed the
low-motion mass. This only needs the existence of one motion matching the
anchor and the whole bag. -/
theorem card_le_of_unhit {P : Finset X} {act : γ → X → X} {High : γ → Prop} {p : X × X}
    {Z : Finset (X × X)} {T : ℕ} (hZ : Z ⊆ unhit P act High p)
    (hlow : ∀ g, ¬ High g → mass P P (act g) ≤ T)
    (hm : ∃ g, Hits act g p ∧ ∀ q ∈ Z, Hits act g q) : Z.card ≤ T := by
  obtain ⟨g,hg,hq⟩ := hm
  by_cases hn : Z.Nonempty
  · obtain ⟨r,hr⟩ := hn
    have hnon := ((mem_unhit _ _ _ _ _).mp (hZ hr)).2
    have hg' : ¬ High g := fun h => hnon ⟨g,h,hg,hq r hr⟩
    calc
      _ ≤ (matchLabels P act g).card := Finset.card_le_card fun q h => (mem_matchLabels _ _ _ _).mpr
            ⟨((mem_unhit _ _ _ _ _).mp (hZ h)).1,hq q h⟩
      _ = _ := card_matchLabels _ _ _
      _ ≤ _ := hlow g hg'
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- For larger dimensions the unconditional bound by the number of sources
requires neither a moment nor an anchor. -/
theorem card_le_source {A B : Finset X} {act : γ → X → X} {Z : Finset (X × X)} (hZ : Z ⊆ A ×ˢ B)
    (hm : ∃ g, ∀ q ∈ Z, Hits act g q) : Z.card ≤ A.card := by
  classical
  obtain ⟨g,hg⟩ := hm
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro q hq; exact (Finset.mem_product.mp (hZ hq)).1
  · intro p hp q hq he
    exact Prod.ext he ((hg _ hp).symm.trans ((congrArg (act g) he).trans (hg _ hq)))

end Erdos1083.ExceptionalCover
