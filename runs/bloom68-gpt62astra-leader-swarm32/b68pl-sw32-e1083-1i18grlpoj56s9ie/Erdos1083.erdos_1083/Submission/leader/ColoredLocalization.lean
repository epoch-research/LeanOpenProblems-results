import Submission.FatOverlay

/-! # Geometry-compatible coloring of finite point clouds and localization of motion estimates

First partition the cloud into fat cells, and independently refine each cell by a finite
partition. For each isometry the number of *actually interacting* refined cell pairs is
at most the active coarse-cell bound times the square of the local color count. The rich
mass sum only needs local bounds *proportional to the product of the actual cell masses*.
No bound on cardinalities of empty classes or geometric separation of subcolors is used.
-/
namespace Erdos1083.ColoredLocalization
open Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

variable {E : Type*} [NormedAddCommGroup E]

/-- Oriented mass under an arbitrary map. -/
def mass (f : E → E) (S T : Finset E) : ℕ := (S.filter fun x => f x ∈ T).card

variable {P : Finset E} {L : ℕ}
/-- A coarse cell (not its enclosing ball). -/
def cell (A : FatOverlay.Partition P L) (c : E) : Finset E := P.filter (fun x => A.owner x = c)

/-- Index a refined piece by both its coarse center and its actual point set. -/
def pieces (A : FatOverlay.Partition P L) (F : ∀ c, Finpartition (cell A c)) :
    Finset (E × Finset E) := A.centers.biUnion fun c => (F c).parts.image (Prod.mk c)

lemma mem_pieces {A : FatOverlay.Partition P L} {F : ∀ c, Finpartition (cell A c)} {i : E × Finset E} :
    i ∈ pieces A F ↔ i.1 ∈ A.centers ∧ i.2 ∈ (F i.1).parts := by
  rcases i with ⟨c,T⟩
  simp [pieces]

private def index (A : FatOverlay.Partition P L) (F : ∀ c, Finpartition (cell A c)) (x : E) : E × Finset E :=
  (A.owner x,(F (A.owner x)).part x)

private lemma index_mem {A : FatOverlay.Partition P L} {F : ∀ c, Finpartition (cell A c)}
    {x : E} (hx : x ∈ P) : index A F x ∈ pieces A F :=
  mem_pieces.mpr ⟨A.owner_mem _ hx,(F _).part_mem.mpr (mem_filter.mpr ⟨hx,rfl⟩)⟩

private lemma mem_part_index {A : FatOverlay.Partition P L} {F : ∀ c, Finpartition (cell A c)}
    {x : E} (hx : x ∈ P) : x ∈ (index A F x).2 := (F _).mem_part (mem_filter.mpr ⟨hx,rfl⟩)

private lemma mem_piece_iff {A : FatOverlay.Partition P L} {F : ∀ c, Finpartition (cell A c)}
    {i : E × Finset E} (hi : i ∈ pieces A F) (x : E) :
    x ∈ i.2 ↔ x ∈ P ∧ index A F x = i := by
  rcases i with ⟨c,T⟩
  obtain ⟨_,hi'⟩ := mem_pieces.mp hi
  constructor
  · intro hx
    obtain ⟨hxP,he⟩ := mem_filter.mp ((F c).le hi' hx)
    exact ⟨hxP, by dsimp only [index]; rw [he, (F c).part_eq_of_mem hi' hx]⟩
  · rintro ⟨hP,he⟩
    rw [← he]
    exact mem_part_index hP

/-- The sums of cardinalities and of match counts over the refined pieces count
all points and mass once, respectively (the second identity does not need isometry). -/
theorem sum_piece_card (A : FatOverlay.Partition P L) (F : ∀ c, Finpartition (cell A c)) :
    ∑ i ∈ pieces A F, i.2.card = P.card := by
  rw [card_eq_sum_card_fiberwise (s:=P) (t:=pieces A F) (f:=index A F) (fun x hx => index_mem hx)]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext x
  simp only [mem_filter, mem_piece_iff hi]

theorem sum_matches (A : FatOverlay.Partition P L) (F : ∀ c, Finpartition (cell A c)) (f : E → E) :
    ∑ k ∈ (pieces A F) ×ˢ (pieces A F), mass f k.1.2 k.2.2 = mass f P P := by
  let R := P.filter (fun x => f x ∈ P)
  let J := pieces A F ×ˢ pieces A F
  let j (x : E) := (index A F x, index A F (f x))
  have hm : ∀ x ∈ R, j x ∈ J := fun x hx =>
    mem_product.mpr ⟨index_mem (mem_filter.mp hx).1,index_mem (mem_filter.mp hx).2⟩
  change _ = R.card
  rw [card_eq_sum_card_fiberwise (s:=R) (t:=J) (f:=j) hm]
  apply sum_congr rfl
  intro k hk
  obtain ⟨h₁,h₂⟩ := mem_product.mp hk
  dsimp only [mass]
  congr 1
  ext x
  simp only [R, j, mem_filter, mem_piece_iff h₁, mem_piece_iff h₂]
  aesop

/-- Integer bound for the number of active refined cell pairs. -/
theorem active_bound [NormedSpace ℝ E] [ProperSpace E] : ∃ K : ℕ, ∀ {S : Finset E} {l q : ℕ}
    (A : FatOverlay.Partition S l) (F : ∀ c, Finpartition (cell A c)),
    (∀ c ∈ A.centers, (F c).parts.card ≤ q) → ∀ f : E → E, Isometry f →
    (((pieces A F) ×ˢ (pieces A F)).filter (fun k => 0 < mass f k.1.2 k.2.2)).card ≤
      K * A.centers.card * q^2 := by
  obtain ⟨K,hK⟩ := FatOverlay.partition_overlay E
  refine ⟨2*K,?_⟩
  intro S l q A F hq f hf
  let I := pieces A F
  let J := (I ×ˢ I).filter (fun k => 0 < mass f k.1.2 k.2.2)
  let p (k : (E × Finset E) × (E × Finset E)) := (k.1.1,k.2.1)
  have hmem {k} (hk : k ∈ J) : k.1.1 ∈ A.centers ∧ k.2.1 ∈ A.centers ∧
      k.1.2 ∈ (F k.1.1).parts ∧ k.2.2 ∈ (F k.2.1).parts := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hk).1
    exact ⟨(mem_pieces.mp h₁).1,(mem_pieces.mp h₂).1,(mem_pieces.mp h₁).2,(mem_pieces.mp h₂).2⟩
  have ho : (J.image p).card ≤ K * (A.centers.card+A.centers.card) := by
    apply hK A A f hf
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨x,hx⟩ := card_pos.mp (mem_filter.mp hk).2
    obtain ⟨_,_,h₁,h₂⟩ := hmem hk
    obtain ⟨hx₁,he₁⟩ := mem_filter.mp ((F _).le h₁ (mem_filter.mp hx).1)
    obtain ⟨hx₂,he₂⟩ := mem_filter.mp ((F _).le h₂ (mem_filter.mp hx).2)
    exact ⟨x,hx₁,hx₂,he₁,he₂⟩
  have hsingle (i : E × E) (hi : i ∈ J.image p) : (J.filter fun k => p k = i).card ≤ q^2 := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb,_,_⟩ := hmem hk
    let S' := J.filter fun k' => p k' = p k
    let g (k' : (E × Finset E) × (E × Finset E)) := (k'.1.2,k'.2.2)
    have hsub : S'.image g ⊆ (F k.1.1).parts ×ˢ (F k.2.1).parts := by
      intro w hw
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      obtain ⟨_,_,h₁,h₂⟩ := hmem ha
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      rw [← he₁,← he₂]
      exact mem_product.mpr ⟨h₁,h₂⟩
    have hinj : Set.InjOn g S' := by
      intro a ha b hb he
      have hp := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hp
      exact Prod.ext (Prod.ext h₁ he₁) (Prod.ext h₂ he₂)
    change S'.card ≤ _
    rw [←card_image_of_injOn hinj]
    exact (card_le_card hsub).trans (by rw [card_product, sq]; gcongr <;> apply hq <;> assumption)
  change J.card ≤ _
  calc J.card = _ := card_eq_sum_card_image p J
       _ ≤ ∑ _ ∈ J.image p, q^2 := sum_le_sum hsingle
       _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; nlinarith [Nat.mul_le_mul_right (q^2) ho]

/-- Sum of masses in a family of motions contributed by pieces meeting a richness threshold. -/
def richMass {γ : Type*} (G : Finset γ) (f : γ → E → E) (S T : Finset E) (u : ℝ) : ℝ :=
  ∑ g ∈ G with u ≤ (mass (f g) S T : ℝ), (mass (f g) S T : ℝ)

/-- A local mass estimate on each ordered pair of classes transposes to a global estimate.
The local coefficient multiplies the *actual* two class sizes, which avoids losses from
empty or small packets. `J` is an upper bound for the number of active refined cell-pairs. -/
theorem transpose {γ : Type*} (G : Finset γ) (f : γ → E → E) (A : FatOverlay.Partition P L)
    (F : ∀ c, Finpartition (cell A c)) {r J u z : ℝ} (hu : 0 ≤ u)
    (hrich : ∀ g ∈ G, r ≤ (mass (f g) P P : ℝ))
    (hactive : ∀ g ∈ G,
      ((((pieces A F) ×ˢ (pieces A F)).filter fun k => 0 < mass (f g) k.1.2 k.2.2).card : ℝ) ≤ J)
    (hlight : 2*J*u ≤ r)
    (hlocal : ∀ i ∈ pieces A F, ∀ j ∈ pieces A F, richMass G f i.2 j.2 u ≤ z*(i.2.card*j.2.card)) :
    (G.card:ℝ)*r ≤ 2*z*(P.card:ℝ)^2 := by
  let I := pieces A F
  let C := I ×ˢ I
  let w (g : γ) (k : (E × Finset E) × (E × Finset E)) := mass (f g) k.1.2 k.2.2
  let h (g : γ) (k : (E × Finset E) × (E × Finset E)) : ℝ := if u ≤ (w g k : ℝ) then (w g k : ℝ) else 0
  have hlow (g) (hg : g ∈ G) : r ≤ 2 * ∑ k ∈ C, h g k := by
    have hs : ∑ k ∈ C, (w g k : ℝ) ≤ (∑ k ∈ C,h g k) + ∑ k ∈ C, if 0 < w g k then u else 0 := by
      rw [←sum_add_distrib]
      apply sum_le_sum
      intro i _
      dsimp only [h]
      by_cases hz : w g i = 0
      · simp [hz]
      · simp only [Nat.pos_of_ne_zero hz, if_true]
        split_ifs <;> linarith
    have hsum : ∑ k ∈ C, (w g k : ℝ) = mass (f g) P P := by exact_mod_cast sum_matches A F (f g)
    rw [hsum, ← sum_filter (fun k => 0 < w g k), sum_const, nsmul_eq_mul] at hs
    have hJ := mul_le_mul_of_nonneg_right (hactive g hg) hu
    change (((C.filter fun k => 0 < w g k).card:ℝ)*u) ≤ J*u at hJ
    linarith [hrich g hg]
  have hsize : (∑ i ∈ I, (i.2.card:ℝ)) = P.card := by exact_mod_cast sum_piece_card A F
  calc
    _ = ∑ _ ∈ G, r := by simp
    _ ≤ ∑ g ∈ G, 2 * ∑ k ∈ C,h g k := sum_le_sum hlow
    _ = 2 * ∑ k ∈ C, ∑ g ∈ G,h g k := by rw [←mul_sum, sum_comm]
    _ ≤ 2 * ∑ k ∈ C, z*((k.1.2.card:ℝ)*k.2.2.card) := by
      gcongr 1
      apply sum_le_sum
      intro k hk
      obtain ⟨hi,hj⟩ := mem_product.mp hk
      simpa only [richMass,h,w,sum_filter] using hlocal _ hi _ hj
    _ = _ := by
      rw [←mul_sum, sum_product]; dsimp only
      rw [←sum_mul_sum, hsize]; ring

/-- Localization in any fixed proper real normed space, with an arbitrary packet property. To
apply this, supply small partitions into good packets for *arbitrary* subsets of bounded size
inside `P`. The isometry group is presented by an arbitrary finite indexed list `G`. -/
theorem localize (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ {γ : Type*} (G : Finset γ) (f : γ → E → E) (P : Finset E) (l q : ℕ)
      (Good : Finset E → Prop) (u z r : ℝ), 2 ≤ l → l ≤ P.card → 0 ≤ u →
      (∀ g ∈ G, Isometry (f g)) → (∀ g ∈ G, r ≤ (mass (f g) P P:ℝ)) →
      (∀ S ⊆ P, S.card ≤ l → ∃ π : Finpartition S, π.parts.card ≤ q ∧ ∀ X ∈ π.parts, Good X) →
      (∀ X ⊆ P, Good X → ∀ Y ⊆ P, Good Y → richMass G f X Y u ≤ z*(X.card*Y.card)) →
      2*(H:ℝ)*(P.card:ℝ)*(q:ℝ)^2*u ≤ r*l →
      (G.card:ℝ)*r ≤ 2*z*(P.card:ℝ)^2 := by
  obtain ⟨K₁,hpart⟩ := FatOverlay.partitions E
  obtain ⟨K₂,hover⟩ := active_bound (E:=E)
  refine ⟨max 1 (K₂*K₁),le_max_left ..,?_⟩
  intro γ G f P l q Good u z r hl hlP hu hf hrich hcolor hlocal hlight
  obtain ⟨A,hA⟩ := hpart P l hl hlP
  have hcell (c : E) : (cell A c).card ≤ l := by
    by_cases hc : c ∈ A.centers
    · exact A.cell_card _ hc
    · have : cell A c = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        obtain ⟨hxP,he⟩ := mem_filter.mp hx
        exact hc (he ▸ A.owner_mem x hxP)
      simp [this]
  choose F hq hgood using fun c => hcolor (cell A c) (filter_subset ..) (hcell c)
  apply transpose G f A F hu hrich (J:=(K₂:ℝ)*A.centers.card*(q:ℝ)^2)
  · intro g hg
    exact_mod_cast hover A F (fun c _ => hq c) (f g) (hf g hg)
  · have hlpos : (0:ℝ)<l := by exact_mod_cast (show 0<l by omega)
    have ha : (A.centers.card:ℝ)*l ≤ K₁*P.card := by exact_mod_cast hA
    have hK : (K₂:ℝ)*K₁ ≤ (max 1 (K₂*K₁):ℕ) := by exact_mod_cast (le_max_right 1 _)
    apply (le_of_mul_le_mul_right _ hlpos)
    calc 2 * ((K₂:ℝ)*A.centers.card*(q:ℝ)^2)*u*l = 2*(K₂:ℝ)*(A.centers.card*l)*q^2*u := by ring
         _ ≤ 2*(K₂:ℝ)*(K₁*P.card)*q^2*u := by gcongr
         _ = 2*((K₂:ℝ)*K₁)*P.card*q^2*u := by ring
         _ ≤ 2*(max 1 (K₂*K₁):ℕ)*P.card*q^2*u := by gcongr
         _ ≤ _ := hlight
  · intro i hi j hj
    obtain ⟨_,hi'⟩ := mem_pieces.mp hi
    obtain ⟨_,hj'⟩ := mem_pieces.mp hj
    exact hlocal i.2 (((F _).le hi').trans (filter_subset ..)) (hgood _ _ hi')
      j.2 (((F _).le hj').trans (filter_subset ..)) (hgood _ _ hj')

end
end Erdos1083.ColoredLocalization
