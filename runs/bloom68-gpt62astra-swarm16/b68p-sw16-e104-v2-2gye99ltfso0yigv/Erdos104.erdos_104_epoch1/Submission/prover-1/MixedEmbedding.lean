import Submission.MixedFromRedraw

/-!
# Field-mixing sparsity for any finite genuine drawing in a field of real germs

A field of coordinates can be embedded in a real ultrapower without choosing
an embedding of the whole field in ℝ and without supplying names in a chart.
Representative choices are only used on the finitely many displayed scalars.
-/

noncomputable section
namespace Erdos104.MixedEmbedding
open Filter Finset CapturedReal GermPatches MixedFromRedraw
open scoped Classical

section
variable {ι R : Type*} [Field R] (u : Ultrafilter ι) (φ : R →+* Point u ℝ)
variable {v h : ℕ} (p : Drawing R v h)

/-- An ordinary Cartesian drawing at each index. It need not be genuine everywhere. -/
def realize (i : ι) (a : Node v h) : Plane ℝ :=
  (rep u (φ (p a).1) i, rep u (φ (p a).2) i)

private lemma eq_of_eventual_eq (a b : Node v h)
    (hab : ∀ᶠ i in u, realize u φ p i a = realize u φ p i b) : p a = p b := by
  apply Prod.ext <;> apply φ.injective
  · simpa only [germ_rep] using (germ_eq_iff u).mpr
      (show rep u (φ (p a).1) =ᶠ[u] rep u (φ (p b).1) from hab.mono fun _ h => congrArg Prod.fst h)
  · simpa only [germ_rep] using (germ_eq_iff u).mpr
      (show rep u (φ (p a).2) =ᶠ[u] rep u (φ (p b).2) from hab.mono fun _ h => congrArg Prod.snd h)

/-- All honest bars and all noncoincidences hold on one filter-large set. -/
theorem eventually_realize {s : Slots v h} (hp : Genuine s p) :
    ∀ᶠ i in u, Genuine s (realize u φ p i) := by
  have each_inj {k : ℕ} (f : Fin k → Node v h) (hf : Function.Injective (p ∘ f)) :
      ∀ᶠ i in u, Function.Injective (realize u φ p i ∘ f) := by
    change ∀ᶠ i in u, ∀ a b, realize u φ p i (f a) = realize u φ p i (f b) → a = b
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => Ultrafilter.eventually_imp.mpr fun he => ?_
    exact Eventually.of_forall fun _ => hf (eq_of_eventual_eq u φ p _ _ he)
  have bars : ∀ᶠ i in u, ∀ e j, sqDist (realize u φ p i (.inl (s e j))) (realize u φ p i (.inr e)) = 1 := by
    refine eventually_all.mpr fun e => eventually_all.mpr fun j => (germ_eq_iff u).mp ?_
    let a := p (.inl (s e j)); let b := p (.inr e)
    change (germ u (rep u (φ a.1)) - germ u (rep u (φ b.1)))^2 +
      (germ u (rep u (φ a.2)) - germ u (rep u (φ b.2)))^2 = 1
    simpa only [germ_rep, ← map_sub, ← map_pow, ← map_add, ← map_one φ] using
      (show φ ((a.1-b.1)^2 + (a.2-b.2)^2) = φ 1 from congrArg φ (hp.bars e j))
  filter_upwards [each_inj Sum.inl hp.sites, each_inj Sum.inr hp.centers, bars] with _ hs hc hb
  exact ⟨hs,hc,hp.distinct,hb⟩

theorem firstPt_realize (a : Node v h) : firstPt u (realize u φ p) a =
    (complexify u (φ (p a).1),complexify u (φ (p a).2)) := by
  let x := φ (p a).1; let y := φ (p a).2
  change (germ u (fun i => ((rep u x i : ℝ) : ℂ)),germ u (fun i => ((rep u y i : ℝ) : ℂ))) =
    (complexify u x,complexify u y)
  conv_rhs => rw [← germ_rep u x,← germ_rep u y]
  rfl

/-- Field membership at a scalar is read using the image of the *given* subfield,
not any arbitrary extension or its real or algebraic closure. -/
private lemma mem_map_iff {K : Type*} [Field K] (f : R →+* K) (B : Subfield R) (x : R) :
    f x ∈ B.map f ↔ x ∈ B := by
  constructor
  · rintro ⟨y,hy,he⟩; exact f.injective he ▸ hy
  · intro hx; exact Subfield.mem_map.mpr ⟨_,hx,rfl⟩

include u φ in
theorem mixedCost_embedded (B : Subfield R) (s : Slots v h) (hp : Genuine s p) {η : ℝ} {n : ℕ}
    (cost : MixedCost η n) (hcap : v ≤ n) :
    (univ.filter fun e => FieldSpread.Mixed (fun a : Fin v =>
      (p (.inl a)).1 ∈ B ∧ (p (.inl a)).2 ∈ B) (s e)).card ≤ 2 * ⌊η*(n:ℝ)^2⌋₊ := by
  let ψ := (complexify u).comp φ
  have read (a : Fin v) : (firstPt u (realize u φ p) (.inl a)).1 ∈ B.map ψ ∧
      (firstPt u (realize u φ p) (.inl a)).2 ∈ B.map ψ ↔ (p (.inl a)).1 ∈ B ∧ (p (.inl a)).2 ∈ B := by
    rw [firstPt_realize]; exact (mem_map_iff ψ B _).and (mem_map_iff ψ B _)
  refine le_trans (card_le_card ?_) (mixedCost_field u (B.map ψ) s
    (realize u φ p) (eventually_realize u φ p hp) cost hcap)
  intro e he; apply mem_filter.mpr; simpa only [FieldSpread.Mixed,read] using mem_filter.mp he

end

/-- No `PrepFamily`, first sequence of charts, bound on field generators, or
compatibility between the external subfield and slices. The threshold is independent
even of the real germ field into which the given field embeds. -/
theorem of_redraw (law : PinnedRedrawBound) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → ∀ {ι R : Type*} [Field R] (u : Ultrafilter ι)
      (_φ : R →+* Point u ℝ) (B : Subfield R) {v h : ℕ} (s : Slots v h) (p : Drawing R v h),
      v ≤ n → Genuine s p → (univ.filter fun e => FieldSpread.Mixed (fun a : Fin v =>
        (p (.inl a)).1 ∈ B ∧ (p (.inl a)).2 ∈ B) (s e)).card ≤ ⌊ε*(n:ℝ)^2⌋₊ := by
  obtain ⟨m,hm⟩ := law (ε/2) (half_pos hε)
  refine ⟨m,fun n hn {_ _} _ u φ B {_ _} s p hcap hp => ?_⟩
  refine (mixedCost_embedded u φ p B s hp (hm n hn) hcap).trans (Nat.le_floor ?_)
  have hf : (⌊ε/2*(n:ℝ)^2⌋₊ : ℝ) ≤ ε/2*(n:ℝ)^2 := Nat.floor_le (by positivity)
  push_cast; linarith

end Erdos104.MixedEmbedding
