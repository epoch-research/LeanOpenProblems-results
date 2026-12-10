import Submission.SevenSeeds
import Submission.SevenDegree

/-! # One static role and a single seed field for all retained sites

The carrier of marks is arbitrary and only their unit centers must be distinct. All
rosters are actual original marks. The two degree bounds use the very same coefficient
field obtained by adjoining fourteen marked sites, and no auxiliary center coordinates.
-/

namespace Erdos104.StaticSeeds
open SevenDegree SevenSeeds Finset

variable {E B C : Type*} {F K : Type*} [Field F] [Field K] [Algebra F K]

def coords {I : Type*} (p : I → K × K) : Set K :=
  Set.range (fun i ↦ (p i).1) ∪ Set.range (fun i ↦ (p i).2)

noncomputable def seedField (F : Type*) [Field F] [Algebra F K] (b c : Fin 7 → K × K) : IntermediateField F K :=
  IntermediateField.adjoin F (coords b ∪ coords c)

def InBase (S : IntermediateField F K) (p : K × K) := p.1 ∈ S ∧ p.2 ∈ S

def basePt {S : IntermediateField F K} {p : K × K} (h : InBase S p) : S × S :=
  (⟨p.1,h.1⟩,⟨p.2,h.2⟩)

lemma seeds_mem (F : Type*) [Field F] [Algebra F K] (b c : Fin 7 → K × K) (i : Fin 7) :
    InBase (seedField F b c) (b i) ∧ InBase (seedField F b c) (c i) := by
  have h := IntermediateField.subset_adjoin F (coords b ∪ coords c)
  exact ⟨⟨h (.inl (.inl ⟨i,rfl⟩)), h (.inl (.inr ⟨i,rfl⟩))⟩,
    h (.inr (.inl ⟨i,rfl⟩)), h (.inr (.inr ⟨i,rfl⟩))⟩

abbrev QuadraticAtMost (F : Type*) [Field F] [Algebra F K] (p : K × K) :=
  FiniteDimensional F (fieldOf F p) ∧ Module.finrank F (fieldOf F p) ≤ 2

/-- Sufficient over *any* intermediate field: the opposite seeds, plus the
static partner coordinates from the seven marks. Other static sites need not belong. -/
theorem captured_degree [CharZero F] (a : E → K × K) (b : E → B) (c : E → C)
    (p : B → K × K) (v : C → K × K) (z : E ↪ K × K)
    (hac : ∀ e, a e ≠ v (c e)) (ha : ∀ e, Cart (a e) (z e))
    (hb : ∀ e, Cart (p (b e)) (z e)) (hc : ∀ e, Cart (v (c e)) (z e))
    (S : IntermediateField F K) (seed : Fin 7 ↪ C) (x : B) (w : Fin 7 ↪ E)
    (hw : ∀ i, b (w i) = x ∧ c (w i) = seed i)
    (hs : ∀ i, InBase S (v (seed i))) (hstat : ∀ i, InBase S (a (w i))) :
    QuadraticAtMost S (p x) := by
  have hz (i) : onPt (algebraMap S K) (basePt (hs i)) = v (c (w i)) := by rw [(hw i).2]; rfl
  have hq (i) : onPt (algebraMap S K) (basePt (hstat i)) = a (w i) := rfl
  apply cart_degree (p x) (fun i ↦ basePt (hstat i)) (fun i ↦ basePt (hs i)) (w.trans z)
  · intro i h; exact hac (w i) ((hq i).symm.trans ((congrArg (onPt (algebraMap S K)) h).trans (hz i)))
  · intro i; simpa only [← (hw i).1,Function.Embedding.trans_apply] using hb (w i)
  · intro i; rw [hq]; exact ha (w i)
  · intro i; rw [hz]; exact hc (w i)

/-- Automatic pair cap for a finite family of actual distinct Cartesian unit circles. -/
theorem geometric_cap [Fintype E] [CharZero K] (b : E → B) (c : E → C)
    (p : B → K × K) (v : C → K × K) (z : E ↪ K × K)
    (hne : ∀ e, p (b e) ≠ v (c e))
    (hb : ∀ e, Cart (p (b e)) (z e)) (hc : ∀ e, Cart (v (c e)) (z e)) (x : B) (y : C) :
    (pairFiber b c x y).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp h
  have eqs {e} (he : e ∈ pairFiber b c x y) : b e = x ∧ c e = y := (mem_filter.mp he).2
  have siteNe : p x ≠ v y := by rw [← (eqs hi).1,← (eqs hi).2]; exact hne i
  have H {e} (he : e ∈ pairFiber b c x y) : Cart (p x) (z e) ∧ Cart (v y) (z e) := by
    rw [← (eqs he).1,← (eqs he).2]; exact ⟨hb e,hc e⟩
  rcases cart_pair siteNe (H hi) (H hj) (H hk) with h|h|h
  · exact hij (z.injective h)
  · exact hik (z.injective h)
  · exact hjk (z.injective h)

/-- The degree is obtained for every *site*, with unary witness assignments on site
labels (`Captured` depends on the site, not on an incident retained mark). -/
theorem select_cart [Fintype E] [Fintype B] [Fintype C] [CharZero F]
    (a : E → F × F) (b : E → B) (c : E → C) (p : B → K × K) (v : C → K × K) (z : E ↪ K × K)
    (hab : ∀ e, onPt (algebraMap F K) (a e) ≠ p (b e))
    (hac : ∀ e, onPt (algebraMap F K) (a e) ≠ v (c e)) (hbc : ∀ e, p (b e) ≠ v (c e))
    (ha : ∀ e, Cart (onPt (algebraMap F K) (a e)) (z e))
    (hb : ∀ e, Cart (p (b e)) (z e)) (hc : ∀ e, Cart (v (c e)) (z e))
    (D n : ℕ) (hB : Fintype.card B ≤ n) (hC : Fintype.card C ≤ n) (hD : 0 < D)
    (hden : n^2 ≤ D*Fintype.card E) (hn : 128*D ≤ n) :
    ∃ (s : Fin 7 ↪ B) (t : Fin 7 ↪ C) (H : Finset E),
      let S := seedField F (p ∘ s) (v ∘ t)
      n^2 ≤ densityLoss 2 D 7 * H.card ∧
      ∀ e ∈ H, Captured b c (b e) t ∧ Captured c b (c e) s ∧
        QuadraticAtMost S (p (b e)) ∧ QuadraticAtMost S (v (c e)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨s,t,H,hH,hw⟩ := select_dense b c 2 D n 7 hB hC (geometric_cap b c p v z hbc hb hc)
    (by decide) hD hden (by omega)
  let S := seedField F (p ∘ s) (v ∘ t)
  have hS (e) : InBase S (onPt (algebraMap F K) (a e)) := ⟨S.algebraMap_mem _,S.algebraMap_mem _⟩
  refine ⟨s,t,H,hH,fun e he ↦ ?_⟩
  obtain ⟨hb',hc'⟩ := hw e he
  refine ⟨hb',hc',?_,?_⟩
  · obtain ⟨w,hw⟩ := hb'
    exact captured_degree _ b c p v z hac ha hb hc S t _ w hw
      (fun i ↦ (seeds_mem F (p ∘ s) (v ∘ t) i).2) (fun i ↦ hS (w i))
  · obtain ⟨w,hw⟩ := hc'
    exact captured_degree _ c b v p z hab ha hc hb S s _ w hw
      (fun i ↦ (seeds_mem F (p ∘ s) (v ∘ t) i).1) (fun i ↦ hS (w i))

end Erdos104.StaticSeeds
