import Submission.RankGrowth
import Submission.RankRoutes
import Submission.NoBiclique
import Submission.Selector

/-!
# Thin biclique-free routing graphs

Select edges first. A predecessor needs one edge into the target and, only at
seed rank, one edge from the start. For fixed endpoints these requirements are
disjoint across predecessors. Then color the vertices, balancing the surviving
predecessors for each endpoint pair and each of the three colors.
-/

namespace E184
namespace ThinSelector

/-- Indexed form of the selector, with a *real* common lower bound on the
number of blocks. Deduplicating the demands leaves at most `I.card` events. -/
theorem select_indexed {α ι : Type*} [DecidableEq α] (s : Finset α) {r : ℕ} [NeZero r]
    (I : Finset ι) (B : ι → Finset (Finset α)) (k : ι → Fin r) (F : Finset (Finset α)) {L : ℝ}
    (hmin : ∀ i ∈ I, L ≤ ((B i).card : ℝ))
    (hmem : ∀ i ∈ I, ∀ b ∈ B i, b ⊆ s ∧ b.card ≤ 2)
    (hdis : ∀ i ∈ I, (B i : Set (Finset α)).PairwiseDisjoint id)
    (hF : ∀ S ∈ F, S ⊆ s)
    (hbudget : (I.card : ℝ) * Real.exp (-L / (10 * (r : ℝ)^2)) +
      (∑ S ∈ F, (r : ℝ)⁻¹ ^ S.card) < 1) :
    ∃ f : α → Fin r,
      (∀ i ∈ I, (B i).card ≤ 2 * r^2 * ((B i).filter fun b => ∀ x ∈ b, f x = k i).card) ∧
      ∀ S ∈ F, ∃ x ∈ S, f x ≠ 0 := by
  classical
  let Q := I.image fun i => (B i, k i)
  have hcard : Q.card ≤ I.card := Finset.card_image_le
  have hsum : (∑ q ∈ Q, Real.exp (-(q.1.card : ℝ) / (10 * (r : ℝ)^2))) ≤
      (I.card : ℝ) * Real.exp (-L / (10 * (r : ℝ)^2)) := calc
    _ ≤ ∑ _q ∈ Q, Real.exp (-L / (10 * (r : ℝ)^2)) := Finset.sum_le_sum fun q hq => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hmin i hi)) (by positivity))
    _ = (Q.card : ℝ) * Real.exp (-L / (10 * (r : ℝ)^2)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_nonneg _)
  obtain ⟨f, hits, avoid⟩ := exists_selector_coloring s r Q F (by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    exact hmem i hi) (by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    exact hdis i hi) hF ((add_le_add hsum (le_refl _)).trans_lt hbudget)
  exact ⟨f, fun i hi => hits _ (Finset.mem_image_of_mem _ hi), avoid⟩

private theorem card_filter_image {α β : Type*} [DecidableEq β] {a : Finset α} {f : α → β}
    (hinj : Set.InjOn f a) (P : β → Prop) [DecidablePred P] :
    ((a.image f).filter P).card = (a.filter fun z => P (f z)).card := by
  rw [Finset.filter_image]
  apply Finset.card_image_of_injOn
  intro z hz z' hz' h
  exact hinj (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz').1 h

section Blocks
variable {α : Type*} [DecidableEq α] (x y : α) (seed : α → Prop) [DecidablePred seed]

/-- The edge requirements associated to predecessor `z`. -/
def edgeBlock (z : α) : Finset (Sym2 α) :=
  if seed z then {s(y,z), s(x,z)} else {s(y,z)}

private theorem mem_edgeBlock {q : Sym2 α} {z : α} :
    q ∈ edgeBlock x y seed z ↔ q = s(y,z) ∨ seed z ∧ q = s(x,z) := by
  by_cases h : seed z <;> simp [edgeBlock, h]

theorem all_edgeBlock (z : α) (P : Sym2 α → Prop) :
    (∀ q ∈ edgeBlock x y seed z, P q) ↔ P s(y,z) ∧ (seed z → P s(x,z)) := by
  by_cases h : seed z <;> simp [edgeBlock, h]

theorem card_edgeBlock_le (z : α) : (edgeBlock x y seed z).card ≤ 2 := by
  by_cases h : seed z
  · simpa only [edgeBlock, if_pos h] using (Finset.card_le_two (a := s(y,z)) (b := s(x,z)))
  · simp [edgeBlock, h]

/-- A shared edge contains `z`; in the other block its only possible endpoint
besides `x` or `y` is `z'`. This also works when `x = y`. -/
private theorem eq_of_overlap {z z' : α} {q : Sym2 α} (hzx : z ≠ x) (hzy : z ≠ y)
    (hq : q ∈ edgeBlock x y seed z) (hq' : q ∈ edgeBlock x y seed z') : z = z' := by
  have hz : z ∈ q := by
    rcases (mem_edgeBlock x y seed).mp hq with rfl | ⟨_, rfl⟩ <;> exact Sym2.mem_mk_right _ _
  rcases (mem_edgeBlock x y seed).mp hq' with rfl | ⟨_, rfl⟩
  · exact (Sym2.mem_iff.mp hz).resolve_left hzy
  · exact (Sym2.mem_iff.mp hz).resolve_left hzx

/-- Distinct predecessors give distinct, edge-disjoint blocks. -/
theorem separated_edgeBlocks (a : Finset α) (ha : ∀ z ∈ a, z ≠ x ∧ z ≠ y) :
    Set.InjOn (edgeBlock x y seed) a ∧
      (a.image (edgeBlock x y seed) : Set (Finset (Sym2 α))).PairwiseDisjoint id := by
  constructor
  · intro z hz z' _ heq
    have hq : s(y,z) ∈ edgeBlock x y seed z := (mem_edgeBlock ..).mpr (Or.inl rfl)
    exact eq_of_overlap x y seed (ha z hz).1 (ha z hz).2 hq (heq ▸ hq)
  · intro b hb b' hb' hne
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z', _, rfl⟩ := Finset.mem_image.mp hb'
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    exact hne (congrArg _ (eq_of_overlap x y seed (ha z hz).1 (ha z hz).2 hq hq'))

end Blocks

section RankBlocks
variable {v : Nodes} {e : Edges} {m D x : ℕ} (C : RankCert v e m D x)

private abbrev rankBlock (y : ℕ) := edgeBlock x y fun z => C.rk z ≤ 1

def rankBlocks (y : ℕ) : Finset Edges := (C.pred y).image (rankBlock C y)

private theorem separated_rankBlocks (hg : IsGraph v e) {y : ℕ} (hy : y ∈ v) :
    Set.InjOn (rankBlock C y) (C.pred y) ∧ (rankBlocks C y : Set Edges).PairwiseDisjoint id := by
  apply separated_edgeBlocks
  intro z hz
  exact ⟨fun h => C.neq y hy (h ▸ hz), (hg (C.nbr y hy z hz)).2.2.symm⟩

private theorem rankBlocks_spec {y : ℕ} (hy : y ∈ v) {b : Edges} (hb : b ∈ rankBlocks C y) :
    b ⊆ e ∧ b.card ≤ 2 := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
  exact ⟨(all_edgeBlock ..).mpr ⟨C.nbr y hy z hz, (C.seed z (C.inside y hy hz)).mp⟩,
    card_edgeBlock_le ..⟩

theorem card_rankBlocks (hg : IsGraph v e) {y : ℕ} (hy : y ∈ v) :
    (rankBlocks C y).card = (C.pred y).card :=
  Finset.card_image_of_injOn (separated_rankBlocks C hg hy).1

/-- When color `k` is retained, monochromatic edge blocks correspond exactly
to the candidates in the retained graph, including their conditional seed test. -/
theorem card_rankBlock_hits {β : Type*} [DecidableEq β] (hg : IsGraph v e) {y : ℕ} (hy : y ∈ v)
    (f : Edge → β) (k : β) :
    ((rankBlocks C y).filter fun b => ∀ q ∈ b, f q = k).card =
      (C.candidates (e.filter fun q => f q = k) v y).card := by
  rw [rankBlocks, card_filter_image (separated_rankBlocks C hg hy).1]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro z hz
  have hzv := C.inside y hy hz
  rw [rankBlock, all_edgeBlock]
  constructor
  · rintro ⟨hyz, hxz⟩
    exact ⟨hzv, Finset.mem_filter.mpr ⟨C.nbr y hy z hz, hyz⟩,
      fun hs => Finset.mem_filter.mpr ⟨(C.seed z hzv).mp hs, hxz hs⟩⟩
  · rintro ⟨_, hyz, hxz⟩
    exact ⟨(Finset.mem_filter.mp hyz).2, fun hs => (Finset.mem_filter.mp (hxz hs)).2⟩

end RankBlocks

private theorem card_pairs_le {α : Type*} {v : Finset α} {w : ℕ} (hw : v.card ≤ w) :
    (Finset.univ : Finset (v × v)).card ≤ w^2 := by
  simpa [pow_two] using Nat.mul_le_mul hw hw

/-- The zero edge color omits an edge of every forbidden biclique and keeps
at least `m/(2*r²)` candidates per pair. The integer conclusion does not round. -/
theorem exists_thin_rank_hits {v : Nodes} {e : Edges} {w m r D T : ℕ}
    (C : ∀ x ∈ v, RankCert v e m D x) (hg : IsGraph v e) (hw : v.card ≤ w) (hr : 1 ≤ r)
    (hbudget : (w : ℝ)^2 * Real.exp (-(m : ℝ) / (10 * (r : ℝ)^2)) +
      (w : ℝ)^(2*T) * ((r : ℝ)⁻¹)^(T^2) < 1) :
    ∃ R ⊆ e, NoBiclique v R T ∧
      ∀ x (hx : x ∈ v) y, y ∈ v → m ≤ 2*r^2 * ((C x hx).candidates R v y).card := by
  classical
  let : NeZero r := ⟨by omega⟩
  let I := (Finset.univ : Finset (v × v))
  let B (i : v × v) := rankBlocks (C i.1 i.1.property) i.2
  let F := (bicliqueFamily v T).filter fun S => S ⊆ e
  have hmin (i : v × v) : m ≤ (B i).card :=
    ((C i.1 i.1.property).enough i.2 i.2.property).trans_eq
      (card_rankBlocks _ hg i.2.property).symm
  have hFcard : F.card ≤ w^(2*T) := (Finset.card_filter_le ..).trans
    ((card_bicliqueFamily_le v T).trans (Nat.pow_le_pow_left hw _))
  have hFsum : (∑ S ∈ F, (r : ℝ)⁻¹ ^ S.card) ≤ (w : ℝ)^(2*T) * ((r : ℝ)⁻¹)^(T^2) := calc
    _ = ∑ _S ∈ F, (r : ℝ)⁻¹ ^ (T^2) := Finset.sum_congr rfl fun S hS => by
      rw [card_of_mem_bicliqueFamily (Finset.mem_filter.mp hS).1]
    _ = (F.card : ℝ) * ((r : ℝ)⁻¹)^(T^2) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hFcard) (by positivity)
  have hI : (I.card : ℝ) ≤ (w : ℝ)^2 := by exact_mod_cast card_pairs_le hw
  obtain ⟨f, hits, miss⟩ := select_indexed e (r := r) I B (fun _ => 0) F (L := m)
    (fun i _ => by exact_mod_cast hmin i) (fun i _ _ hb => rankBlocks_spec _ i.2.property hb)
    (fun i _ => (separated_rankBlocks _ hg i.2.property).2) (fun _ hS => (Finset.mem_filter.mp hS).2)
    ((add_le_add (mul_le_mul_of_nonneg_right hI (Real.exp_nonneg _)) hFsum).trans_lt hbudget)
  let R := e.filter fun q => f q = 0
  have hRe : R ⊆ e := Finset.filter_subset ..
  refine ⟨R, hRe, noBiclique_iff_forall_missing.mpr ?_, ?_⟩
  · intro S hS
    by_cases hSe : S ⊆ e
    · obtain ⟨q, hq, hnonzero⟩ := miss S (Finset.mem_filter.mpr ⟨hS, hSe⟩)
      exact ⟨q, hq, fun hR => hnonzero (Finset.mem_filter.mp hR).2⟩
    · obtain ⟨q, hq, hqe⟩ := Finset.not_subset.mp hSe
      exact ⟨q, hq, fun hR => hqe (hRe hR)⟩
  · intro x hx y hy
    let i : v × v := (⟨x, hx⟩, ⟨y, hy⟩)
    have hi := (hmin i).trans (hits i (Finset.mem_univ i))
    change m ≤ 2*r^2 * ((rankBlocks (C x hx) y).filter fun b => ∀ q ∈ b, f q = 0).card at hi
    rwa [card_rankBlock_hits _ hg hy] at hi

/-- Balance an indexed collection of vertex sets in all three colors by taking
singleton blocks. The lower bound `L` may be fractional. -/
theorem balance_sets {α ι : Type*} [DecidableEq α] (s : Finset α) (I : Finset ι)
    (A : ι → Finset α) {L : ℝ} (hsub : ∀ i ∈ I, A i ⊆ s) (hmin : ∀ i ∈ I, L ≤ ((A i).card : ℝ))
    (hbudget : 3 * (I.card : ℝ) * Real.exp (-L / 90) < 1) :
    ∃ f : α → Fin 3, ∀ i ∈ I, ∀ c : Fin 3, (A i).card ≤ 18 * ((A i).filter fun z => f z = c).card := by
  classical
  let J := I ×ˢ (Finset.univ : Finset (Fin 3))
  let B (j : ι × Fin 3) := (A j.1).image fun z => ({z} : Finset α)
  have hB (j : ι × Fin 3) : (B j).card = (A j.1).card :=
    Finset.card_image_of_injective _ Finset.singleton_injective
  have hJ : (J.card : ℝ) = 3 * (I.card : ℝ) := by simp [J, mul_comm]
  obtain ⟨f, hits, _⟩ := select_indexed s J B Prod.snd ∅ (L := L) (by
    intro j hj
    rw [hB]
    exact hmin j.1 (Finset.mem_product.mp hj).1) (by
    intro j hj b hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨Finset.singleton_subset_iff.mpr (hsub _ (Finset.mem_product.mp hj).1 hz), by simp⟩) (by
    intro j _
    apply Finset.pairwiseDisjoint_range_singleton.subset
    intro b hb
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨z, rfl⟩) (by simp) (by
    simpa only [hJ, Finset.sum_empty, add_zero, show 10 * ((3 : ℕ) : ℝ)^2 = 90 by norm_num] using hbudget)
  refine ⟨f, ?_⟩
  intro i hi c
  have h := hits (i, c) (Finset.mk_mem_product hi (Finset.mem_univ _))
  rw [hB] at h
  change (A i).card ≤ 18 * (((A i).image fun z => ({z} : Finset α)).filter fun b =>
    ∀ z ∈ b, f z = c).card at h
  rw [card_filter_image Finset.singleton_injective.injOn] at h
  simpa using h

/-- Restricting already-valid candidates only changes the allowable vertex set. -/
theorem filter_candidates {v : Nodes} {e : Edges} {m D x : ℕ} (C : RankCert v e m D x)
    (R : Edges) (a : Nodes) (y : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (C.candidates R a y).filter P = C.candidates R (a.filter P) y := by
  ext z
  simp only [RankCert.candidates, Finset.mem_filter]
  tauto

end ThinSelector

open ThinSelector in
/-- Under the two selector budgets, retain a biclique-free edge set that routes
through each of three vertex colors even after adversarial vertex and edge deletions. -/
theorem exists_thin_routes (v : Nodes) (e : Edges) {w h m r T t : ℕ}
    (hg : IsGraph v e) (hn : 2 ≤ v.card) (hw : v.card ≤ w) (hexp : Expand v e h)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hh : 4 ≤ h) (hgrow : 8 * (m+1) * w ≤ h^2) (_hT : 2 ≤ T)
    (ht : 108 * r^2 * t < m)
    (hedge : (w : ℝ)^2 * Real.exp (-(m : ℝ) / (10 * (r : ℝ)^2)) +
      (w : ℝ)^(2*T) * ((r : ℝ)⁻¹)^(T^2) < 1)
    (hcolor : 3 * (w : ℝ)^2 * Real.exp (-(m : ℝ) / (180 * (r : ℝ)^2)) < 1) :
    ∃ R ⊆ e, NoBiclique v R T ∧ ∃ color : ℕ → Fin 3,
      ∀ c, Routes v R (v.filter fun z => color z = c) t (w/(m+1)+6) := by
  classical
  let C (x : ℕ) (hx : x ∈ v) : RankCert v e m (w/(m+1)+4) x :=
    (rankCert_of_expand hh hm hw hn hg hexp (by simpa [pow_two] using hgrow) hx).some
  obtain ⟨R, hRe, hno, hthin⟩ := exists_thin_rank_hits C hg hw hr hedge
  let I := (Finset.univ : Finset (v × v))
  let A (i : v × v) := (C i.1 i.1.property).candidates R v i.2
  let L : ℝ := (m : ℝ) / (2 * (r : ℝ)^2)
  have hrR : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hmin (i : v × v) : L ≤ ((A i).card : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (r : ℝ)^2)).mpr
    rw [mul_comm ((A i).card : ℝ)]
    exact_mod_cast hthin i.1 i.1.property i.2 i.2.property
  have harg : -L / 90 = -(m : ℝ) / (180 * (r : ℝ)^2) := by
    dsimp only [L]
    rw [← neg_div, div_div, show 2 * (r : ℝ)^2 * 90 = 180 * (r : ℝ)^2 by ring]
  have hI : (I.card : ℝ) ≤ (w : ℝ)^2 := by exact_mod_cast card_pairs_le hw
  obtain ⟨color, hits⟩ := balance_sets v I A (L := L) (fun _ _ _ hz => (Finset.mem_filter.mp hz).2.1)
    (fun i _ => hmin i) (by
      rw [harg]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI (by norm_num))
        (Real.exp_nonneg _)).trans_lt hcolor)
  refine ⟨R, hRe, hno, color, ?_⟩
  intro c
  apply routes_of_rank_hits C
  intro x hx y hy _
  let i : v × v := (⟨x, hx⟩, ⟨y, hy⟩)
  have hcol := hits i (Finset.mem_univ i) c
  change ((C x hx).candidates R v y).card ≤
    18 * (((C x hx).candidates R v y).filter fun z => color z = c).card at hcol
  rw [filter_candidates] at hcol
  apply lt_of_not_ge
  intro hbad
  apply ht.not_ge
  calc
    m ≤ 2*r^2 * (18 * (3*t)) := (hthin x hx y hy).trans
      (Nat.mul_le_mul_left _ (hcol.trans (Nat.mul_le_mul_left _ hbad)))
    _ = _ := by ring

end E184
