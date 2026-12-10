import Submission.D25.Defect25
import Submission.D25.Mask25

/-! A localized square-mesh Stokes obstruction for upper semicontinuous finite graphs. -/

noncomputable section

namespace Defect25

open Set Filter Metric SimpleGraph FC25 GS25
open scoped Topology BigOperators

variable {X W : Type*} [MetricSpace X] [CompactSpace X] [Fintype W]

private theorem small_chart {G : X → SimpleGraph W}
    (hG : ∀ a b, IsClosed {x | (G x).Adj a b})
    {J : Type*} [Finite J] (f : J → C(X, ℝ)) :
    ∃ d > 0, ∃ t : X → X, ∀ x y : X, Dist.dist y x < d →
      G y ≤ G (t x) ∧ ∀ k, |f k y - f k (t x)| < 1/8 := by
  classical
  let U (x : X) : Set X := {y | G y ≤ G x ∧ ∀ k, |f k y - f k x| < 1/8}
  have hU (x : X) : U x ∈ 𝓝 x := by
    have h₁ : ∀ᶠ y in 𝓝 x, ∀ a b, (G y).Adj a b → (G x).Adj a b := by
      apply Filter.eventually_all.mpr
      intro a
      apply Filter.eventually_all.mpr
      intro b
      by_cases h : (G x).Adj a b
      · exact .of_forall fun _ _ ↦ h
      · filter_upwards [(hG a b).isOpen_compl.mem_nhds h] with z hz hz'
        exact (hz hz').elim
    have h₂ : ∀ᶠ y in 𝓝 x, ∀ k, |f k y - f k x| < 1/8 := by
      apply Filter.eventually_all.mpr
      intro k
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp ((f k).continuous.continuousAt (x:=x)) (1/8) (by norm_num)
    filter_upwards [h₁, h₂] with y h₁ h₂ using ⟨le_iff_adj.mpr h₁, h₂⟩
  obtain ⟨d, hd, hd'⟩ := lebesgue_number_lemma_of_metric (s := Set.univ) (c := fun x => interior (U x))
    isCompact_univ (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩)
  choose t ht using fun x => hd' x (Set.mem_univ x)
  exact ⟨d, hd, t, fun x y h => show y ∈ U (t x) from interior_subset (ht x h)⟩

omit [CompactSpace X] in
private theorem zero_of_mask {G : X → SimpleGraph W} {B : Set X} {r : ℝ} (m : Mesh G B r)
    (f : X → ℝ) {a b : W}
    (hmod : ∀ x y : X, Dist.dist y x < 2*r → |f y - f x| < 1/3)
    (hb : ∀ x ∈ B, f x = 0) (he : ∀ x, (G x).Adj a b → f x = 0 ∨ f x = 1) :
    (∑ i ∈ Finset.range m.n, ∑ j ∈ Finset.range m.n,
       if (1/2 : ℝ) < f (m.loc i j) then (curl m.H m.V i j) a b else 0) = 0 := by
  classical
  let test (i j : ℕ) := (1/2 : ℝ) < f (m.loc i j)
  have same {z x : X} (hz : (G z).Adj a b) (h : Dist.dist z x < 2*r) :
      (1/2 : ℝ) < f x ↔ f z = 1 := by
    have hh := abs_lt.mp (hmod x z h)
    rcases he z hz with hval | hval <;> rw [hval] at hh ⊢ <;> constructor <;> intro <;> linarith
  have zeroB {z x : X} (hx : x ∈ B) (hz : (G z).Adj a b) (h : Dist.dist z x < 2*r) : f z ≠ 1 := by
    intro eq
    have hh := (same hz h).mpr eq
    rw [hb _ hx] at hh
    linarith
  change (∑ i ∈ Finset.range m.n, ∑ j ∈ Finset.range m.n,
    if test i j then curl (fun i j => m.H i j a b) (fun i j => m.V i j a b) i j else 0) = _
  apply compact_mask_stokes m.n test
  · intro i hi j hj hc
    by_contra hn
    obtain ⟨z, hz, hd⟩ := m.edgeH i hi j hj a b hn
    have hr := lt_of_le_of_lt dist_nonneg hd
    have hd' : Dist.dist z (m.loc i j) < 2*r := by linarith
    have hHere : test i j ↔ f z = 1 := same hz hd'
    apply hc
    by_cases h0 : j = 0
    · subst j
      have := zeroB (m.perimH i hi.le).1 hz hd'
      simp [selected, hHere, this]
    · have hj' : j-1 < m.n := by omega
      have hV := m.nearV i hi.le (j-1) hj'
      rw [show j-1+1 = j by omega, _root_.dist_comm] at hV
      have hPrev : test i (j-1) ↔ f z = 1 :=
        same hz <| (_root_.dist_triangle z _ _).trans_lt (add_lt_add hd hV) |>.trans_le (by linarith)
      by_cases hn' : j = m.n
      · subst j
        have := zeroB (m.perimH i hi.le).2 hz hd'
        simp [selected, hPrev, this]
      · simp [selected, hi, show j < m.n by omega, show 0 < j by omega, hj', hHere, hPrev]
  · intro i hi j hj hc
    by_contra hn
    obtain ⟨z, hz, hd⟩ := m.edgeV i hi j hj a b hn
    have hr := lt_of_le_of_lt dist_nonneg hd
    have hd' : Dist.dist z (m.loc i j) < 2*r := by linarith
    have hHere : test i j ↔ f z = 1 := same hz hd'
    apply hc
    by_cases h0 : i = 0
    · subst i
      have := zeroB (m.perimV j hj.le).1 hz hd'
      simp [selected, hHere, this]
    · have hi' : i-1 < m.n := by omega
      have hH := m.nearH (i-1) hi' j hj.le
      rw [show i-1+1 = i by omega, _root_.dist_comm] at hH
      have hPrev : test (i-1) j ↔ f z = 1 :=
        same hz <| (_root_.dist_triangle z _ _).trans_lt (add_lt_add hd hH) |>.trans_le (by linarith)
      by_cases hn' : i = m.n
      · subst i
        have := zeroB (m.perimV j hj.le).2 hz hd'
        simp [selected, hPrev, this]
      · simp [selected, hj, show i < m.n by omega, show 0 < i by omega, hi', hHere, hPrev]

/-- Circulations on a finite vertex set. -/
private def cycles (W : Type*) [Fintype W] : AddSubgroup (Current W) where
  carrier := {c | Antisymmetric c ∧ ∀ a, divergence c a = 0}
  zero_mem' := ⟨by intro i j; simp, by simp [divergence]⟩
  add_mem' := by
    rintro a b ⟨ha, da⟩ ⟨hb, db⟩
    exact ⟨fun i j => by simpa [add_comm] using congrArg₂ (·+·) (ha i j) (hb i j),
      fun i => by
        change (∑ j, (a i j + b i j)) = 0
        rw [Finset.sum_add_distrib]; change divergence a i + divergence b i = 0
        rw [da, db, zero_add]⟩
  neg_mem' := by
    rintro a ⟨ha, da⟩
    exact ⟨fun i j => by simpa using congrArg Neg.neg (ha i j),
      fun i => by simp [divergence] at da ⊢; exact da _⟩

/-- Compact localization of square circulations. `A p` records the edge supports
with nontrivial components at the exceptional point `p`. There is no fineness
assumption on those components; all other edge currents can be cut off by a
separate continuous mask. -/
theorem not_fine_meshes {G : X → SimpleGraph W} {B : Set X} (S : Finset X)
    (hB : IsClosed B) (hBS : Disjoint B (S : Set X))
    (hG : ∀ a b, IsClosed {x | (G x).Adj a b})
    (hreg : ∀ x ∉ S, (G x).IsAcyclic) (A : S → SimpleGraph W)
    (ha : ∀ p, (A p).IsAcyclic)
    (hc : ∀ (p : S) a b, ¬(A p).Adj a b →
      connectedComponentIn {x | (G x).Adj a b} (p : X) ⊆ {(p : X)})
    (hmesh : ∀ r > 0, Nonempty (Mesh G B r)) : False := by
  classical
  obtain ⟨f, hf⟩ := Mask25.exists_blocker_assignment A hB hBS hG hc
  obtain ⟨d, hd, t, ht⟩ := small_chart hG (fun k : S × W × W => f k.1 k.2.1 k.2.2)
  let r := d / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have hrd : 2*r < d := by dsimp [r]; linarith
  obtain ⟨m⟩ := hmesh r hr
  let c := curl m.H m.V
  let tag i j := t (m.loc i j)
  have hnear (i j : ℕ) {x} (h : Dist.dist x (m.loc i j) < 2*r) : G x ≤ G (tag i j) :=
    (ht _ _ (h.trans hrd)).1
  have support (i j : ℕ) (hi : i < m.n) (hj : j < m.n) :
      Supported (G (tag i j)) (c i j) := by
    intro a b h
    have hn ⦃z⦄ (hz : (G z).Adj a b) (hz' : Dist.dist z (m.loc i j) < 2*r) : False := h (hnear i j hz' hz)
    have b₀ : m.H i j a b = 0 := by
      by_contra h₀; obtain ⟨z, hz, hd⟩ := m.edgeH _ hi _ hj.le _ _ h₀
      exact hn hz (by linarith)
    have b₁ : m.V (i+1) j a b = 0 := by
      by_contra h₀; obtain ⟨z, hz, hd⟩ := m.edgeV _ hi _ hj _ _ h₀
      have he := m.nearH _ hi _ hj.le
      rw [_root_.dist_comm] at he
      exact hn hz <| ((_root_.dist_triangle ..).trans_lt <| add_lt_add hd he).trans_le (by linarith)
    have b₂ : m.H i (j+1) a b = 0 := by
      by_contra h₀; obtain ⟨z, hz, hd⟩ := m.edgeH _ hi _ hj _ _ h₀
      have he := m.nearV _ hi.le _ hj
      rw [_root_.dist_comm] at he
      exact hn hz <| ((_root_.dist_triangle ..).trans_lt <| add_lt_add hd he).trans_le (by linarith)
    have b₃ : m.V i j a b = 0 := by
      by_contra h₀; obtain ⟨z, hz, hd⟩ := m.edgeV _ hi.le _ hj _ _ h₀
      exact hn hz (by linarith)
    change _ + _ - _ - _ = (0:ℤ)
    rw [b₀, b₁, b₂, b₃]; ring
  have htag {i j : ℕ} (hi : i < m.n) (hj : j < m.n) (hn : c i j ≠ 0) : tag i j ∈ S := by
    by_contra h
    exact hn (current_eq_zero_of_isAcyclic (hreg _ h) (m.skew _ hi _ hj) (support _ _ hi hj) (m.closed _ hi _ hj))
  let Z (p : S) : Current W := ∑ i ∈ Finset.range m.n, ∑ j ∈ Finset.range m.n,
    if tag i j = ↑p then c i j else 0
  have hZ (p : S) : Z p = 0 := by
    have hz' : Z p ∈ cycles W := by
      apply AddSubgroup.sum_mem
      intro i hi; apply AddSubgroup.sum_mem
      intro j hj; split_ifs
      · exact ⟨m.skew _ (Finset.mem_range.mp hi) _ (Finset.mem_range.mp hj),
          m.closed _ (Finset.mem_range.mp hi) _ (Finset.mem_range.mp hj)⟩
      · exact (cycles W).zero_mem
    apply current_eq_zero_of_isAcyclic (ha p) hz'.1 _ hz'.2
    intro a b hab
    obtain ⟨hp, hq, hb, hbin⟩ := (hf p a b).1 hab
    let g := f p a b
    have hcmod (x y : X) (hh : Dist.dist y x < d) : |g y - g (t x)| < 1/8 := (ht x y hh).2 (p,a,b)
    have hcmod' (x y : X) (hh : Dist.dist y x < 2*r) : |g y - g x| < 1/3 := by
      have h₁ := abs_lt.mp (hcmod x y (hh.trans hrd))
      have h₂ := abs_lt.mp (hcmod x x (by simpa using hd))
      apply abs_lt.mpr; constructor <;> linarith
    have hval := zero_of_mask m g hcmod' hb hbin
    rw [← hval]
    simp only [Z, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi; apply Finset.sum_congr rfl
    intro j hj
    by_cases h : c i j = 0
    · change (if tag i j = _ then c i j else 0) a b = if _ then c i j a b else 0
      simp [h]
    have hs := htag (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
    have hh := abs_lt.mp (hcmod (m.loc i j) (m.loc i j) (by simpa using hd))
    have hequiv : 1/2 < g (m.loc i j) ↔ tag i j = (p:X) := by
      change -(1/8 : ℝ) < g (m.loc i j) - g (tag i j) ∧ _ at hh
      by_cases heq : tag i j = (p:X)
      · rw [heq] at hh
        change g (p:X) = 1 at hp
        rw [hp] at hh
        exact ⟨fun _ => heq, fun _ => by linarith [hh.1]⟩
      · have hzero : g (tag i j) = 0 := hq _ hs heq
        rw [hzero] at hh
        exact ⟨fun h => by linarith [hh.2], fun h => (heq h).elim⟩
    change (if tag i j = _ then c i j else 0) a b = if (1/2:ℝ) < g (m.loc i j) then c i j a b else 0
    by_cases h : tag i j = (p:X)
    · rw [if_pos h, if_pos (hequiv.mpr h)]
    · rw [if_neg h, if_neg (mt hequiv.mp h)]; rfl
  have htotal : ∑ p : S, Z p = boundary m.n m.H m.V := by
    rw [← square_stokes]
    change (∑ p : S, ∑ i ∈ _, ∑ j ∈ _, _) = ∑ i ∈ _, ∑ j ∈ _, c i j
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi; rw [Finset.sum_comm]; apply Finset.sum_congr rfl
    intro j hj; by_cases h : c i j = 0
    · simp [h]
    have hp := htag (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
    let p : S := ⟨tag i j, hp⟩
    simp_rw [show ∀ p' : S, (tag i j = (p':X)) ↔ p = p' by intro pp; change (↑p : X) = ↑pp ↔ p = pp; exact Subtype.ext_iff.symm]
    simp
  exact m.outgoing (htotal.symm.trans (by simp [hZ]))

end Defect25

#print axioms Defect25.not_fine_meshes
