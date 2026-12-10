import FormalConjecturesUtil
import Submission.Lower107
import Submission.Upper107

/-!
# Erdős Problem 107

*References:*
- [erdosproblems.com/107](https://www.erdosproblems.com/107)
- [Wikipedia](https://en.wikipedia.org/wiki/Happy_ending_problem)
-/

open Filter
open EuclideanGeometry

namespace Erdos107

/-- The set of $N$ such that any $N$ points in the plane, no three on a line,
contain a convex $n$-gon. -/
def cardSet (n : ℕ) := { N | ∀ (pts : Finset ℝ²), pts.card = N → NonTrilinear (pts : Set ℝ²) →
  HasConvexNGon n pts }

/-- The function $f(n)$ specified in `erdos_107`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf (cardSet n)

/-- The sharp known lower bound and the binomial cups-and-caps upper bound. -/
theorem bounds_107 (k : ℕ) : 2^k+1 ≤ f (k+2) ∧ f (k+2) ≤ (k+k).choose k + 1 := by
  classical
  have hmem : (k+k).choose k + 1 ∈ cardSet (k+2) := by
    intro P hP hp
    exact Upper.binomial _ _ (by omega) hp
  refine ⟨le_csInf ⟨_,hmem⟩ ?_, Nat.sInf_le hmem⟩
  intro M hM
  by_contra! hlt
  obtain ⟨P,hP,hg,hbad⟩ := Lower.configuration k M (by omega)
  exact hbad (hM P hP hg)

/-- Refining the cups-and-caps estimate by projecting from a hull vertex. -/
theorem anchor_bound_107 (k : ℕ) : f (k+3) ≤ (k+(k+1)).choose k + 2 := by
  apply Nat.sInf_le
  intro P hP hp
  exact Upper.binomial_anchor _ _ (by omega) hp

theorem erdos_107_three : f 3 = 3 := by
  exact le_antisymm (by simpa using anchor_bound_107 0) (by simpa using (bounds_107 1).1)

theorem erdos_107_four : f 4 = 5 := by
  exact le_antisymm (by simpa [Nat.choose] using anchor_bound_107 1)
    (by simpa using (bounds_107 2).1)

theorem erdos_107_five : f 5 = 9 := by
  have h : 9 ∈ cardSet 5 := fun P hP hg => Upper.nine P hP hg
  exact le_antisymm (Nat.sInf_le h) (by simpa using (bounds_107 3).1)

/-- The threshold property is monotone in the number of available points. -/
theorem cardSet_up {n N M : ℕ} (h : N ∈ cardSet n) (hNM : N ≤ M) : M ∈ cardSet n := by
  classical
  intro P hP hg
  obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq (s:=P) (n:=N) (hP ▸ hNM)
  obtain ⟨V,hV,hVS,hc⟩ := h S hs (Set.Triplewise.mono (show (S:Set ℝ²) ⊆ P from hS) hg)
  exact ⟨V,hV,hVS.trans hS,hc⟩

private theorem attained (k : ℕ) : f (k+2) ∈ cardSet (k+2) :=
  Nat.sInf_mem ⟨(k+k).choose k + 1, fun P h hg => Upper.binomial _ P (by omega) hg⟩

/-- A saturated counterexample: arbitrary one-point general-position extensions expose a
polygon using the new point. The second field is inherited from the truth of the sharp bound
at the preceding rank, not merely from maximality at the current rank. -/
structure Critical (k : ℕ) (P : Finset ℝ²) : Prop where
  gp : NonTrilinear (P : Set ℝ²)
  exceeds : 2^(k+1) < P.card
  avoids : ¬ HasConvexNGon (k+3) P
  half_forces : ∀ S ⊆ P, P.card ≤ 2*S.card → HasConvexNGon (k+2) S
  insertion : ∀ q ∉ P, NonTrilinear (insert q (P : Set ℝ²)) →
    ∃ S ⊆ P, S.card = k+2 ∧ ConvexIndep (insert q (S : Set ℝ²))

/-- The negation needs only be searched for among saturated obstructions to dropping the
rank by removing half the points. No use is made of either target declaration. -/
theorem neg_iff_critical : (¬ ∀ n ≥ 3, f n = 2^(n-2)+1) ↔
    ∃ k ≥ 3, ∃ P : Finset ℝ², P.card + 1 = f (k+3) ∧ Critical k P := by
  classical
  constructor
  · intro h
    push Not at h
    let n := Nat.find h
    have hmin : 3 ≤ n ∧ f n ≠ 2^(n-2)+1 := Nat.find_spec h
    have hsmall : ∀ m < n, 3 ≤ m → f m = 2^(m-2)+1 := by
      intro m hmn hm; by_contra e; exact Nat.find_min h hmn ⟨hm,e⟩
    have h6 : 6 ≤ n := by
      by_contra! hl
      have eq : n=3 ∨ n=4 ∨ n=5 := by omega
      rcases eq with eq|eq|eq
      · exact hmin.2 (by norm_num [eq,erdos_107_three])
      · exact hmin.2 (by norm_num [eq,erdos_107_four])
      · exact hmin.2 (by norm_num [eq,erdos_107_five])
    let k := n-3
    have eq : n = k+3 := by dsimp [k]; omega
    have hl := (bounds_107 (k+1)).1
    have ht : 2^(k+1)+1 < f (k+3) := by
      apply lt_of_le_of_ne hl
      intro e; apply hmin.2
      simpa only [eq,show k+3-2=k+1 by omega] using e.symm
    have hfpos : 0 < f (k+3) := Nat.zero_lt_of_lt ht
    have hn : f (k+3)-1 ∉ cardSet (k+3) := by
      intro hm; have hl : f (k+3) ≤ f (k+3)-1 := Nat.sInf_le hm; omega
    unfold cardSet at hn
    simp only [Set.mem_ofPred_eq] at hn
    push Not at hn
    obtain ⟨P,hP,hg,hbad⟩ := hn
    have hprev : f (k+2) = 2^k+1 := by simpa using hsmall (k+2) (by omega) (by omega)
    have hF := attained (k+1)
    change f (k+3) ∈ cardSet (k+3) at hF
    refine ⟨k,by omega,P,by omega,hg,by omega,hbad,?_,?_⟩
    · intro S hS hs
      apply cardSet_up (attained k) (M:=S.card) _ S rfl
        (Set.Triplewise.mono (show (S:Set ℝ²) ⊆ P from hS) hg)
      rw [hprev]; rw [pow_succ] at ht; omega
    · intro q hq hpq
      obtain ⟨W,hw,hwP,hc⟩ := hF (insert q P) (by simp [hq,hP]; omega)
        (by simpa using hpq)
      have hqW : q ∈ W := by
        by_contra en
        apply hbad; refine ⟨W,hw,?_,hc⟩
        intro x hx
        exact (Finset.mem_insert.mp (hwP hx)).resolve_left (fun e => en (e ▸ hx))
      refine ⟨W.erase q,?_,by rw [Finset.card_erase_of_mem hqW,hw]; omega,?_⟩
      · intro x hx; exact (Finset.mem_insert.mp (hwP (Finset.mem_of_mem_erase hx))).resolve_left
          (Finset.ne_of_mem_erase hx)
      · simpa only [← Finset.coe_insert,Finset.insert_erase hqW] using hc
  · rintro ⟨k,_,P,hP,hc⟩ h
    have h' := h (k+3) (by omega)
    have h'' : f (k+3)=2^(k+1)+1 := by simpa only [show k+3-2=k+1 by omega] using h'
    have := hc.exceeds; omega

/-- Any blocked region consisting of at most half of a critical configuration misses an
entire maximum polygon. In particular no small set of vertices hits them all. -/
theorem Critical.misses_transversal {k : ℕ} {P : Finset ℝ²} (h : Critical k P)
    (T : Finset ℝ²) (ht : 2*T.card ≤ P.card) :
    ∃ S ⊆ P, S.card = k+2 ∧ Disjoint S T ∧ ConvexIndep (S : Set ℝ²) := by
  classical
  have hcard := Finset.card_sdiff_add_card_inter P T
  have hle : (P ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
  obtain ⟨S,hS,hs,hc⟩ := h.half_forces (P \ T) Finset.sdiff_subset (by omega)
  have hs' : S ⊆ P \ T := hs
  refine ⟨S, hs'.trans Finset.sdiff_subset,hS,Finset.disjoint_left.mpr ?_,hc⟩
  exact fun x hx => (Finset.mem_sdiff.mp (hs' hx)).2

/-- A quantitative supply of vertex-disjoint maximum polygons is necessary for failure. -/
theorem Critical.packs {k : ℕ} {P : Finset ℝ²} (h : Critical k P) (r : ℕ)
    (hr : 2*((r-1)*(k+2)) ≤ P.card) :
    ∃ A : Finset (Finset ℝ²), A.card = r ∧ (∀ S ∈ A, S ⊆ P ∧ S.card = k+2 ∧
      ConvexIndep (S : Set ℝ²)) ∧ (∀ S ∈ A, ∀ T ∈ A, S ≠ T → Disjoint S T) := by
  classical
  induction r with
  | zero => exact ⟨∅,rfl,by simp,by simp⟩
  | succ r ih =>
    rw [Nat.succ_sub_one] at hr
    obtain ⟨A,hA,good,pw⟩ := ih ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans hr)
    let U := A.biUnion id
    have hu : U.card ≤ r*(k+2) := calc
      U.card ≤ ∑ S ∈ A,S.card := Finset.card_biUnion_le
      _ = ∑ _S ∈ A,(k+2) := Finset.sum_congr rfl fun S hS => (good S hS).2.1
      _ = r*(k+2) := by simp [hA]
    obtain ⟨S,hSP,hSc,hST,hc⟩ := h.misses_transversal U ((Nat.mul_le_mul_left 2 hu).trans hr)
    have sep : ∀ T ∈ A, Disjoint S T := fun T hT => hST.mono_right
      (fun x hx => Finset.mem_biUnion.mpr ⟨T,hT,hx⟩)
    have hS : S ∉ A := by
      intro hs
      have hz : S = ∅ := disjoint_self.mp (sep _ hs)
      simp [hz] at hSc
    refine ⟨insert S A,by simp [hS,hA],?_,?_⟩
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl|hT
      · exact ⟨hSP,hSc,hc⟩
      · exact good T hT
    · intro V hV W hW ne
      by_cases vS : V = S
      · subst V; exact sep W ((Finset.mem_insert.mp hW).resolve_left ne.symm)
      have vA := (Finset.mem_insert.mp hV).resolve_left vS
      rcases Finset.mem_insert.mp hW with eqw | wA
      · subst W; exact (sep V vA).symm
      · exact pw V vA W wA ne

/-- Sufficient induction principle for the sharp bound: it is enough to show the half-drop
property only for configurations of *largest* avoiding cardinality. -/
theorem sharp_of_saturated_half
    (h : ∀ k ≥ 3, ∀ P : Finset ℝ², P.card + 1 = f (k+3) → NonTrilinear (P : Set ℝ²) →
      ¬ HasConvexNGon (k+3) P → ∃ S ⊆ P, P.card ≤ 2*S.card ∧ ¬ HasConvexNGon (k+2) S) :
    ∀ n ≥ 3, f n = 2^(n-2)+1 := by
  by_contra hn
  obtain ⟨k,hk,P,hP,hc⟩ := neg_iff_critical.mp hn
  obtain ⟨S,hS,hcard,hs⟩ := h k hk P hP hc.gp hc.avoids
  exact hs (hc.half_forces S hS hcard)

/--
Let $f(n)$ be minimal such that any $f(n)$ points in $ℝ^2$, no three on a line,
contain $n$ points which form the vertices of a convex $n$-gon.
Prove that $f(n) = 2^{n-2} + 1$.
-/
theorem erdos_107 : ∀ n ≥ 3, f n = 2^(n - 2) + 1 := by
  sorry

namespace variants

end Erdos107.variants

theorem Erdos107.erdos_107.disproof : ¬ (type_of% @Erdos107.erdos_107) := sorry
