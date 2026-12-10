import Submission.HeavyPair29
import Submission.HeavyBudgets29
import Submission.HeavyPathSuffix30
import Submission.TailFan28

/-!
# Two distinct seeds for a reservoir star and a residual tail fan

The first seed supplies a star whose leaves are heavy endpoints.  The second,
distinct seed supplies a tail fan avoiding the entire first star, including
its anchor.  Removing both seeds leaves the prescribed heavy reservoir.
The fan extraction includes remainder zero, where its tails are constant.
-/

namespace Erdos571.TwoSeedConfiguration25

open Finset Function

variable {V : Type*} [DecidableEq V]

/-- Geometry consumed by the heavy-chain lifting: a retained reservoir, an
endpoint star, and a disjoint indexed tail fan, all away from the old anchor. -/
structure Configuration
    (G : SimpleGraph V) (A B : Finset V) (v : V) (S q p r : ℕ) where
  pool : Finset V
  pool_card : pool.card = S
  pool_subset : pool ⊆ A
  starRoot : V
  starLeaves : Fin S ↪ V
  star_adj : ∀ i, G.Adj starRoot (starLeaves i)
  star_ends : ∀ i, starLeaves i ∈ B
  starRoot_not_mem : starRoot ∉ insert v pool
  starLeaves_not_mem : ∀ i, starLeaves i ∉ insert v pool
  fanRoot : V
  fan : TailFan28.TailFan G fanRoot q p r
  fan_ends : fan.EndsIn (B : Set V)
  fanRoot_not_mem : fanRoot ∉
    (insert v pool ∪ insert starRoot (Finset.univ.image starLeaves))
  fan_avoids : fan.Avoids
    ((insert v pool ∪ insert starRoot (Finset.univ.image starLeaves) : Finset V) : Set V)

namespace Configuration

variable {G : SimpleGraph V} {A B : Finset V} {v : V} {S q p r : ℕ}
    (K : Configuration G A B v S q p r)

/-- Every old heavy relation survives restriction to the retained reservoir. -/
lemma pool_packed {j M : ℕ}
    (h : ∀ a ∈ A, ∀ b ∈ B, HeavyPair29.PackedPair G j M a b) :
    ∀ a ∈ K.pool, ∀ b ∈ B, HeavyPair29.PackedPair G j M a b :=
  fun a ha b hb => h a (K.pool_subset ha) b hb

lemma pool_neighbors [Fintype V] [DecidableRel G.Adj]
    (h : A ⊆ G.neighborFinset v) : K.pool ⊆ G.neighborFinset v :=
  K.pool_subset.trans h

lemma starRoot_ne_v : K.starRoot ≠ v :=
  fun h => K.starRoot_not_mem (Finset.mem_insert.mpr (Or.inl h))

lemma starLeaves_ne_v (i : Fin S) : K.starLeaves i ≠ v :=
  fun h => K.starLeaves_not_mem i (Finset.mem_insert.mpr (Or.inl h))

lemma fanRoot_ne_v : K.fanRoot ≠ v := by
  intro heq
  apply K.fanRoot_not_mem
  exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl heq))

lemma anchors_ne : K.starRoot ≠ K.fanRoot := by
  intro heq
  apply K.fanRoot_not_mem
  exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl heq.symm))

lemma starLeaves_ne_fanRoot (i : Fin S) : K.starLeaves i ≠ K.fanRoot := by
  intro heq
  apply K.fanRoot_not_mem
  exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq⟩))

include K in
/-- The initial endpoint star certifies the required size of the original
endpoint reservoir, without a second density estimate. -/
lemma card_B_ge : S ≤ B.card := by
  have hsub : Finset.univ.image K.starLeaves ⊆ B := by
    intro b hb
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hb
    exact K.star_ends i
  have hcard := Finset.card_le_card hsub
  simpa only [Finset.card_image_of_injective _ K.starLeaves.injective,
    Finset.card_univ, Fintype.card_fin] using hcard

lemma star_disjoint :
    Disjoint (insert K.starRoot (Finset.univ.image K.starLeaves)) (insert v K.pool) := by
  apply Finset.disjoint_left.mpr
  intro w hw hbad
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact K.starRoot_not_mem hbad
  · obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hw
    exact K.starLeaves_not_mem i hbad

/-- Includes the fan anchor, all branch centres, and every tail vertex. -/
lemma fan_reserved_disjoint :
    Disjoint K.fan.reservedVertices
      (insert v K.pool ∪ insert K.starRoot (Finset.univ.image K.starLeaves)) := by
  apply Finset.disjoint_left.mpr
  exact K.fan.reservedVertices_avoids K.fan_avoids K.fanRoot_not_mem

end Configuration

/-- The canonical target-only coefficient also pays for the extra root-star
term in the unified (including remainder zero) tail-fan coefficient. -/
lemma fanCoefficient_le (p q ell S r : ℕ) (hr : r ≤ ell) :
    TailFan28.fanCoefficient q p r ≤
      HeavyParameters29.extractionCoefficient p q ell S := by
  have h₁ : q * p * (r + 1) ^ 2 ≤ q * p * (ell + 1) ^ 2 := by gcongr
  have h₂ : (r + 1) * (p - 1) * r ≤ (ell + 1) * p * ell := by
    gcongr
    omega
  unfold TailFan28.fanCoefficient HeavyParameters29.extractionCoefficient
  omega

/-- Convert the canonical endpoint-packing predicate directly into a large
simple suffix family.  Both endpoints and every internal vertex avoid `Z`.
Only surviving endpoints `B \ Z` are charged in the largeness hypothesis. -/
theorem exists_suffix_of_packed [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D j i M C : ℕ}
    (hdeg : ∀ w, G.degree w ≤ D) (hi : 1 ≤ i) (hij : i ≤ j)
    (B : Finset V) (x : V) (Z : Finset V) (hx : x ∉ Z)
    (hpacked : ∀ b ∈ B, HeavyPair29.PackedPair G j M x b)
    (hlarge : C * D ^ (j - 1) < (M - Z.card) * (B \ Z).card) :
    ∃ (u : V) (Q : Finset (Fin (i + 1) → V)),
      u ∉ Z ∧ C * D ^ (i - 1) < Q.card ∧
      (∀ s ∈ Q, s 0 = u) ∧
      (∀ s ∈ Q, PathCounting.IsWalk G s) ∧
      (∀ s ∈ Q, Injective s) ∧
      (∀ s ∈ Q, s (Fin.last i) ∈ B) ∧
      (∀ s ∈ Q, ∀ k, s k ∉ Z) := by
  classical
  have hlen : j - i + i = j := Nat.sub_add_cancel hij
  have hp : ∀ b ∈ B, HeavyPair29.PackedPair G (j - i + i) M x b := by
    simpa only [hlen] using hpacked
  have hchoose : ∀ b : V, ∃ P : Finset (Fin (j - i + i + 1) → V),
      b ∈ B \ Z →
        (∀ s ∈ P, GoodPaths24.IsPathSeq G s ∧ s 0 = x ∧
          s (Fin.last (j - i + i)) = b) ∧
        (P : Set (Fin (j - i + i + 1) → V)).PairwiseDisjoint
          PathPacking24.interior ∧ M ≤ P.card := by
    intro b
    by_cases hb : b ∈ B \ Z
    · obtain ⟨P, hP⟩ := hp b (Finset.mem_sdiff.mp hb).1
      exact ⟨P, fun _ => hP⟩
    · exact ⟨∅, fun hb' => (hb hb').elim⟩
  choose paths hpaths using hchoose
  have hBZ : Disjoint (B \ Z) Z := Finset.disjoint_left.mpr
    (fun _ hb hz => (Finset.mem_sdiff.mp hb).2 hz)
  obtain ⟨u, Q, hu, _hne, hQ, _hcount, hstart, hend, hadj, hinj, havoid, _hsource⟩ :=
    HeavyPathFamily30.exists_avoiding_suffix_family G hdeg hi (B \ Z) paths x Z hx hBZ
      (fun b hb => (hpaths b hb).2.2)
      (fun b hb s hs => ((hpaths b hb).1 s hs).2.1)
      (fun b hb s hs => ((hpaths b hb).1 s hs).2.2)
      (fun b hb s hs => ((hpaths b hb).1 s hs).1.2)
      (fun b hb s hs => ((hpaths b hb).1 s hs).1.1)
      (fun b hb s hs t ht hst => (hpaths b hb).2.1 hs ht hst)
      (by simpa only [hlen] using hlarge)
  exact ⟨u, Q, hu, hQ, hstart, hadj, hinj,
    fun s hs => (Finset.mem_sdiff.mp (hend s hs)).1,
    fun s hs => HeavyPathFamily30.disjoint_support_iff.mp (havoid s hs)⟩

/-- Extract the two forests from two distinct vertices of the original
neighbor reservoir.  The second extraction forbids both the first anchor and
all of its leaves.  This is valid for every `r < j`, including `r = 0`. -/
theorem exists_configuration
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D j M p q ell r : ℕ) (A B : Finset V) (v : V)
    (hdeg : ∀ w, G.degree w ≤ D)
    (hD : 1 ≤ D) (hj : 2 ≤ j) (hM : 0 < M)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hjell : j ≤ ell) (hr : r < j)
    (hA : A ⊆ G.neighborFinset v)
    (hcard : A.card = HeavyBudgets29.poolSize p q ell + 2)
    (hpacked : ∀ a ∈ A, ∀ b ∈ B, HeavyPair29.PackedPair G j M a b)
    (hlarge : ∀ Z : Finset V,
      Z.card ≤ 2 * HeavyBudgets29.poolSize p q ell + 4 →
      HeavyParameters29.extractionCoefficient p q ell
          (HeavyBudgets29.poolSize p q ell) * D ^ (j - 1) <
        (M - Z.card) * (B \ Z).card) :
    Nonempty (Configuration G A B v (HeavyBudgets29.poolSize p q ell) q p r) := by
  classical
  let S := HeavyBudgets29.poolSize p q ell
  let C := HeavyParameters29.extractionCoefficient p q ell S
  change A.card = S + 2 at hcard
  change ∀ Z : Finset V, Z.card ≤ 2 * S + 4 →
    C * D ^ (j - 1) < (M - Z.card) * (B \ Z).card at hlarge
  have hAv : ∀ a ∈ A, a ≠ v := by
    intro a ha
    exact ((G.mem_neighborFinset v a).mp (hA ha)).ne.symm
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (hpacked a ha a hb).ne (by omega) hM rfl
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hcard0 : (A.erase x0).card = S + 1 := by
    rw [Finset.card_erase_of_mem hx0, hcard]
    omega
  obtain ⟨x1, hx1erase⟩ := Finset.card_pos.mp
    (show 0 < (A.erase x0).card by omega)
  have hx10 : x1 ≠ x0 := (Finset.mem_erase.mp hx1erase).1
  have hx1 : x1 ∈ A := (Finset.mem_erase.mp hx1erase).2
  let Z0 := insert v (A.erase x0)
  have hx0Z0 : x0 ∉ Z0 := by simp [Z0, hAv x0 hx0]
  have hZ0card : Z0.card ≤ 2 * S + 4 := by
    have hle := Finset.card_insert_le v (A.erase x0)
    dsimp [Z0]
    omega
  obtain ⟨z, Q0, hzZ0, hQ0, hstart0, hwalk0, _hsimple0, hend0, havoid0⟩ :=
    exists_suffix_of_packed G hdeg (i := 1) (by omega) (by omega)
      B x0 Z0 hx0Z0 (hpacked x0 hx0) (hlarge Z0 hZ0card)
  have hS : S ≤ Q0.card := by
    have hSC := HeavyParameters29.le_extractionCoefficient_left p q ell S
    change S ≤ C at hSC
    have hQ0' : C < Q0.card := by simpa using hQ0
    exact hSC.trans hQ0'.le
  obtain ⟨c, hcAdj, hcB, hcZ0, _hcwitness⟩ :=
    StarPath28.exists_star_to_avoiding G z Q0 S (B : Set V) (Z0 : Set V)
      hstart0 hwalk0 hend0 havoid0 hS
  have hx1Z0 : x1 ∈ Z0 := Finset.mem_insert_of_mem hx1erase
  have hx1z : x1 ≠ z := fun heq => hzZ0 (heq ▸ hx1Z0)
  have hx1c : x1 ∉ Finset.univ.image c := by
    intro hx
    obtain ⟨i, _hi, heq⟩ := Finset.mem_image.mp hx
    exact Finset.disjoint_left.mp hAB hx1 (heq ▸ hcB i)
  let Z1 := insert v (A.erase x1) ∪ insert z (Finset.univ.image c)
  have hx1Z1 : x1 ∉ Z1 := by simp [Z1, hAv x1 hx1, hx1z, hx1c]
  have hcCard : (Finset.univ.image c).card = S := by
    rw [Finset.card_image_of_injective _ c.injective]
    simp
  have hZ1card : Z1.card ≤ 2 * S + 4 := by
    have he1 : (A.erase x1).card = S + 1 := by
      rw [Finset.card_erase_of_mem hx1, hcard]
      omega
    have hv := Finset.card_insert_le v (A.erase x1)
    have hz := Finset.card_insert_le z (Finset.univ.image c)
    have hU := Finset.card_union_le (insert v (A.erase x1))
      (insert z (Finset.univ.image c))
    dsimp [Z1]
    omega
  obtain ⟨u, Q1, huZ1, hQ1, hstart1, hwalk1, hsimple1, hend1, havoid1⟩ :=
    exists_suffix_of_packed G hdeg (i := r + 1) (by omega) (by omega)
      B x1 Z1 hx1Z1 (hpacked x1 hx1) (hlarge Z1 hZ1card)
  have hfanCard : TailFan28.fanCoefficient q p r * D ^ r < Q1.card := by
    have hcoef : TailFan28.fanCoefficient q p r ≤ C :=
      fanCoefficient_le p q ell S r (by omega)
    have hQ1' : C * D ^ r < Q1.card := by
      simpa only [Nat.add_sub_cancel] using hQ1
    exact (Nat.mul_le_mul_right (D ^ r) hcoef).trans_lt hQ1'
  obtain ⟨F, hFends, hFavoid, _hFwitness⟩ :=
    TailFan28.exists_tailFan G D q p r
      (by
        intro w
        convert hdeg w using 1
        exact congrArg (@SimpleGraph.degree V G w) (Subsingleton.elim _ _))
      (by omega) u (B : Set V) (Z1 : Set V) Q1
      hstart1 hwalk1 hsimple1 hend1 havoid1 hfanCard
  let A' := (A.erase x0).erase x1
  have hA'card : A'.card = S := by
    dsimp [A']
    rw [Finset.card_erase_of_mem hx1erase, hcard0]
    omega
  have hA'0 : A' ⊆ A.erase x0 := Finset.erase_subset _ _
  have hA'A : A' ⊆ A := hA'0.trans (Finset.erase_subset _ _)
  have hA'1 : A' ⊆ A.erase x1 := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, hA'A ha⟩
  have hsub0 : insert v A' ⊆ Z0 := Finset.insert_subset_insert v hA'0
  have hsub1 : insert v A' ∪ insert z (Finset.univ.image c) ⊆ Z1 :=
    Finset.union_subset_union (Finset.insert_subset_insert v hA'1) (Finset.Subset.refl _)
  exact ⟨{
    pool := A'
    pool_card := hA'card
    pool_subset := hA'A
    starRoot := z
    starLeaves := c
    star_adj := hcAdj
    star_ends := hcB
    starRoot_not_mem := fun hz => hzZ0 (hsub0 hz)
    starLeaves_not_mem := fun i hi => hcZ0 i (hsub0 hi)
    fanRoot := u
    fan := F
    fan_ends := hFends
    fanRoot_not_mem := fun hu => huZ1 (hsub1 hu)
    fan_avoids := fun w hw hz => hFavoid w hw (hsub1 hz)
  }⟩

end Erdos571.TwoSeedConfiguration25
