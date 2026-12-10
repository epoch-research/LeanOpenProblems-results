import Submission.Router184Layers

/-! # Finite test family for all rooted layer descents -/

namespace EG184.Routing.RouterConstruction

noncomputable section

set_option exponentiation.threshold 4100

variable {V I : Type*} [Fintype I]

open scoped Classical in
/-- At each step test the earlier neighbors of each newly added vertex. -/
def rootTests (H : Finset (Sym2 V)) (C : Finset V) (s : ℕ) (x : V) : Finset (Finset V) :=
  (Finset.range (s^125)).biUnion fun k ↦
    let Z := layer H C s x k
    (added H C Z s).image (earlier H Z)

open scoped Classical in
/-- Include every core itself, so both terminal descents can start at a
common vertex of the prescribed routing color. -/
def tests (C : I → Finset V) (H : I → Col → Finset (Sym2 V)) (s : ℕ) : Finset (Finset V) :=
  Finset.univ.biUnion fun i ↦ insert (C i) (Finset.univ.biUnion fun c ↦
    (C i).biUnion (rootTests (H i c) (C i) s))

variable {C : I → Finset V} {H : I → Col → Finset (Sym2 V)} {s : ℕ}

private theorem mem_rootTests {D : Finset (Sym2 V)} {A W : Finset V} {x : V} :
    W ∈ rootTests D A s x ↔ ∃ k < s^125, ∃ w ∈ added D A (layer D A s x k) s,
      earlier D (layer D A s x k) w = W := by
  classical
  simp only [rootTests, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]

private theorem mem_tests {W : Finset V} : W ∈ tests C H s ↔ ∃ i, W = C i ∨
    ∃ c x, x ∈ C i ∧ W ∈ rootTests (H i c) (C i) s x := by
  classical
  simp only [tests, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_univ, true_and]

theorem core_mem_tests (i : I) : C i ∈ tests C H s := mem_tests.mpr ⟨i, Or.inl rfl⟩

theorem earlier_mem_tests (i : I) (c : Col) {x w : V} (hx : x ∈ C i) {k : ℕ} (hk : k < s^125)
    (hw : w ∈ added (H i c) (C i) (layer (H i c) (C i) s x k) s) :
    earlier (H i c) (layer (H i c) (C i) s x k) w ∈ tests C H s :=
  mem_tests.mpr ⟨i, Or.inr ⟨c,x,hx,mem_rootTests.mpr ⟨k,hk,w,hw,rfl⟩⟩⟩

/-- Every test is in the ambient vertex set and has the size required for
vertex-label sampling. -/
theorem tests_valid {U : Finset V} (hs : 0 < s) (hCU : ∀ i, C i ⊆ U) (hsize : ∀ i, s^999 ≤ (C i).card)
    (W : Finset V) (hW : W ∈ tests C H s) : W ⊆ U ∧ s^875 ≤ W.card := by
  classical
  obtain ⟨i, rfl | ⟨c,x,hx,hr⟩⟩ := mem_tests.mp hW
  · exact ⟨hCU i, (Nat.pow_le_pow_right hs (show 875 ≤ 999 by decide)).trans (hsize i)⟩
  · obtain ⟨k,_,w,hw,rfl⟩ := mem_rootTests.mp hr
    exact ⟨(Finset.filter_subset ..).trans ((layer_sub hx k).trans (hCU i)), (Finset.mem_filter.mp hw).2⟩

/-- There are at most `s^125 * |C i|` tests for a fixed core, pool and
root. Even counting duplicates and ignoring disjointness leaves slack. -/
theorem tests_card {U : Finset V} (hs : 10 ≤ s) (hN : U.card ≤ s^1001) (hI : Fintype.card I ≤ s^2)
    (hCU : ∀ i, C i ⊆ U) : (tests C H s).card ≤ s^4100 := by
  classical
  have hc (i : I) := (Finset.card_le_card (hCU i)).trans hN
  have hr (i : I) (c : Col) (x : V) : (rootTests (H i c) (C i) s x).card ≤ s^1126 := by
    calc
      _ ≤ (Finset.range (s^125)).card * s^1001 := by
        apply Finset.card_biUnion_le_card_mul
        intro k _
        exact Finset.card_image_le.trans ((Finset.card_filter_le ..).trans
          ((Finset.card_le_card Finset.sdiff_subset).trans (hc i)))
      _ = _ := by rw [Finset.card_range, ← pow_add]
  let byPool (i : I) (c : Col) := (C i).biUnion (rootTests (H i c) (C i) s)
  have hpool (i : I) (c : Col) : (byPool i c).card ≤ s^2127 := calc
    _ ≤ (C i).card * s^1126 := Finset.card_biUnion_le_card_mul (C i) _ _ (fun x _ ↦ hr i c x)
    _ ≤ s^1001 * s^1126 := Nat.mul_le_mul_right _ (hc i)
    _ = _ := (pow_add s 1001 1126).symm
  let byCore (i : I) := insert (C i) (Finset.univ.biUnion (byPool i))
  have hcore (i : I) : (byCore i).card ≤ s^2128 := calc
    _ ≤ (Finset.univ.biUnion (byPool i)).card + 1 := Finset.card_insert_le ..
    _ ≤ 3 * s^2127 + 1 := by
      apply Nat.add_le_add_right
      simpa only [Finset.card_univ, Col, Fintype.card_fin] using
        Finset.card_biUnion_le_card_mul Finset.univ (byPool i) _ (fun c _ ↦ hpool i c)
    _ ≤ _ := mul_pow_lt (by omega) (by omega) (by decide)
  calc
    _ ≤ Finset.univ.card * s^2128 := Finset.card_biUnion_le_card_mul Finset.univ byCore _ (fun i _ ↦ hcore i)
    _ ≤ s^2 * s^2128 := Nat.mul_le_mul_right _ (by simpa using hI)
    _ = s^2130 := (pow_add s 2 2128).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

end
end EG184.Routing.RouterConstruction
