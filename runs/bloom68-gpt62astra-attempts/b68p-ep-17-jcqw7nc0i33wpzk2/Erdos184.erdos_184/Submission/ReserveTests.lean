import Submission.ReserveScale
import Submission.Counting

/-! # The three families of vertex-set tests for the joint reserve -/

namespace EG184.Reserve

theorem inter_common (F : Finset Edge) {W R : Finset ℕ} (hR : R ⊆ W) (x z : ℕ) :
    R ∩ common F W x z = common F R x z := by
  ext y
  have hy := @hR y
  simp only [common, N, Finset.mem_inter, Finset.mem_filter]
  tauto

/-- Only the candidate relays are restricted. Friendship itself is always
measured by codegree in `W`, not codegree in the reserve. -/
theorem inter_relays (F : Finset Edge) (W R : Finset ℕ) (q : ℕ) (U : Finset ℕ) (x y : ℕ) :
    R ∩ relays F W q U x y = relays F W q (R ∩ U) x y := by
  ext z
  simp only [relays, friends, Finset.mem_inter, Finset.mem_filter]; tauto

/-- One sample works for all common-neighbor sets, all class-relay sets,
and every row of every vertex/class incidence matrix. The latter rows
will be used to preserve thick links. No disjointness is needed yet. -/
theorem sample_graph {F : Finset Edge} {m p : ℕ} (q : ℕ) {W : Finset ℕ} {𝒰 : Finset (Finset ℕ)}
    (hp : 2 ≤ p) (hm : p^10000 ≤ m) (hw : W.card ≤ m) (hs : m/(2*p) ≤ W.card)
    (hc : 𝒰.card ≤ m) (hU : ∀ U ∈ 𝒰, U ⊆ W) :
    ∃ R ⊆ W, p*R.card ≤ 2*W.card ∧
      (∀ x ∈ W, ∀ z ∈ W, (common F W x z).card ≤ p*(common F R x z).card + m/p^64) ∧
      (∀ U ∈ 𝒰, ∀ x ∈ W, ∀ y ∈ W, (relays F W q U x y).card ≤
        p*(relays F W q (R ∩ U) x y).card + m/p^64) ∧
      ∀ U ∈ 𝒰, ∀ y ∈ W, (N F U y).card ≤ p*(R ∩ N F U y).card + m/p^64 := by
  classical
  let C := (W ×ˢ W).image fun t => common F W t.1 t.2
  let L := (𝒰 ×ˢ (W ×ˢ W)).image fun t => relays F W q t.1 t.2.1 t.2.2
  let D := (𝒰 ×ˢ W).image fun t => N F t.1 t.2
  let family := C ∪ L ∪ D
  have hsub (A : Finset ℕ) (ha : A ∈ family) : A ⊆ W := by
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨⟨x,z⟩, _, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.inter_subset_left.trans (Finset.filter_subset ..)
      · obtain ⟨⟨U,x,y⟩, ht, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.inter_subset_left.trans ((Finset.filter_subset ..).trans (hU U (Finset.mem_product.mp ht).1))
    · obtain ⟨⟨U,x⟩, ht, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.filter_subset ..).trans (hU U (Finset.mem_product.mp ht).1)
  have hmpos : 0 < m := (pow_pos (by omega : 0 < p) 10000).trans_le hm
  have hsquare : m^2 ≤ m^3 := Nat.pow_le_pow_right hmpos (by decide)
  have hC : C.card ≤ m^2 := calc
    _ ≤ (W ×ˢ W).card := Finset.card_image_le
    _ = W.card * W.card := Finset.card_product ..
    _ ≤ _ := by simpa [pow_two] using Nat.mul_le_mul hw hw
  have hL : L.card ≤ m^3 := calc
    _ ≤ (𝒰 ×ˢ (W ×ˢ W)).card := Finset.card_image_le
    _ = 𝒰.card * (W.card * W.card) := by simp
    _ ≤ m*(m*m) := Nat.mul_le_mul hc (Nat.mul_le_mul hw hw)
    _ = _ := by ring
  have hD : D.card ≤ m^2 := calc
    _ ≤ (𝒰 ×ˢ W).card := Finset.card_image_le
    _ = 𝒰.card * W.card := Finset.card_product ..
    _ ≤ _ := by simpa [pow_two] using Nat.mul_le_mul hc hw
  have hcount : family.card ≤ 3*m^3 := calc
    _ ≤ (C.card + L.card) + D.card := (Finset.card_union_le ..).trans
      (Nat.add_le_add_right (Finset.card_union_le ..) _)
    _ ≤ _ := by omega
  obtain ⟨R, hR, hcard, hit⟩ := sample hp hm hs hsub hcount
  refine ⟨R, hR, hcard, ?_, ?_, ?_⟩
  · intro x hx z hz
    have h : common F W x z ∈ C := Finset.mem_image.mpr ⟨(x,z), Finset.mem_product.mpr ⟨hx,hz⟩, rfl⟩
    simpa only [inter_common F hR] using hit _ (Finset.mem_union_left D (Finset.mem_union_left L h))
  · intro U hu x hx y hy
    have h : relays F W q U x y ∈ L := Finset.mem_image.mpr
      ⟨(U,x,y), Finset.mem_product.mpr ⟨hu,Finset.mem_product.mpr ⟨hx,hy⟩⟩, rfl⟩
    simpa only [inter_relays] using hit _ (Finset.mem_union_left D (Finset.mem_union_right C h))
  · intro U hu y hy
    exact hit _ (Finset.mem_union_right (C ∪ L) (Finset.mem_image.mpr
      ⟨(U,y), Finset.mem_product.mpr ⟨hu,hy⟩, rfl⟩))

end EG184.Reserve
