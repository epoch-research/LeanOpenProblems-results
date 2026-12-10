import Submission.ReserveTests
import Submission.ReserveLinks
import Submission.Classes

/-!
# The joint vertex reserve (§2)

`dense_reserve` uses just the size and common-friend conditions on disjoint
classes. `DenseClasses.reserve` applies it to the output of `dense_classes`.
All bounds in `DenseReserve` are recorded before division; its accessors give
the floor-quotient versions. No logarithmic hypothesis is needed.
-/

-- Permit numerals up to the stated large-order exponent during elaboration.
set_option exponentiation.threshold 10000

namespace EG184

/-- One reserve supplies all three kinds of choices. The relay candidates lie
in `R ∩ U`, but their friendships are tested in all of `W`. Links are distinct
real, unordered edges of `F`. -/
structure DenseReserve (m p : ℕ) (F : Finset Edge) (W : Finset ℕ) (𝒰 : Finset (Finset ℕ))
    (R : Finset ℕ) : Prop where
  sub : R ⊆ W
  card_mul : p * R.card ≤ 2 * W.card
  common_mul : ∀ x ∈ W, ∀ z ∈ W, m / p^3 ≤ (common F W x z).card →
    m ≤ (2*p^4) * (common F R x z).card
  relay_mul : ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    U.card ≤ (4*p) * (relays F W (m/p^3) (R ∩ U) x y).card ∧
    m ≤ (4*p^8) * (relays F W (m/p^3) (R ∩ U) x y).card
  links_mul : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ≠ V → m^2 / p^48 < (between F U V).card →
    m^2 ≤ (2*p^50) * (between F (R ∩ U) (R ∩ V)).card

namespace DenseReserve

variable {m p x y z : ℕ} {F : Finset Edge} {W R U V : Finset ℕ} {𝒰 : Finset (Finset ℕ)}

theorem card (h : DenseReserve m p F W 𝒰 R) (hp : 0 < p) : R.card ≤ 2*W.card / p :=
  (Nat.le_div_iff_mul_le hp).mpr (by simpa only [Nat.mul_comm R.card p] using h.card_mul)

theorem common_supply (h : DenseReserve m p F W 𝒰 R) (hx : x ∈ W) (hz : z ∈ W)
    (hf : m/p^3 ≤ (common F W x z).card) : m/(2*p^4) ≤ (common F R x z).card :=
  Nat.div_le_of_le_mul (h.common_mul x hx z hz hf)

theorem friend_supply (h : DenseReserve m p F W 𝒰 R) (hx : x ∈ W)
    (hz : z ∈ friends F W (m/p^3) W x) : m/(2*p^4) ≤ (common F R x z).card :=
  h.common_supply hx (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2.2

theorem class_supply (h : DenseReserve m p F W 𝒰 R) (hU : U ∈ 𝒰) (hx : x ∈ U) (hy : y ∈ U)
    (hxy : x ≠ y) : U.card / (4*p) ≤ (relays F W (m/p^3) (R ∩ U) x y).card :=
  Nat.div_le_of_le_mul (h.relay_mul U hU x hx y hy hxy).1

theorem relay_supply (h : DenseReserve m p F W 𝒰 R) (hU : U ∈ 𝒰) (hx : x ∈ U) (hy : y ∈ U)
    (hxy : x ≠ y) : m / (4*p^8) ≤ (relays F W (m/p^3) (R ∩ U) x y).card :=
  Nat.div_le_of_le_mul (h.relay_mul U hU x hx y hy hxy).2

theorem link_supply (h : DenseReserve m p F W 𝒰 R) (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hne : U ≠ V)
    (hth : m^2 / p^48 < (between F U V).card) : m^2 / (2*p^50) ≤ (between F (R ∩ U) (R ∩ V)).card :=
  Nat.div_le_of_le_mul (h.links_mul U hU V hV hne hth)

end DenseReserve

/-- Existence of the simultaneous reserve with the §2 constants, even if the
class-size and common-friend hypotheses only hold with integer floors. -/
theorem dense_reserve {m p : ℕ} {F : Finset Edge} {W : Finset ℕ} {𝒰 : Finset (Finset ℕ)}
    (hp : 2 ≤ p) (hm : p^10000 ≤ m) (hw : W.card ≤ m) (hs : m/(2*p) ≤ W.card)
    (hcount : 𝒰.card ≤ 2*p^7) (hsub : ∀ U ∈ 𝒰, U ⊆ W)
    (hdisj : (𝒰 : Set (Finset ℕ)).PairwiseDisjoint id)
    (hsize : ∀ U ∈ 𝒰, m/p^7 ≤ U.card)
    (hrelay : ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → U.card/2 ≤ (relays F W (m/p^3) U x y).card) :
    ∃ R, DenseReserve m p F W 𝒰 R := by
  have hp0 : 0 < p := by omega
  have hpow (i : ℕ) (hi : i ≤ 10000) : p^i ≤ m := (Nat.pow_le_pow_right hp0 hi).trans hm
  have hc : 𝒰.card ≤ m := hcount.trans <| calc
    2*p^7 ≤ p*p^7 := Nat.mul_le_mul_right _ hp
    _ = p^8 := by ring
    _ ≤ m := hpow _ (by decide)
  obtain ⟨R,hR,hrSize,hcom,hrel,hrow⟩ := Reserve.sample_graph (F := F) (m/p^3) hp hm hw hs hc hsub
  -- Even after flooring, the additive error is much smaller than the
  -- smallest relay or common-neighbor test to which a supply claim applies.
  let d := m/p^64
  have hd : 0 < d := Nat.div_pos (hpow 64 (by decide)) (pow_pos hp0 _)
  have hroom : 8*d ≤ m/p^7 := by
    apply (Nat.le_div_iff_mul_le (pow_pos hp0 7)).mpr
    calc
      (8*d)*p^7 = d*(8*p^7) := by ring
      _ ≤ d*(p^3*p^7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp 3))
      _ ≤ d*p^64 := by rw [← pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp0 (by decide))
      _ ≤ m := Nat.div_mul_le_self ..
  refine ⟨R, hR, hrSize, ?_, ?_, ?_⟩
  · intro x hx z hz hf
    have hc := hf.trans (hcom x hx z hz)
    have hq : 8*d ≤ m/p^3 := hroom.trans (Nat.div_le_div_left (Nat.pow_le_pow_right hp0 (by decide)) (pow_pos hp0 3))
    have h2 : m/p^3 + 1 ≤ 2*(p*(common F R x z).card) := by omega
    calc
      m ≤ p^3*(m/p^3+1) := (Nat.lt_mul_div_succ _ (pow_pos hp0 3)).le
      _ ≤ p^3*(2*(p*(common F R x z).card)) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  · intro U hU x hx y hy hxy
    let k := (relays F W (m/p^3) (R ∩ U) x y).card
    have huSize := hsize U hU
    have hu : U.card/2 ≤ p*k + d := (hrelay U hU x hx y hy hxy).trans
      (hrel U hU x (hsub U hU hx) y (hsub U hU hy))
    have h2 : U.card/2 + 1 ≤ 2*(p*k) := by omega
    have h4 : U.card + 1 ≤ (4*p)*k := calc
      _ ≤ 2*(U.card/2+1) := by omega
      _ ≤ 2*(2*(p*k)) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
    refine ⟨(Nat.le_succ _).trans h4, ?_⟩
    calc
      m ≤ p^7*(m/p^7+1) := (Nat.lt_mul_div_succ _ (pow_pos hp0 7)).le
      _ ≤ p^7*((4*p)*k) := Nat.mul_le_mul_left _ ((Nat.add_le_add_right huSize 1).trans h4)
      _ = (4*p^8)*k := by ring
  · intro U hU V hV hne hth
    apply Reserve.thick_supply hp hth
    exact Reserve.sample_between (hdisj hU hV hne) ((Finset.card_le_card (hsub U hU)).trans hw)
      ((Finset.card_le_card (hsub V hV)).trans hw) (fun x hx => hrow V hV x (hsub U hU hx))
      (fun y hy => hrow U hU y (hsub V hV hy))

/-- Direct adapter for the dense-class extraction. -/
theorem DenseClasses.reserve {S W X T : Finset ℕ} {F : Finset Edge} {p : ℕ} {𝒰 : Finset (Finset ℕ)}
    (h : DenseClasses S F p W X T 𝒰) (hp : 2 ≤ p) (hm : p^10000 ≤ S.card) (hw : W ⊆ S)
    (hs : S.card/(2*p) ≤ W.card) : ∃ R, DenseReserve S.card p F W 𝒰 R :=
  dense_reserve hp hm (Finset.card_le_card hw) hs (h.class_count.trans (by omega))
    (fun U hu => (h.class_sub hu).trans Finset.sdiff_subset) h.pairwiseDisjoint
    (fun _ hu => h.class_size hu) (fun _ hu _ hx _ hy hxy => h.relays_half hu hx hy hxy)

end EG184
