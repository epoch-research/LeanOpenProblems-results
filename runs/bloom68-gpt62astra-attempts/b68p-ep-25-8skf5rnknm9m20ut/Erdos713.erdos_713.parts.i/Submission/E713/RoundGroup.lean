import Submission.E713.RoundMetric
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The rounded finite group

Dictionary words `a * b⁻¹` at distance at most `40*r` are identified. A product can
always be rounded back into the dictionary. Its representative is within `8*r` of the
unrounded product, enough to compare the two associations of a triple. Neither taking
the subgroup generated in the ambient group nor controlling arbitrarily long words is needed.
-/

namespace E713.Round
noncomputable section
open Finset
variable {G I : Type*} [Group G] [Fintype I]

namespace Rows
variable (S : Rows I G)

def dictSetoid : Setoid (I × I) where
  r p q := S.dist.d (S.word p) (S.word q) ≤ 40*S.r
  iseqv := {
    refl := fun p => by simp [S.dist.refl]
    symm := fun {p q} h => by simpa only [S.dist.symm (S.word q)] using h
    trans := fun {p q z} hp hq => by
      have := S.gap _ _ hp; have := S.gap _ _ hq
      have := S.dist.tri (S.word p) (S.word q) (S.word z); omega }

/-- Type of classes of bounded-length dictionary words. -/
def K := Quotient S.dictSetoid

instance : Finite S.K := by unfold K; infer_instance
instance : Fintype S.K := Fintype.ofFinite _

def pack (p : I × I) : S.K := Quotient.mk _ p
def rep (x : S.K) : G := S.word (Quotient.out x)

lemma rep_pack (p : I × I) : S.dist.d (S.rep (S.pack p)) (S.word p) ≤ 4*S.r :=
  S.gap _ _ <| Quotient.exact (Quotient.out_eq (S.pack p))

lemma eq_of_close {x y : S.K} (h : S.dist.d (S.rep x) (S.rep y) ≤ 40*S.r) : x = y :=
  Quotient.out_equiv_out.mp h

/-- Round any tracked product shorter than the coverage cutoff. -/
def roundTo {u : G} {s : ℕ} (h : S.Tracks u s) (hs : s*S.m < Fintype.card I) : S.K :=
  S.pack (S.exists_word h hs).choose

lemma rep_roundTo {u : G} {s : ℕ} (h : S.Tracks u s) (hs : s*S.m < Fintype.card I) :
    S.dist.d (S.rep (S.roundTo h hs)) u ≤ 4*S.r + s*S.r := by
  let p := (S.exists_word h hs).choose
  have h₁ := S.rep_pack p
  have h₂ : S.dist.d u (S.word p) ≤ s*S.r := (S.exists_word h hs).choose_spec
  have ht := S.dist.tri (S.rep (S.pack p)) (S.word p) u
  rw [S.dist.symm (S.word p) u] at ht
  exact ht.trans (Nat.add_le_add h₁ h₂)

private def times (x y : S.K) : S.K :=
  S.roundTo (S.tracks_mul (S.tracks_word (Quotient.out x)) (S.tracks_word (Quotient.out y))) S.small

private lemma times_close (x y : S.K) :
    S.dist.d (S.rep (S.times x y)) (S.rep x * S.rep y) ≤ 8*S.r := by
  apply (S.rep_roundTo _ _).trans; omega

private def base : I := Classical.choice <| Fintype.card_pos_iff.mp (by have := S.small; omega)
private def unit : S.K := S.pack (S.base,S.base)
private lemma unit_close : S.dist.d (S.rep S.unit) 1 ≤ 4*S.r := by
  simpa only [unit, word, mul_inv_cancel] using S.rep_pack (S.base,S.base)

private def inverse (x : S.K) : S.K := S.pack ((Quotient.out x).swap)
private lemma inverse_close (x : S.K) : S.dist.d (S.rep (S.inverse x)) (S.rep x)⁻¹ ≤ 4*S.r := by
  simpa only [inverse, rep, word, Prod.fst_swap, Prod.snd_swap, mul_inv_rev, inv_inv] using
    S.rep_pack ((Quotient.out x).swap)

instance : Group S.K where
  mul := S.times
  one := S.unit
  inv := S.inverse
  mul_assoc x y z := by
    apply S.eq_of_close
    let a := S.rep (S.times (S.times x y) z)
    let b := S.rep (S.times x (S.times y z))
    let w := S.rep x * S.rep y * S.rep z
    have ha : S.dist.d a w ≤ 16*S.r := by
      have ht := S.dist.tri a (S.rep (S.times x y)*S.rep z) w
      dsimp only [w] at ht; rw [S.dist.right] at ht
      have h₁ : S.dist.d a (S.rep (S.times x y)*S.rep z) ≤ 8*S.r := S.times_close _ _
      dsimp only [w]; have := S.times_close x y; omega
    have hb : S.dist.d b w ≤ 16*S.r := by
      have ht := S.dist.tri b (S.rep x*S.rep (S.times y z)) w
      dsimp only [w] at ht; rw [mul_assoc, S.dist.left] at ht
      have h₁ : S.dist.d b (S.rep x*S.rep (S.times y z)) ≤ 8*S.r := S.times_close _ _
      dsimp only [w]; rw [mul_assoc]; have := S.times_close y z; omega
    change S.dist.d a b ≤ _
    have ht := S.dist.tri a w b; rw [S.dist.symm w b] at ht; omega
  one_mul x := by
    apply S.eq_of_close
    have ht := S.dist.tri (S.rep (S.times S.unit x)) (S.rep S.unit * S.rep x) (1 * S.rep x)
    rw [S.dist.right, one_mul] at ht
    change S.dist.d (S.rep (S.times S.unit x)) (S.rep x) ≤ _
    have := S.times_close S.unit x; have := S.unit_close; omega
  mul_one x := by
    apply S.eq_of_close
    have ht := S.dist.tri (S.rep (S.times x S.unit)) (S.rep x * S.rep S.unit) (S.rep x * 1)
    rw [S.dist.left, mul_one] at ht
    change S.dist.d (S.rep (S.times x S.unit)) (S.rep x) ≤ _
    have := S.times_close x S.unit; have := S.unit_close; omega
  inv_mul_cancel x := by
    apply S.eq_of_close
    let a := S.rep (S.times (S.inverse x) x)
    have ht := S.dist.tri a (S.rep (S.inverse x) * S.rep x) ((S.rep x)⁻¹ * S.rep x)
    rw [S.dist.right, inv_mul_cancel] at ht
    have h₁ : S.dist.d a (S.rep (S.inverse x)*S.rep x) ≤ 8*S.r := S.times_close _ _
    have := S.inverse_close x; have := S.unit_close
    have h₂ := S.dist.tri a 1 (S.rep S.unit); rw [S.dist.symm 1 (S.rep S.unit)] at h₂
    change S.dist.d a (S.rep S.unit) ≤ _; omega

lemma rep_mul (x y : S.K) : S.dist.d (S.rep (x*y)) (S.rep x * S.rep y) ≤ 8*S.r :=
  S.times_close _ _

/-- Labels for the original rows, not just for dictionary words. -/
def label (i : I) : S.K := S.roundTo (S.tracks_row i) (by have := S.small; omega)

lemma rep_label (i : I) : S.dist.d (S.rep (S.label i)) (S.t i) ≤ 5*S.r :=
  (S.rep_roundTo _ _).trans (by omega)

lemma label_injective : Function.Injective S.label := by
  intro i j hij; by_contra ne
  have := S.sep _ _ ne
  have := S.rep_label j
  have ht := S.dist.tri (S.t i) (S.rep (S.label i)) (S.t j)
  rw [S.dist.symm (S.t i) (S.rep (S.label i))] at ht
  have h₁ := S.rep_label i; rw [hij] at h₁ ht; omega

/-- Each near product becomes an exact product in the rounded group. -/
lemma label_mul {i j k : I} (h : S.dist.d (S.t i * S.t j) (S.t k) ≤ S.r) :
    S.label i * S.label j = S.label k := by
  apply S.eq_of_close
  let a := S.rep (S.label i * S.label j)
  let b := S.rep (S.label i) * S.rep (S.label j)
  have h₁ : S.dist.d a b ≤ 8*S.r := S.rep_mul _ _
  have h₂ : S.dist.d b (S.t i * S.t j) ≤ 5*S.r + 5*S.r :=
    (S.dist.prod_le _ _ _ _).trans (Nat.add_le_add (S.rep_label i) (S.rep_label j))
  have := S.dist.tri a b (S.t i*S.t j)
  have := S.dist.tri a (S.t i*S.t j) (S.t k)
  have ht := S.dist.tri a (S.t k) (S.rep (S.label k))
  rw [S.dist.symm (S.t k) (S.rep (S.label k))] at ht
  change S.dist.d a _ ≤ _; have := S.rep_label k; omega

/-- Double-count the pairs of labels witnessing each representative. None serves two classes. -/
lemma card_packing : Fintype.card S.K * (Fintype.card I - 2*S.m) ≤ (Fintype.card I)^2 := by
  classical
  choose σ hσ using fun x : S.K => S.tracks_word (Quotient.out x)
  let P (x : S.K) (i : I) := S.dist.d (S.rep x * S.t i) (S.t (σ x i)) ≤ 2*S.r
  have h₁ (x : S.K) : Fintype.card I - 2*S.m ≤ hits (P x) := by
    have := hits_add_loss (P x); have hh : loss (P x) ≤ 2*S.m := hσ x; omega
  have h₂ (i : I) : hits (fun x => P x i) ≤ Fintype.card I := by
    rw [hits_eq_card]
    refine Fintype.card_le_of_injective (fun x => σ x.val i) ?_
    intro x y h; apply Subtype.ext; apply S.eq_of_close
    have hx := x.property; have hy := y.property
    change S.dist.d (S.rep x.val * S.t i) (S.t (σ x.val i)) ≤ _ at hx
    change S.dist.d (S.rep y.val * S.t i) (S.t (σ y.val i)) ≤ _ at hy
    change σ x.val i = σ y.val i at h
    have ht := S.dist.tri (S.rep x.val * S.t i) (S.t (σ x.val i)) (S.rep y.val * S.t i)
    rw [S.dist.right, S.dist.symm (S.t (σ x.val i)) (S.rep y.val * S.t i), h] at ht
    rw [h] at hx; omega
  calc
    _ = ∑ _x : S.K, (Fintype.card I - 2*S.m) := by simp
    _ ≤ ∑ x : S.K, hits (P x) := sum_le_sum fun x _ => h₁ x
    _ = ∑ i : I, hits (fun x => P x i) := by unfold hits; rw [sum_comm]
    _ ≤ ∑ _i : I, Fintype.card I := sum_le_sum fun i _ => h₂ i
    _ = _ := by simp [sq]

lemma card_lower : Fintype.card I ≤ Fintype.card S.K := Fintype.card_le_of_injective _ S.label_injective

lemma card_upper : Fintype.card S.K ≤ Fintype.card I + 4*S.m := by
  let n := Fintype.card I
  have hn : 4*S.m < n := S.small
  have h₁ : n-2*S.m + 2*S.m = n := by omega
  apply Nat.le_of_mul_le_mul_right (c := n - 2*S.m) _ (by omega)
  apply S.card_packing.trans
  change n^2 ≤ (n + 4*S.m) * (n-2*S.m)
  nlinarith [Nat.mul_le_mul_left (2*S.m) hn.le, congrArg (· * n) h₁,
    congrArg (· * (4*S.m)) h₁]

/-- A large subset of the labels cannot lie in a proper subgroup. -/
lemma top_of_loss (H : Subgroup S.K) (hs : 6*S.m < Fintype.card I)
    (h : loss (fun j => S.label j ∈ H) ≤ S.m) : H = ⊤ := by
  classical
  have hh := hits_comp_inj S.label S.label_injective (fun z => z ∈ H)
  rw [hits_eq_card (fun z => z ∈ H)] at hh
  have := hits_add_loss (fun j => S.label j ∈ H)
  by_contra ne
  have ht := H.one_lt_index_of_ne_top ne
  have hc := Nat.mul_le_mul_right (Nat.card H) ht
  rw [H.index_mul_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  have := S.card_upper; change _ ≤ Fintype.card H at hh; omega

/-- Rowwise symmetric near products force actual global commutativity. -/
lemma abelian (hs : 6*S.m < Fintype.card I)
    (h : ∀ i, loss (fun j => S.label i * S.label j = S.label j * S.label i) ≤ S.m) :
    ∀ x y : S.K, x * y = y * x := by
  have central (i : I) (z : S.K) : z * S.label i = S.label i * z := by
    apply Subgroup.mem_centralizer_singleton_iff.mp
    have ht := S.top_of_loss (Subgroup.centralizer {S.label i}) hs
      ((loss_mono (fun j (hj : S.label i * S.label j = S.label j * S.label i) =>
        Subgroup.mem_centralizer_singleton_iff.mpr hj.symm)).trans (h i))
    rw [ht]; exact Subgroup.mem_top _
  intro x y
  apply Subgroup.mem_centralizer_singleton_iff.mp
  have ht := S.top_of_loss (Subgroup.centralizer {y}) hs (by
    classical
    have hmem (i : I) : S.label i ∈ Subgroup.centralizer {y} :=
      Subgroup.mem_centralizer_singleton_iff.mpr (central i y).symm
    simp [loss, hits, hmem])
  rw [ht]; exact Subgroup.mem_top _

end Rows
end
end E713.Round
