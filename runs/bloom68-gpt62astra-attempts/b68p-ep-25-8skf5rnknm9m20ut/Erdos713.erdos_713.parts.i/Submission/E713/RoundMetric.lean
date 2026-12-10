import Submission.E713.RoundCount
import Mathlib.GroupTheory.Perm.Basic

/-!
# Permutation rows and their approximate action

An almost-closed family of separated rows can be indexed by any finite type. A partial
injection between equally indexed finite sets extends to a permutation, so we record its
completion plus the size of the exceptional set. The ambient group need not be finite.
-/

namespace E713.Round
noncomputable section
variable {G I X : Type*} [Group G] [Fintype I] [Fintype X]

/-- Integer-valued bi-invariant pseudometric on an ambient group. -/
structure BiDist (G : Type*) [Group G] where
  d : G → G → ℕ
  refl : ∀ a, d a a = 0
  symm : ∀ a b, d a b = d b a
  tri : ∀ a b c, d a c ≤ d a b + d b c
  left : ∀ a b c, d (a*b) (a*c) = d b c
  right : ∀ a b c, d (b*a) (c*a) = d b c

namespace BiDist
variable (D : BiDist G)
lemma prod_le (a b c e : G) : D.d (a*b) (c*e) ≤ D.d a c + D.d b e := by
  simpa only [D.right, D.left] using D.tri (a*b) (c*b) (c*e)
end BiDist

/-- Absolute (rather than normalized) Hamming distance on permutations. -/
def hamm (X : Type*) [Fintype X] : BiDist (Equiv.Perm X) where
  d a b := loss fun x => a x = b x
  refl a := by classical simp [loss, hits]
  symm a b := by simp only [eq_comm]
  tri a b c := (loss_mono (fun x (h : a x = b x ∧ b x = c x) => h.1.trans h.2)).trans
    (loss_and_le _ _)
  left a b c := by simp only [Equiv.Perm.mul_apply, EmbeddingLike.apply_eq_iff_eq]
  right a b c := loss_comp_equiv a fun x => b x = c x

/-- Agree with a specified injection on its good domain, disregarding the rest. -/
lemma completePartial (P : I → Prop) (f : {i // P i} → I) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm I, ∀ i : {i // P i}, σ i.val = f i :=
  Equiv.Perm.exists_extending_pair _ _ Subtype.val_injective hf

/-- Almost closure with Hamming (or other bi-invariant) radius `r` and at most `m`
missed products per left multiplier. Separation and coverage are uniform in the indices. -/
structure Rows (I G : Type*) [Fintype I] [Group G] where
  dist : BiDist G
  t : I → G
  r : ℕ
  m : ℕ
  sep : ∀ i j, i ≠ j → 44*r < dist.d (t i) (t j)
  small : 4*m < Fintype.card I
  covers : ∀ i, ∃ σ : Equiv.Perm I, loss (fun j => dist.d (t i * t j) (t (σ j)) ≤ r) ≤ m

namespace Rows

/-- For the standalone construction even an unlabelled near-closure test suffices:
separation forces its chosen targets to be injective on the good domain. -/
def ofNearProducts (δ : BiDist G) (t : I → G) (r m : ℕ)
    (hs : ∀ i j, i ≠ j → 44*r < δ.d (t i) (t j)) (hm : 4*m < Fintype.card I)
    (hc : ∀ i, loss (fun j => ∃ k, δ.d (t i * t j) (t k) ≤ r) ≤ m) : Rows I G where
  dist := δ
  t := t
  r := r
  m := m
  sep := hs
  small := hm
  covers i := by
    let P (j : I) := ∃ k, δ.d (t i * t j) (t k) ≤ r
    let f (j : {j // P j}) : I := j.property.choose
    have h (j : {j // P j}) : δ.d (t i*t j.val) (t (f j)) ≤ r := j.property.choose_spec
    have hf : Function.Injective f := by
      intro x y he; apply Subtype.ext; by_contra ne
      have := hs _ _ ne; have hx := h x; have hy := h y
      have ht := δ.tri (t i*t x.val) (t (f x)) (t i*t y.val)
      rw [δ.left, δ.symm (t (f x)) (t i*t y.val), he] at ht
      rw [he] at hx; omega
    obtain ⟨σ,hσ⟩ := completePartial P f hf
    refine ⟨σ,(loss_mono (P := P) ?_).trans (hc i)⟩
    intro j hj; rw [hσ ⟨j,hj⟩]; exact h ⟨j,hj⟩

variable (S : Rows I G)

/-- An ambient element acts on the labels outside `s*m` exceptions, with error `s*r`. -/
def Tracks (u : G) (s : ℕ) : Prop := ∃ σ : Equiv.Perm I,
  loss (fun i => S.dist.d (u * S.t i) (S.t (σ i)) ≤ s*S.r) ≤ s*S.m

lemma tracks_row (i : I) : S.Tracks (S.t i) 1 := by simpa [Tracks] using S.covers i

lemma tracks_inv {u : G} {s : ℕ} (h : S.Tracks u s) : S.Tracks u⁻¹ s := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.symm, ?_⟩
  rw [← loss_comp_equiv σ]
  simpa only [Equiv.symm_apply_apply, ← S.dist.left u (u⁻¹ * _) _, mul_inv_cancel_left,
    S.dist.symm (S.t _) (u * _)] using hσ

lemma tracks_mul {u v : G} {s k : ℕ} (hu : S.Tracks u s) (hv : S.Tracks v k) :
    S.Tracks (u*v) (s+k) := by
  obtain ⟨σ, hσ⟩ := hu; obtain ⟨τ, hτ⟩ := hv
  refine ⟨τ.trans σ, ?_⟩
  let P := fun i => S.dist.d (u*S.t (τ i)) (S.t (σ (τ i))) ≤ s*S.r
  let Q := fun i => S.dist.d (v*S.t i) (S.t (τ i)) ≤ k*S.r
  have hp : loss P ≤ s*S.m := (loss_comp_equiv τ _).le.trans hσ
  have h := (loss_and_le P Q).trans (Nat.add_le_add hp hτ)
  refine (loss_mono (P := fun i => P i ∧ Q i) ?_).trans (h.trans_eq (add_mul s k S.m).symm)
  intro i ⟨hi,hj⟩; change S.dist.d (u*S.t (τ i)) (S.t (σ (τ i))) ≤ _ at hi
  change S.dist.d (v*S.t i) (S.t (τ i)) ≤ _ at hj
  simp only [Equiv.trans_apply, mul_assoc, add_mul]
  have ht := S.dist.tri (u*(v*S.t i)) (u*S.t (τ i)) (S.t (σ (τ i)))
  rw [S.dist.left] at ht; omega

/-- The `AA⁻¹` dictionary, represented by index pairs (possibly redundantly). -/
def word (p : I × I) : G := S.t p.1 * (S.t p.2)⁻¹

lemma tracks_word (p : I × I) : S.Tracks (S.word p) 2 :=
  S.tracks_mul (S.tracks_row _) (S.tracks_inv (S.tracks_row _))

lemma exists_word {u : G} {s : ℕ} (h : S.Tracks u s) (hs : s*S.m < Fintype.card I) :
    ∃ p, S.dist.d u (S.word p) ≤ s*S.r := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨i,hi⟩ := exists_of_loss_lt (hσ.trans_lt hs)
  refine ⟨(σ i,i), ?_⟩
  simpa only [word, ← S.dist.right (S.t i) u _, inv_mul_cancel_right] using hi

/-- Gap lemma: two close dictionary words actually have distance at most `4*r`. -/
lemma gap (p q : I × I) (h : S.dist.d (S.word p) (S.word q) ≤ 40*S.r) :
    S.dist.d (S.word p) (S.word q) ≤ 4*S.r := by
  obtain ⟨σ, hσ⟩ := S.tracks_word p; obtain ⟨τ,hτ⟩ := S.tracks_word q
  have hb := (loss_and_le _ _).trans (Nat.add_le_add hσ hτ)
  obtain ⟨i,hi,hj⟩ := exists_of_loss_lt (hb.trans_lt (by have := S.small; omega))
  have eq : σ i = τ i := by
    by_contra ne
    have := S.sep _ _ ne
    have h₁ := S.dist.tri (S.t (σ i)) (S.word p * S.t i) (S.t (τ i))
    have h₂ := S.dist.tri (S.word p * S.t i) (S.word q * S.t i) (S.t (τ i))
    rw [S.dist.right] at h₂; rw [S.dist.symm (S.t (σ i)) (S.word p * S.t i)] at h₁
    omega
  have ht := S.dist.tri (S.word p * S.t i) (S.t (σ i)) (S.word q * S.t i)
  rw [S.dist.right, S.dist.symm (S.t (σ i)) (S.word q * S.t i)] at ht
  rw [eq] at hi ht; omega

end Rows
end
end E713.Round
