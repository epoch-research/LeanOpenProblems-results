import Submission.E713.UAvg

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Approximate left translations of a separated finite set

Distances are real and invariant on **both** sides. No topology, diameter bound,
positive definiteness, or finiteness of the ambient group is needed. We complete
partial matchings to permutations of the finite set, solely to transport good
inputs through compositions and inverses. Membership in `Word S n g` witnesses
an expression of length `n`, not necessarily the shortest one.
-/

namespace Erdos713Partial.Prism.Repair

universe u
variable {P : Type u} [Group P]

/-- A bi-invariant pseudo-distance. Nonnegativity follows from the first three laws. -/
structure BiDist (P : Type u) [Group P] where
  d : P → P → ℝ
  refl : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  left : ∀ a x y, d (a * x) (a * y) = d x y
  right : ∀ a x y, d (x * a) (y * a) = d x y

namespace BiDist
variable (D : BiDist P)

theorem nonneg (x y : P) : 0 ≤ D.d x y := by
  have h := D.tri x y x
  rw [D.refl, D.symm y x] at h
  linarith

theorem path3 (a b c e : P) : D.d a e ≤ D.d a b + D.d b c + D.d c e := by
  linarith [D.tri a b e, D.tri b c e]

theorem mul_le (x x' y y' : P) : D.d (x * y) (x' * y') ≤ D.d x x' + D.d y y' := by
  simpa only [D.right, D.left] using D.tri (x*y) (x'*y) (x'*y')

theorem inv_left (g a b : P) : D.d (g⁻¹ * a) b = D.d (g*b) a := by
  rw [← D.left g (g⁻¹*a) b, mul_inv_cancel_left, D.symm]

theorem inv_eq (x y : P) : D.d x⁻¹ y⁻¹ = D.d x y := by
  calc D.d x⁻¹ y⁻¹ = D.d (x * y⁻¹) 1 := by simpa using D.inv_left x 1 y⁻¹
       _ = D.d x y := by simpa using (D.right y (x * y⁻¹) 1).symm

theorem to_diff (g a b : P) : D.d g (a*b⁻¹) = D.d (g*b) a := by
  simpa using (D.right b g (a*b⁻¹)).symm

end BiDist

/-- A matching completed to a permutation. Only the good inputs are constrained. -/
def Matched (D : BiDist P) (S : Finset P) (g : P) (ε : ℝ) : Prop :=
  ∃ σ : Equiv.Perm ↥S, 1 - ε ≤ rate (fun b : S ↦ D.d (g * (b:P)) (σ b : P) ≤ ε)

/-- Literal partial matching: distinct targets, at least `(1-ε)|S|` inputs. -/
def PartialMatch (D : BiDist P) (S : Finset P) (g : P) (ε : ℝ) : Prop :=
  ∃ (T : Finset ↥S) (f : ↥T ↪ ↥S), (1-ε) * (S.card : ℝ) ≤ (T.card : ℝ) ∧
    ∀ b : T, D.d (g * ((b:↥S):P)) (f b : P) ≤ ε

variable {D : BiDist P} {S : Finset P} {δ ε η : ℝ} {g h : P}

theorem PartialMatch.matched (pm : PartialMatch D S g ε) (hS : S.Nonempty) : Matched D S g ε := by
  classical
  obtain ⟨T,f,hT,hf⟩ := pm
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun b : T ↦ (b : ↥S)) f
    Subtype.val_injective f.injective
  let good (b : ↥S) := D.d (g * (b:P)) (σ b : P) ≤ ε
  have hi : ∀ b : T, good (b : ↥S) := by
    intro b; dsimp [good]; rw [hσ]; exact hf b
  have hc := Nat.card_le_card_of_injective
    (fun b : T ↦ (⟨(b : ↥S), hi b⟩ : Subtype good))
    (fun _ _ e ↦ Subtype.ext (congrArg (fun z : Subtype good ↦ z.val) e))
  have hc' : (T.card : ℝ) ≤ (num good : ℝ) := by
    exact_mod_cast (show T.card ≤ num good by simpa [Nat.card_eq_fintype_card, num] using hc)
  have hn : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  refine ⟨σ, ?_⟩
  change 1 - ε ≤ (num good : ℝ) / (Nat.card ↥S : ℝ)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (le_div_iff₀ hn).2 (hT.trans hc')

theorem Matched.one (D : BiDist P) (hS : S.Nonempty) : Matched D S 1 0 := by
  let : Nonempty ↥S := hS.to_subtype
  refine ⟨Equiv.refl _, ?_⟩
  simp [D.refl, rate_true]

theorem Matched.inv (m : Matched D S g ε) : Matched D S g⁻¹ ε := by
  obtain ⟨σ,hs⟩ := m
  refine ⟨σ.symm, hs.trans_eq ?_⟩
  rw [← rate_comp_equiv σ (fun b : S ↦ D.d (g⁻¹ * (b:P)) (σ.symm b : P) ≤ ε)]
  exact rate_congr (fun b ↦ by simp only [Equiv.symm_apply_apply, D.inv_left])

theorem Matched.mul (mg : Matched D S g ε) (mh : Matched D S h η) : Matched D S (g*h) (ε+η) := by
  obtain ⟨σ,hσ⟩ := mg
  obtain ⟨τ,hτ⟩ := mh
  let A (b : ↥S) := D.d (h * (b:P)) (τ b : P) ≤ η
  let B (b : ↥S) := D.d (g * (b:P)) (σ b : P) ≤ ε
  have hs : 1 - ε ≤ rate (fun b ↦ B (τ b)) := by rwa [rate_comp_equiv τ B]
  have ht : 1 - η ≤ rate A := hτ
  refine ⟨τ.trans σ, le_trans ?_ (rate_mono (p := fun b ↦ A b ∧ B (τ b)) ?_)⟩
  · linarith [rate_and_ge A (fun b ↦ B (τ b))]
  · rintro b ⟨hb,hb'⟩
    have htri := D.tri (g*(h*(b:P))) (g*(τ b:P)) (σ (τ b) : P)
    rw [D.left] at htri
    change D.d ((g*h)*(b:P)) (σ (τ b):P) ≤ ε+η
    rw [mul_assoc]
    exact htri.trans ((add_le_add hb hb').trans_eq (add_comm η ε))

/-- Quantitative input, in the completed-matching form. See `PartialMatch.matched`. -/
structure Hyp (D : BiDist P) (S : Finset P) (δ : ℝ) : Prop where
  nonempty : S.Nonempty
  small : δ < 1/200
  sep : ∀ x y : S, x ≠ y → 1-δ ≤ D.d (x:P) (y:P)
  rows : ∀ x : S, Matched D S (x:P) δ

theorem Hyp.nonneg (H : Hyp D S δ) : 0 ≤ δ := by
  obtain ⟨x,hx⟩ := H.nonempty
  obtain ⟨σ,hs⟩ := H.rows ⟨x,hx⟩
  linarith [hs.trans (rate_le_one _)]

/-- Signed words and their ambient evaluations, with a length certificate. -/
inductive Word (S : Finset P) : ℕ → P → Prop where
  | one : Word S 0 1
  | pos (s : ↥S) : Word S 1 (s:P)
  | neg (s : ↥S) : Word S 1 (s:P)⁻¹
  | mul {m n : ℕ} {x y : P} : Word S m x → Word S n y → Word S (m+n) (x*y)

theorem Hyp.match_word (H : Hyp D S δ) {n : ℕ} (w : Word S n g) : Matched D S g (n*δ) := by
  induction w with
  | one => simpa using Matched.one D H.nonempty
  | pos s => simpa using H.rows s
  | neg s => simpa using (H.rows s).inv
  | mul _ _ i j => simpa only [Nat.cast_add, add_mul] using i.mul j

/-- The actual finite difference set `S*S⁻¹`. -/
noncomputable def diffs (S : Finset P) : Finset P := by
  classical exact (S ×ˢ S).image (fun z : P × P ↦ z.1 * z.2⁻¹)

theorem mem_diffs : g ∈ diffs S ↔ ∃ a b : S, g = (a:P) * (b:P)⁻¹ := by
  classical
  constructor
  · intro hg
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,rfl⟩
  · rintro ⟨a,b,rfl⟩
    exact Finset.mem_image.mpr ⟨((a:P),(b:P)),Finset.mem_product.mpr ⟨a.2,b.2⟩,rfl⟩

theorem word_diff (a : diffs S) : Word S 2 (a:P) := by
  obtain ⟨x,y,hxy⟩ := mem_diffs.mp a.2
  rw [hxy]; exact (Word.pos x).mul (Word.neg y)

theorem Matched.exists_round (m : Matched D S g ε) (he : ε < 1) :
    ∃ a : diffs S, D.d g (a:P) ≤ ε := by
  obtain ⟨σ,hs⟩ := m
  obtain ⟨b,hb⟩ := rate_pos_iff.mp ((sub_pos.mpr he).trans_le hs)
  exact ⟨⟨_,mem_diffs.mpr ⟨σ b,b,rfl⟩⟩, (D.to_diff g _ _).le.trans hb⟩

private theorem eight_bound (H : Hyp D S δ) {n : ℕ} (hn : n ≤ 8) : (n:ℝ)*δ ≤ 8*δ :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast hn) H.nonneg

theorem Hyp.round_word (H : Hyp D S δ) {n : ℕ} (w : Word S n g) (hn : n ≤ 8) :
    ∃ a : diffs S, D.d g (a:P) ≤ n*δ :=
  (H.match_word w).exists_round (by linarith [H.small, eight_bound H hn])

/-- At a common matched input, close translations have the *same* target in `S`. -/
theorem Hyp.gap_of_match (H : Hyp D S δ) (mg : Matched D S g ε) (mh : Matched D S h η)
    (hsize : ε+η < 1) (hclose : ε + D.d g h + η < 1-δ) : D.d g h ≤ ε+η := by
  obtain ⟨σ,hσ⟩ := mg
  obtain ⟨τ,hτ⟩ := mh
  let A (b : ↥S) := D.d (g * (b:P)) (σ b : P) ≤ ε
  let B (b : ↥S) := D.d (h * (b:P)) (τ b : P) ≤ η
  have hs : 1-ε ≤ rate A := hσ
  have ht : 1-η ≤ rate B := hτ
  have hpos : 0 < rate (fun b ↦ A b ∧ B b) := by linarith [rate_and_ge A B]
  obtain ⟨b,hb,hb'⟩ := rate_pos_iff.mp hpos
  change D.d (g*(b:P)) (σ b:P) ≤ ε at hb
  change D.d (h*(b:P)) (τ b:P) ≤ η at hb'
  have heq : σ b = τ b := by
    by_contra hne
    have hh := D.path3 (σ b) (g*(b:P)) (h*(b:P)) (τ b)
    rw [D.symm (σ b) (g*(b:P)), D.right] at hh
    linarith [H.sep _ _ hne]
  rw [heq] at hb
  have hh := D.tri (g*(b:P)) (τ b) (h*(b:P))
  rw [D.right, D.symm (τ b) (h*(b:P))] at hh
  exact hh.trans (add_le_add hb hb')

/-- Uniform half-radius gap for all pairs of signed words of length at most eight. -/
theorem Hyp.word_gap (H : Hyp D S δ) {m n : ℕ} (u : Word S m g) (v : Word S n h)
    (hm : m ≤ 8) (hn : n ≤ 8) (hd : D.d g h < 1/2) : D.d g h ≤ 16*δ := by
  have he := eight_bound H hm
  have hf := eight_bound H hn
  have hg := H.gap_of_match (H.match_word u) (H.match_word v) (by linarith [H.small])
    (by linarith [H.small])
  linarith

end Erdos713Partial.Prism.Repair
