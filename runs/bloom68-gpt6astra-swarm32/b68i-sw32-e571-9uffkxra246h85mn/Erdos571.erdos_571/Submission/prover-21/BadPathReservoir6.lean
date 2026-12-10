import Submission.BadPathLocalization15
import Submission.DenseReservoir6

/-!
# Fixed-size reservoirs from bad admissible path mass

The coefficient and host-degree cutoff depend on a fixed first-side size `k`,
a positive mass fraction `ε`, and an upper bound `q` for `f (j - 1)` only.
In particular, neither constant depends on the current threshold `f j`.

We localize actual admissible paths, normalize the resulting row bounds, and
apply the fixed-side dense-relation lemma.  Strengthening the endpoint relation
by inequality makes the two reservoir sides disjoint without any extra
irreflexivity assumption.  Positive-length simple suffixes exclude the center
from the second side.
-/

namespace Erdos571.BadPathReservoir6

open Finset GoodPaths24 Support15

/-- Normalized density; `q` bounds only the preceding path threshold. -/
noncomputable def reservoirDensity (ε : ℝ) (q : ℕ) : ℝ :=
  ε / (2 * ((q : ℝ) + 1))

/-- The large-side coefficient, with the desired first-side size fixed in advance. -/
noncomputable def reservoirCoefficient (ε : ℝ) (q k : ℕ) : ℝ :=
  reservoirDensity ε q * (reservoirDensity ε q / 2) *
    (reservoirDensity ε q / 4) ^ k

lemma reservoirDensity_pos {ε : ℝ} (hε : 0 < ε) (q : ℕ) :
    0 < reservoirDensity ε q := by
  unfold reservoirDensity
  positivity

lemma reservoirDensity_le_one {ε : ℝ} (hε : ε ≤ 1) (q : ℕ) :
    reservoirDensity ε q ≤ 1 := by
  unfold reservoirDensity
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((q : ℝ) + 1))).mpr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith

lemma reservoirCoefficient_pos {ε : ℝ} (hε : 0 < ε) (q k : ℕ) :
    0 < reservoirCoefficient ε q k := by
  have hη := reservoirDensity_pos hε q
  unfold reservoirCoefficient
  positivity

variable {V : Type*} [Fintype V] [decV : DecidableEq V]

/-- A positive-length simple path never returns to its initial vertex. -/
lemma center_not_mem_reachablePathEndpoints (G : SimpleGraph V) {n : ℕ}
    (hn : 0 < n) (x : V) : x ∉ reachablePathEndpoints G n x := by
  intro hx
  obtain ⟨p, hp, hstart, hfinish⟩ := mem_reachablePathEndpoints.mp hx
  have h := congrArg Fin.val (hp.1 (hstart.trans hfinish.symm))
  simp only [Fin.val_zero, Fin.val_last] at h
  omega

open scoped Classical in
/-- Quantitative reservoir from actual admissible paths.  The bound `q` is allowed
instead of the exact preceding threshold, making independence from all later
thresholds explicit.  Both sides avoid the center and are disjoint. -/
theorem exists_admissible_reservoir_of_size (G : SimpleGraph V) (f : ℕ → ℕ)
    (j k q D : ℕ) (ε : ℝ) (hj : 2 ≤ j) (hε : 0 < ε) (hεone : ε ≤ 1)
    (hD : 1 ≤ D) (hmax : G.maxDegree ≤ D) (hprev : f (j - 1) ≤ q)
    (hsize : 16 * (k : ℝ) * ((q : ℝ) + 1) ≤ ε ^ 2 * (D : ℝ))
    (S : Finset (Fin (j + 1) → V)) (hS : S ⊆ admissibleSequences G f j)
    (hne : S.Nonempty)
    (hmass : ε * (Fintype.card V : ℝ) * (D : ℝ) ^ j ≤ (S.card : ℝ))
    (Rel : V → V → Prop) (hRel : ∀ p ∈ S, Rel (p 0) (p (Fin.last j))) :
    ∃ x : V, ∃ A ⊆ G.neighborFinset x,
      ∃ B ⊆ reachablePathEndpoints G (j - 1) x,
        A.card = k ∧
        reservoirCoefficient ε q k * (D : ℝ) ^ (j - 1) ≤ (B.card : ℝ) ∧
        (∀ a ∈ A, ∀ b ∈ B, Rel a b) ∧ Disjoint A B ∧ x ∉ A ∪ B := by
  classical
  cases Subsingleton.elim decV (Classical.decEq V)
  let R : V → V → Prop := fun a b => Rel a b ∧ a ≠ b
  let : DecidableRel R := fun a b => Classical.propDecidable (R a b)
  have hR : ∀ p ∈ S, R (p 0) (p (Fin.last j)) := by
    intro p hp
    refine ⟨hRel p hp, ?_⟩
    intro heq
    have h := congrArg Fin.val ((admissible_isPathSeq (hS hp)).1 heq)
    simp only [Fin.val_zero, Fin.val_last] at h
    omega
  obtain ⟨x, _hx, X, Y, hXne, _hYne, hXN, _hXstart, _hYimage, hYreach,
      hYupper, hXlarge, hrow⟩ :=
    exists_admissible_local_dense_relation G f D
      (fun v => (G.degree_le_maxDegree v).trans hmax) (by omega) S hS hne R hR
  let L : ℝ := (q : ℝ) + 1
  let η : ℝ := reservoirDensity ε q
  have hL : 0 < L := by dsimp [L]; positivity
  have htwoL : 0 < 2 * L := by positivity
  have hη : 0 < η := reservoirDensity_pos hε q
  have hηone : η ≤ 1 := reservoirDensity_le_one hεone q
  have hηcancel : η * (2 * L) = ε := div_mul_cancel₀ ε htwoL.ne'
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hN : (0 : ℝ) < Fintype.card V := by
    let : Nonempty V := ⟨x⟩
    exact_mod_cast Fintype.card_pos
  have hpow : 0 < (D : ℝ) ^ (j - 1) := pow_pos hDpos _
  have hexp : (D : ℝ) ^ j = (D : ℝ) ^ (j - 1) * D := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
  have hXlargeR : (S.card : ℝ) ≤
      2 * (Fintype.card V : ℝ) * (D : ℝ) ^ (j - 1) * X.card := by
    exact_mod_cast hXlarge
  have hXlower : ε * (D : ℝ) / 2 ≤ (X.card : ℝ) := by
    have hh : ε * (D : ℝ) ≤ 2 * (X.card : ℝ) := by
      apply (mul_le_mul_iff_right₀ (mul_pos hN hpow)).mp
      calc
        ((Fintype.card V : ℝ) * (D : ℝ) ^ (j - 1)) * (ε * (D : ℝ)) =
            ε * (Fintype.card V : ℝ) * (D : ℝ) ^ j := by rw [hexp]; ring
        _ ≤ (S.card : ℝ) := hmass
        _ ≤ 2 * (Fintype.card V : ℝ) * (D : ℝ) ^ (j - 1) * X.card := hXlargeR
        _ = ((Fintype.card V : ℝ) * (D : ℝ) ^ (j - 1)) * (2 * (X.card : ℝ)) := by ring
    linarith
  have hprevR : (f (j - 1) : ℝ) ≤ L := by
    have hh : (f (j - 1) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hprev
    dsimp [L]
    linarith
  have hrowLower : ∀ a ∈ X,
      η * (D : ℝ) ^ (j - 1) ≤ ((Y.filter fun b => R a b).card : ℝ) := by
    intro a ha
    have hrowR : (S.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) * (D : ℝ) *
        (f (j - 1) : ℝ) * (Y.filter fun b => R a b).card := by
      exact_mod_cast hrow a ha
    have hh : ε * (D : ℝ) ^ (j - 1) ≤
        (2 * L) * ((Y.filter fun b => R a b).card : ℝ) := by
      apply (mul_le_mul_iff_right₀ (mul_pos hN hDpos)).mp
      calc
        ((Fintype.card V : ℝ) * (D : ℝ)) * (ε * (D : ℝ) ^ (j - 1)) =
            ε * (Fintype.card V : ℝ) * (D : ℝ) ^ j := by rw [hexp]; ring
        _ ≤ (S.card : ℝ) := hmass
        _ ≤ 2 * (Fintype.card V : ℝ) * (D : ℝ) *
            (f (j - 1) : ℝ) * (Y.filter fun b => R a b).card := hrowR
        _ ≤ 2 * (Fintype.card V : ℝ) * (D : ℝ) *
            L * (Y.filter fun b => R a b).card := by gcongr
        _ = ((Fintype.card V : ℝ) * (D : ℝ)) *
            ((2 * L) * ((Y.filter fun b => R a b).card : ℝ)) := by ring
    apply (mul_le_mul_iff_left₀ htwoL).mp
    calc
      (η * (D : ℝ) ^ (j - 1)) * (2 * L) =
          (η * (2 * L)) * (D : ℝ) ^ (j - 1) := by ring
      _ = ε * (D : ℝ) ^ (j - 1) := by rw [hηcancel]
      _ ≤ (2 * L) * ((Y.filter fun b => R a b).card : ℝ) := hh
      _ = ((Y.filter fun b => R a b).card : ℝ) * (2 * L) := by ring
  have hYlower : η * (D : ℝ) ^ (j - 1) ≤ (Y.card : ℝ) := by
    obtain ⟨a, ha⟩ := hXne
    exact (hrowLower a ha).trans
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset (fun b => R a b) Y))
  have hYupperR : (Y.card : ℝ) ≤ (D : ℝ) ^ (j - 1) := by exact_mod_cast hYupper
  have hrows : ∀ a ∈ X, η * (Y.card : ℝ) ≤ ((Y.filter fun b => R a b).card : ℝ) := by
    intro a ha
    exact (mul_le_mul_of_nonneg_left hYupperR hη.le).trans (hrowLower a ha)
  have hsmall : 4 * (k : ℝ) ≤ η * (X.card : ℝ) := by
    apply (mul_le_mul_iff_left₀ htwoL).mp
    calc
      (4 * (k : ℝ)) * (2 * L) ≤ ε * (ε * (D : ℝ) / 2) := by
        dsimp [L]
        nlinarith only [hsize]
      _ ≤ ε * (X.card : ℝ) := mul_le_mul_of_nonneg_left hXlower hε.le
      _ = (η * (2 * L)) * (X.card : ℝ) := by rw [hηcancel]
      _ = (η * (X.card : ℝ)) * (2 * L) := by ring
  have hdouble : (∑ a ∈ X, (Y.filter fun b => R a b).card) =
      ∑ b ∈ Y, (X.filter fun a => R a b).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hdoubleR : (∑ a ∈ X, ((Y.filter fun b => R a b).card : ℝ)) =
      ∑ b ∈ Y, ((X.filter fun a => R a b).card : ℝ) := by exact_mod_cast hdouble
  have hnorm : η * (X.card : ℝ) * Y.card ≤
      ∑ b ∈ Y, ((X.filter fun a => R a b).card : ℝ) := by
    rw [← hdoubleR]
    calc
      η * (X.card : ℝ) * Y.card = ∑ _a ∈ X, η * (Y.card : ℝ) := by simp; ring
      _ ≤ ∑ a ∈ X, ((Y.filter fun b => R a b).card : ℝ) :=
        Finset.sum_le_sum hrows
  obtain ⟨A, hAX, B, hBY, hAk, hBlarge, hcomplete⟩ :=
    DenseReservoir.exists_dense_reservoir X Y R k hXne hη hηone hsmall hnorm
  have hAN : A ⊆ G.neighborFinset x := by
    intro a ha
    exact (G.mem_neighborFinset x a).mpr (hXN (hAX ha))
  have hBreach : B ⊆ reachablePathEndpoints G (j - 1) x := hBY.trans hYreach
  refine ⟨x, A, hAN, B, hBreach, hAk, ?_, ?_, ?_, ?_⟩
  · calc
      reservoirCoefficient ε q k * (D : ℝ) ^ (j - 1) =
          ((η / 2) * (η / 4) ^ k) * (η * (D : ℝ) ^ (j - 1)) := by
            dsimp [reservoirCoefficient, η]
            ring
      _ ≤ ((η / 2) * (η / 4) ^ k) * (Y.card : ℝ) :=
        mul_le_mul_of_nonneg_left hYlower (by positivity)
      _ ≤ (B.card : ℝ) := hBlarge
  · intro a ha b hb
    exact (hcomplete a ha b hb).1
  · exact Finset.disjoint_left.mpr (fun a ha hb => (hcomplete a ha a hb).2 rfl)
  · intro hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (hAN hxA))
    · exact center_not_mem_reachablePathEndpoints G (by omega) x (hBreach hxB)

open scoped Classical in
/-- Direct bad-admissible mass interface, with the exact preceding threshold. -/
theorem exists_bad_reservoir_of_size (G : SimpleGraph V) (f : ℕ → ℕ)
    (j k D : ℕ) (ε : ℝ) (hj : 2 ≤ j) (hε : 0 < ε) (hεone : ε ≤ 1)
    (hD : 1 ≤ D) (hmax : G.maxDegree ≤ D)
    (hsize : 16 * (k : ℝ) * ((f (j - 1) : ℝ) + 1) ≤ ε ^ 2 * (D : ℝ))
    (S : Finset (Fin (j + 1) → V))
    (hS : S ⊆ admissibleSequences G f j \ goodSequences G f j) (hne : S.Nonempty)
    (hmass : ε * (Fintype.card V : ℝ) * (D : ℝ) ^ j ≤ (S.card : ℝ))
    (Rel : V → V → Prop) (hRel : ∀ p ∈ S, Rel (p 0) (p (Fin.last j))) :
    ∃ x : V, ∃ A ⊆ G.neighborFinset x,
      ∃ B ⊆ reachablePathEndpoints G (j - 1) x,
        A.card = k ∧
        reservoirCoefficient ε (f (j - 1)) k * (D : ℝ) ^ (j - 1) ≤ (B.card : ℝ) ∧
        (∀ a ∈ A, ∀ b ∈ B, Rel a b) ∧ Disjoint A B ∧ x ∉ A ∪ B := by
  classical
  exact exists_admissible_reservoir_of_size G f j k (f (j - 1)) D ε hj hε hεone
    hD hmax le_rfl hsize S (fun _ hp => (Finset.mem_sdiff.mp (hS hp)).1) hne hmass Rel hRel

universe u

open scoped Classical in
/-- Uniform bad-path reservoir constants.  The first-side size `k` is fixed
before `γ` and `D₀` are chosen.  These constants are uniform over all finite
hosts, all endpoint relations, and all threshold functions with
`f (j - 1) ≤ q`; in particular the current value `f j` is unrestricted. -/
theorem exists_uniform_bad_reservoir (j k q : ℕ) (ε : ℝ)
    (hj : 2 ≤ j) (hε : 0 < ε) (hεone : ε ≤ 1) :
    ∃ γ > 0, ∃ D₀ : ℕ, 1 ≤ D₀ ∧
      ∀ (W : Type u) [Fintype W] [DecidableEq W]
        (G : SimpleGraph W) (f : ℕ → ℕ), f (j - 1) ≤ q →
        ∀ D : ℕ, D₀ ≤ D → G.maxDegree ≤ D →
        ∀ S : Finset (Fin (j + 1) → W),
          S ⊆ admissibleSequences G f j \ goodSequences G f j → S.Nonempty →
          ε * (Fintype.card W : ℝ) * (D : ℝ) ^ j ≤ (S.card : ℝ) →
          ∀ Rel : W → W → Prop, (∀ p ∈ S, Rel (p 0) (p (Fin.last j))) →
            ∃ x : W, ∃ A ⊆ G.neighborFinset x,
              ∃ B ⊆ reachablePathEndpoints G (j - 1) x,
                A.card = k ∧ γ * (D : ℝ) ^ (j - 1) ≤ (B.card : ℝ) ∧
                (∀ a ∈ A, ∀ b ∈ B, Rel a b) ∧ Disjoint A B ∧ x ∉ A ∪ B := by
  classical
  obtain ⟨d₀, hd₀⟩ := exists_nat_ge (16 * (k : ℝ) * ((q : ℝ) + 1) / ε ^ 2)
  refine ⟨reservoirCoefficient ε q k, reservoirCoefficient_pos hε q k,
    max 1 d₀, le_max_left _ _, ?_⟩
  intro W _ _ G f hprev D hD hmax S hS hne hmass Rel hRel
  have hDone : 1 ≤ D := (le_max_left 1 d₀).trans hD
  have hd₀D : (d₀ : ℝ) ≤ (D : ℝ) := by exact_mod_cast (le_max_right 1 d₀).trans hD
  have hsize : 16 * (k : ℝ) * ((q : ℝ) + 1) ≤ ε ^ 2 * (D : ℝ) := by
    have hh := (div_le_iff₀ (sq_pos_of_pos hε)).mp (hd₀.trans hd₀D)
    simpa only [mul_comm] using hh
  exact exists_admissible_reservoir_of_size G f j k q D ε hj hε hεone
    hDone hmax hprev hsize S (fun _ hp => (Finset.mem_sdiff.mp (hS hp)).1)
    hne hmass Rel hRel

end Erdos571.BadPathReservoir6
