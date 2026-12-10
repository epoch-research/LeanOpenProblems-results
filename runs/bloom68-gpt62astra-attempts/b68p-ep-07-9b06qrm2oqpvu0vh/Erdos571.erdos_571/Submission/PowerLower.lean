import Submission.PowerAvoid
import Submission.PowerDensity

/-! # The extremal lower bound for powers of finite edge patterns

To pass from a field host to an arbitrary sufficiently large vertex count, we pad
by isolated vertices. For each fixed power we take the field large enough that
the original host has room even for the isolated vertices of the power.
-/

namespace Power571
open SimpleGraph Filter

/-- Padding preserves freeness once the original host has room for all vertices of `H`.
Only the images of vertices on edges are forced by pulling back a padded copy. -/
private lemma free_map_of_card_le {V W U : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V ↪ U)
    (hcard : Fintype.card W ≤ Fintype.card V) (hf : H.Free G) : H.Free (G.map e) := by
  classical
  rintro ⟨f⟩
  have hlift (x : H.support) : ∃ v, e v = f x.val := by
    obtain ⟨y, hxy⟩ := H.mem_support.mp x.property
    obtain ⟨v, _, _, hv, _⟩ := (map_adj e G _ _).mp (f.toHom.map_adj hxy)
    exact ⟨v, hv⟩
  choose g hg using hlift
  have hginj : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply f.injective
    exact (hg x).symm.trans ((congrArg e h).trans (hg y))
  -- Start with any injection of the entire vertex set, then permute the host to
  -- make this injection agree with the pullback on the support.
  obtain ⟨i⟩ : Nonempty (W ↪ V) := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun x : H.support => i x.val) g (i.injective.comp Subtype.val_injective) hginj
  have hfix (x : W) (hx : x ∈ H.support) : e (σ (i x)) = f x :=
    (congrArg e (hσ ⟨x, hx⟩)).trans (hg ⟨x, hx⟩)
  refine hf ⟨⟨⟨fun x => σ (i x), ?_⟩, σ.injective.comp i.injective⟩⟩
  intro x y hxy
  apply (map_adj_apply (G := G) (f := e)).mp
  rw [hfix x hxy.mem_support_left, hfix y hxy.mem_support_right]
  exact f.toHom.map_adj hxy

private lemma incidence_bound {W : Type*} [Fintype W] {H : SimpleGraph W} {b n : ℕ}
    {K : Type} [Fintype K] (E : (Fin b → K) → (Fin b → K) → Prop)
    (hfree : H.Free (BicliqueLower571.host E)) (hW : Fintype.card W ≤ 2 * (Fintype.card K) ^ b)
    (hn : 2 * (Fintype.card K) ^ b ≤ n) :
    AlgebraicLower571.edgeCount E ≤ extremalNumber n H := by
  classical
  rw [← BicliqueLower571.card_field_vertices] at hW hn
  obtain ⟨e⟩ : Nonempty (((Fin b → K) ⊕ (Fin b → K)) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  have h := free_map_of_card_le e hW hfree
  calc
    _ = (BicliqueLower571.host E).edgeFinset.card := (BicliqueLower571.card_edgeFinset_host E).symm
    _ = ((BicliqueLower571.host E).map e).edgeFinset.card := (card_edgeFinset_map ..).symm
    _ ≤ _ := by simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber h

private lemma exists_scale {b Q₀ n : ℕ} (hb : 0 < b) (hn : 2 * (2 ^ b) ^ (Q₀ + 1) ≤ n) :
    ∃ j : ℕ, j ≠ 0 ∧ Q₀ ≤ 2 ^ j ∧ 2 * (2 ^ j) ^ b ≤ n ∧ n ≤ (2 * 2 ^ b) * (2 ^ j) ^ b := by
  let B := 2 ^ b
  have hB : 1 < B := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hb.ne'
  let j := Nat.log B (n / 2)
  have hstart : B ^ (Q₀ + 1) ≤ n / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by
    simpa only [Nat.mul_comm _ 2] using hn)
  have hj : Q₀ + 1 ≤ j := Nat.le_log_of_pow_le hB hstart
  have hpos : 0 < B ^ (Q₀ + 1) := pow_pos (by omega) _
  have hlo : B ^ j ≤ n / 2 := Nat.pow_log_le_self B (by omega)
  have hhi : n / 2 < B ^ (j + 1) := Nat.lt_pow_succ_log_self hB _
  rw [pow_succ] at hhi
  have hpow : B ^ j = (2 ^ j) ^ b := pow_right_comm 2 b j
  refine ⟨j, by omega, (show Q₀ ≤ j by omega).trans Nat.lt_two_pow_self.le, ?_, ?_⟩
  · rw [← hpow]; omega
  · change n ≤ (2 * B) * (2 ^ j) ^ b
    rw [← hpow, Nat.mul_right_comm, Nat.mul_assoc]; omega

/-- For every sufficiently large power of the pattern, its extremal number is at least
of order `n^(2-a/b)`. Neither balance nor absence of isolated vertices is required. -/
theorem Pattern.lower {r a b : ℕ} (P : Pattern r a b) (ha : 0 < a) (hab : a < b) :
    ∃ t₀ ≥ 1, ∀ t ≥ t₀,
      Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / (b : ℝ)))
        (fun n : ℕ => (extremalNumber n (P.power t) : ℝ)) := by
  obtain ⟨t₀, hpos, B, hB, hfree⟩ := P.generic_avoidance_all ha
  have hd : 1 ≤ b * (b*r+1) := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨Q, hdense⟩ := generic_density hab hd B hB
  refine ⟨t₀, hpos, ?_⟩
  intro t ht
  let Q₀ := max Q (Fintype.card (PowerV r a t))
  let p := 2 - (a : ℝ) / (b : ℝ)
  let C : ℕ := 2 * 2 ^ b
  refine Asymptotics.isBigO_iff.mpr ⟨(C : ℝ)^p * 2,
    (eventually_ge_atTop (2 * (2 ^ b) ^ (Q₀ + 1))).mono ?_⟩
  intro n hn
  obtain ⟨j, hj, hQ₀, hfit, hnear⟩ := exists_scale (ha.trans hab) hn
  obtain ⟨hQ, hW⟩ := max_le_iff.mp hQ₀
  let K := GaloisField 2 j
  let : Fintype K := Fintype.ofFinite K
  let q : ℕ := 2 ^ j
  have hcard : Fintype.card K = q := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 j hj]
  obtain ⟨c,hc,hcount⟩ := hdense K (by rwa [hcard])
  have hhost : Fintype.card (PowerV r a t) ≤ 2 * (Fintype.card K) ^ b := by
    rw [hcard]
    calc
      Fintype.card (PowerV r a t) ≤ q := hW
      _ ≤ q ^ b := Nat.le_self_pow (by omega) _
      _ ≤ 2 * q ^ b := by omega
  have hlo := incidence_bound (n := n) (tests c) (hfree t ht K c hc) hhost (by rwa [hcard])
  have H := hcount.trans (Nat.mul_le_mul_left 2 hlo)
  rw [hcard] at H
  have hnR : (n : ℝ) ≤ (C : ℝ) * (q : ℝ) ^ b := by exact_mod_cast hnear
  have hqR : (q : ℝ) ^ (2*b-a) ≤ 2 * (extremalNumber n (P.power t) : ℝ) := by exact_mod_cast H
  have hbR : 0 < (b : ℝ) := by exact_mod_cast (ha.trans hab)
  have hp : 0 ≤ p := by
    have h : (a : ℝ) / b < 1 := (div_lt_one hbR).mpr (by exact_mod_cast hab)
    dsimp [p]; linarith
  have he : (b : ℝ) * p = ((2*b-a : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : a ≤ 2*b)]
    dsimp [p]; push_cast; field_simp [hbR.ne']
  simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  calc (n : ℝ)^p ≤ ((C : ℝ) * (q : ℝ)^b)^p := Real.rpow_le_rpow (Nat.cast_nonneg _) hnR hp
    _ = (C : ℝ)^p * (q : ℝ)^(2*b-a) := by rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
      ← Real.rpow_natCast_mul (Nat.cast_nonneg _), he, Real.rpow_natCast]
    _ ≤ (C : ℝ)^p * (2 * (extremalNumber n (P.power t) : ℝ)) :=
      mul_le_mul_of_nonneg_left hqR (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := (mul_assoc ..).symm

end Power571
