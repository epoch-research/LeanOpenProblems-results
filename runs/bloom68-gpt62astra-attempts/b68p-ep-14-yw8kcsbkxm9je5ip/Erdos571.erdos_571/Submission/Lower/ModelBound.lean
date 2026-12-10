import Submission.Lower.Defs

/-! # From free function graphs to an extremal-number lower bound -/

namespace Erdos571.Alg

open Filter SimpleGraph

/-- There are two tagged copies of the full coordinate space. -/
theorem model_vertex_count (K : Type) [Fintype K] (u v : ℕ) :
    Fintype.card (Vert K u v) = 2 * (Fintype.card K) ^ (v + u) := by
  simp [Vert, Coord, two_mul]

/-- For each full left vertex and each free block of the right vertex, the
function prescribes exactly one edge, irrespective of its values. -/
theorem model_edge_count {K : Type} [Fintype K] {u v : ℕ}
    (F : (Inp u v → K) → Fin u → K) [Fintype (model F).edgeSet] :
    (model F).edgeFinset.card = (Fintype.card K) ^ (u + 2 * v) := by
  let right (x : Coord u v → K) (t : Fin v → K) : Coord u v → K :=
    Sum.elim t (F (Sum.elim x t))
  let edge (a : (Coord u v → K) × (Fin v → K)) : (model F).edgeSet :=
    ⟨s(.inl a.1, .inr (right a.1 a.2)), fun _ => rfl⟩
  have recover {x y : Coord u v → K} (h : (model F).Adj (.inl x) (.inr y)) :
      right x (y ∘ Sum.inl) = y := by
    funext j
    cases j with
    | inl j => rfl
    | inr i => exact (h i).symm
  have hb : Function.Bijective edge := by
    constructor
    · intro a b h
      have he := congrArg Subtype.val h
      simp [edge] at he
      exact Prod.ext he.1 (funext fun j => congrFun he.2 (.inl j))
    · rintro ⟨⟨x | y, z | w⟩, he⟩
      · exact False.elim he
      · refine ⟨(x, w ∘ Sum.inl), Subtype.ext ?_⟩
        change s(Sum.inl x, Sum.inr (right x (w ∘ Sum.inl))) = _
        rw [recover (x := x) (y := w) he]
      · refine ⟨(z, y ∘ Sum.inl), Subtype.ext ?_⟩
        change s(Sum.inl z, Sum.inr (right z (y ∘ Sum.inl))) = _
        rw [recover (x := z) (y := y) he]
        exact Sym2.eq_swap
      · exact False.elim he
  rw [edgeFinset_card, ← Fintype.card_of_bijective hb]
  simp only [Fintype.card_prod, Fintype.card_fun, Coord, Fintype.card_sum, Fintype.card_fin,
    ← pow_add]
  congr 1
  omega

/-- The endpoints of each copied edge lie in the old vertex set; if `H`
has no isolates, that accounts for every vertex of a putative copy. -/
private theorem free_map_of_no_isolates {A V W : Type*} {H : SimpleGraph A} {G : SimpleGraph V}
    (e : V ↪ W) (hni : ∀ a, ∃ b, H.Adj a b) (hf : H.Free G) : H.Free (G.map e) := by
  rintro ⟨c⟩
  have hr (a : A) : ∃ v, e v = c a := by
    obtain ⟨b, hab⟩ := hni a
    obtain ⟨v, _, _, hv, _⟩ := (map_adj e G _ _).mp (c.toHom.map_adj hab)
    exact ⟨v, hv⟩
  choose g hg using hr
  apply hf
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro a b hab
    apply (map_adj_apply (f := e)).mp
    simpa only [hg, Copy.toHom_apply] using c.toHom.map_adj hab
  · intro a b hab
    exact c.injective ((hg a).symm.trans ((congrArg e (show g a = g b from hab)).trans (hg b)))

private theorem padded_model_bound {K W : Type} [Fintype K] {H : SimpleGraph W}
    (hni : ∀ w, ∃ w', H.Adj w w') {u v n : ℕ} {F : (Inp u v → K) → Fin u → K}
    (hf : H.Free (model F)) (hfit : 2 * (Fintype.card K) ^ (v + u) ≤ n) :
    (Fintype.card K) ^ (u + 2 * v) ≤ extremalNumber n H := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Vert K u v) (β := Fin n)
    (by simpa only [model_vertex_count, Fintype.card_fin] using hfit)
  simpa only [card_edgeFinset_map, model_edge_count, Fintype.card_fin] using
    card_edgeFinset_le_extremalNumber (free_map_of_no_isolates e hni hf)

/-- The last geometric scale fitting on `n` vertices is within one factor
of `B` of the next scale. Its index eventually exceeds any given threshold. -/
private theorem geometric_scale {B : ℕ} (hB : 1 < B) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ ell : ℕ, L ≤ ell ∧ 2 * B ^ ell ≤ n ∧ n ≤ (2 * B) * B ^ ell := by
  filter_upwards [eventually_ge_atTop (2 * B ^ L)] with n hn
  have hL : B ^ L ≤ n / 2 := by omega
  have hpos : 0 < B ^ L := pow_pos (by omega) _
  let ell := Nat.log B (n / 2)
  refine ⟨ell, Nat.le_log_of_pow_le hB hL, ?_, ?_⟩
  · have h : B ^ ell ≤ n / 2 := Nat.pow_log_le_self B (by omega)
    omega
  · have h : n / 2 < B ^ (ell + 1) := Nat.lt_pow_succ_log_self hB _
    calc
      n ≤ B ^ (ell + 1) * 2 := ((Nat.div_lt_iff_lt_mul (by decide)).mp h).le
      _ = (2 * B) * B ^ ell := by rw [pow_succ]; ac_rfl

/-- Free models over all sufficiently large extensions of a fixed prime field
give the clean power lower bound for every sufficiently large vertex count. -/
theorem lower_of_models {W : Type} [Fintype W] (H : SimpleGraph W)
    (hni : ∀ w, ∃ w', H.Adj w w') (u v p : ℕ) (hu : 0 < u) (hp : p.Prime) [Fact p.Prime]
    (hmodel : ∀ᶠ ell : ℕ in Filter.atTop,
      ∃ F : (Inp u v → GaloisField p ell) → Fin u → GaloisField p ell, H.Free (model F)) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (n : ℝ) ^ (((2 : ℚ) - (u : ℚ) / ((v : ℚ) + u) : ℚ) : ℝ))
      (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ)) := by
  classical
  let b := v + u
  let B := p ^ b
  let α : ℝ := (((2 : ℚ) - (u : ℚ) / ((v : ℚ) + u) : ℚ) : ℝ)
  have hb : 0 < b := by dsimp [b]; omega
  have hB : 1 < B := Nat.one_lt_pow hb.ne' hp.one_lt
  have he : (b : ℝ) * α = ((u + 2 * v : ℕ) : ℝ) := by
    have hden : (v : ℝ) + u ≠ 0 := by exact_mod_cast hb.ne'
    dsimp [b, α]
    push_cast
    field_simp [hden]
    ring
  have hα : 0 ≤ α := nonneg_of_mul_nonneg_right (he ▸ Nat.cast_nonneg _) (by exact_mod_cast hb)
  obtain ⟨L, hL⟩ := eventually_atTop.mp hmodel
  apply Asymptotics.IsBigO.of_bound (((2 * B : ℕ) : ℝ) ^ α)
  filter_upwards [geometric_scale hB (L + 1)] with n hn
  obtain ⟨ell, hell, hfit, hcomp⟩ := hn
  obtain ⟨F, hf⟩ := hL ell (by omega)
  let : Fintype (GaloisField p ell) := Fintype.ofFinite _
  let q := p ^ ell
  have hq : Fintype.card (GaloisField p ell) = q :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p ell (by omega))
  have hdim : B ^ ell = q ^ b := pow_right_comm p b ell
  rw [hdim] at hfit hcomp
  have hedges : q ^ (u + 2 * v) ≤ extremalNumber n H := by
    rw [← hq] at hfit ⊢
    exact padded_model_bound hni hf hfit
  have hnq : (n : ℝ) ≤ ((2 * B : ℕ) : ℝ) * (q : ℝ) ^ b := by exact_mod_cast hcomp
  simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  calc
    (n : ℝ) ^ α ≤ (((2 * B : ℕ) : ℝ) * (q : ℝ) ^ b) ^ α :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hnq hα
    _ = ((2 * B : ℕ) : ℝ) ^ α * (q : ℝ) ^ (u + 2 * v) := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
        ← Real.rpow_natCast_mul (Nat.cast_nonneg _), he, Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hedges) (by positivity)

end Erdos571.Alg
