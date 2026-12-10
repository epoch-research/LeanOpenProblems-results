import Submission.Compiler713.Clipping

/-! # Smooth minimum-degree extraction on a prescribed order window

Clip one exact extremizer at order `q`, then prune inside the clip using the score
`e - 3.9 * √q * m`. An induced subgraph of least order whose score is at least
the initial score cannot lose a low-degree vertex: the smooth upper bound keeps
it at least one vertex inside the order window. The slope margin also preserves
the target edge density **to arbitrary accuracy**, without a second clip.
-/

open Filter SimpleGraph
open scoped Classical

namespace Compiler713.Clipping

universe u

/-- Deleting one vertex and relabelling onto the standard finite type. -/
private theorem delete_vertex_fin {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) :
    ∃ H : SimpleGraph (Fin (m-1)), Nonempty (H ↪g G) ∧
      H.edgeFinset.card + G.degree v = G.edgeFinset.card := by
  classical
  let T : Set (Fin m) := {v}ᶜ
  let K := G.induce T
  have hT : Fintype.card T = m - 1 := by
    dsimp only [T]; rw [Fintype.card_compl_set, Fintype.card_fin, Fintype.card_unique]
  let i := K.overFinIso hT
  refine ⟨K.overFin hT, ⟨(Embedding.induce T).comp i.symm.toEmbedding⟩, ?_⟩
  rw [← i.card_edgeFinset_eq]
  change (G.induce {v}ᶜ).edgeFinset.card + G.degree v = _
  rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet,
    Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)]

/-- Keep an induced subgraph of least order whose score `e - L*m` is at least
that of the whole graph. If every such subgraph is one vertex inside the
order window, erasing a vertex of degree less than `L` contradicts minimality. -/
private theorem prune_induced {q : ℕ} (J : SimpleGraph (Fin q)) {a L : ℝ}
    (ha : a ≤ (q : ℝ))
    (interior : ∀ (m : ℕ) (G : SimpleGraph (Fin m)), (G ↪g J) → a ≤ (m : ℝ) → m ≤ q →
      (J.edgeFinset.card : ℝ) - L*((q:ℝ)-m) ≤ G.edgeFinset.card → a + 1 ≤ (m : ℝ)) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)), Nonempty (G ↪g J) ∧ a ≤ (m : ℝ) ∧ m ≤ q ∧
      (∀ v, L ≤ (G.degree v : ℝ)) ∧ (J.edgeFinset.card : ℝ) - L*((q:ℝ)-m) ≤ G.edgeFinset.card := by
  classical
  let P (m : ℕ) : Prop := a ≤ (m : ℝ) ∧ ∃ G : SimpleGraph (Fin m), Nonempty (G ↪g J) ∧
    (J.edgeFinset.card : ℝ) - L*((q:ℝ)-m) ≤ G.edgeFinset.card
  have start : P q := ⟨ha, J, ⟨Embedding.refl⟩, by simp⟩
  have ex : ∃ m, P m := ⟨q, start⟩
  let m := Nat.find ex
  have hmq : m ≤ q := Nat.find_min' ex start
  obtain ⟨ham, G, ⟨i⟩, score⟩ : P m := Nat.find_spec ex
  refine ⟨m, G, ⟨i⟩, ham, hmq, ?_, score⟩
  intro v
  by_contra! bad
  obtain ⟨H, ⟨j⟩, heq⟩ := delete_vertex_fin G v
  have hmpos : 1 ≤ m := Nat.zero_lt_of_lt v.isLt
  have hsub : ((m - 1 : ℕ) : ℝ) = (m:ℝ) - 1 := by rw [Nat.cast_sub hmpos, Nat.cast_one]
  apply Nat.find_min ex (show m - 1 < m by omega)
  refine ⟨?_, H, ⟨i.comp j⟩, ?_⟩
  · rw [hsub]; linarith only [interior m G i ham hmq score]
  · have he : (H.edgeFinset.card : ℝ) + G.degree v = G.edgeFinset.card := by exact_mod_cast heq
    rw [hsub]; linarith only [bad, score, he]

private theorem three_halves_eq {x : ℝ} (hx : 0 ≤ x) : x ^ (3/2:ℝ) = x * Real.sqrt x := by
  rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

/-- The root changes by a factor of at most `1/0.999` on our window. -/
private theorem root_window {x y : ℝ} (hx : 0 ≤ x) (hy : 0.999*x ≤ y) :
    0.999 * Real.sqrt x ≤ Real.sqrt y := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hx]
  linarith

/-- Secant-slope bound for `c*x^(3/2)`, uniform in `c` above the peak
coefficient. The tangent bound at the left endpoint costs no division. -/
private theorem slope_window {x y c : ℝ} (hx : 0 ≤ x) (hy : 0.999*x ≤ y) (hyx : y ≤ x)
    (hc : Real.sqrt 28 / 2 ≤ c) :
    3.94*Real.sqrt x*(x-y) ≤ c*(x*Real.sqrt x-y*Real.sqrt y) := by
  have hy₀ : 0 ≤ y := by linarith
  have hsx := Real.sq_sqrt hx
  have hsy := Real.sq_sqrt hy₀
  have hx₀ := Real.sqrt_nonneg x
  have hy₁ := Real.sqrt_nonneg y
  have h28 : (5.28:ℝ) ≤ Real.sqrt 28 := Real.le_sqrt_of_sq_le (by norm_num)
  have hc' : 2.64 ≤ c := by linarith
  have tangent : 1.5*Real.sqrt y*(x-y) ≤ x*Real.sqrt x-y*Real.sqrt y := by
    rw [← hsx, ← hsy, Real.sqrt_sq hx₀, Real.sqrt_sq hy₁]
    nlinarith only [mul_nonneg (sq_nonneg (Real.sqrt x - Real.sqrt y))
      (show 0 ≤ 2*Real.sqrt x+Real.sqrt y by linarith)]
  have mono : y*Real.sqrt y ≤ x*Real.sqrt x :=
    mul_le_mul hyx (Real.sqrt_le_sqrt hyx) hy₁ hx
  calc
    _ ≤ 2.64 * (1.5*Real.sqrt y*(x-y)) := by
      have hcoef : 3.94*Real.sqrt x ≤ 2.64*(1.5*Real.sqrt y) := by
        linarith only [root_window hx hy, hx₀]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hyx)
    _ ≤ 2.64*(x*Real.sqrt x-y*Real.sqrt y) := mul_le_mul_of_nonneg_left tangent (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr mono)

/-- No induced subgraph with competitive score can be at the lower boundary. -/
private theorem score_interior {x y c η j e : ℝ} (hx : 2000 ≤ x) (hy : 0.999*x ≤ y) (hyx : y ≤ x)
    (hc : Real.sqrt 28 / 2 ≤ c) (hη : 0 ≤ η) (hη' : η ≤ 0.00000001)
    (base : (c-2*η)*(x*Real.sqrt x) ≤ j)
    (score : j-3.9*Real.sqrt x*(x-y) ≤ e)
    (upper : e ≤ (c+η)*(y*Real.sqrt y)) : 0.999*x + 1 ≤ y := by
  have hx₀ : 0 < x := by linarith
  have mono : y*Real.sqrt y ≤ x*Real.sqrt x :=
    mul_le_mul hyx (Real.sqrt_le_sqrt hyx) (Real.sqrt_nonneg _) hx₀.le
  have gap : (3.94-3.9)*(x-y) ≤ 3*η*x := by
    apply le_of_mul_le_mul_right (a := Real.sqrt x) _ (Real.sqrt_pos.2 hx₀)
    linarith only [slope_window hx₀.le hy hyx hc, base, score, upper,
      mul_le_mul_of_nonneg_left mono hη]
  linarith only [gap, mul_le_mul_of_nonneg_right hη' hx₀.le, hx]

/-- Since the secant slope exceeds the penalty, the full-graph error remains
an additive error on the smaller graph, not a fixed relative window loss. -/
private theorem score_density {x y c η j e τ : ℝ} (hx : 0 ≤ x) (hy : 0.999*x ≤ y) (hyx : y ≤ x)
    (hc : Real.sqrt 28 / 2 ≤ c) (hη : 0 ≤ η) (hητ : η ≤ τ/100) (hτ : 0 < τ)
    (base : (c-2*η)*(x*Real.sqrt x) ≤ j) (score : j-3.9*Real.sqrt x*(x-y) ≤ e) :
    (1-τ)*y*Real.sqrt (28*y) ≤ 2*e := by
  have hy₀ : 0 ≤ y := by linarith
  have root := root_window hx hy
  have hx' : x ≤ 2*y := by linarith
  have hsx' : Real.sqrt x ≤ 2*Real.sqrt y := by linarith [Real.sqrt_nonneg x]
  have rel : x*Real.sqrt x ≤ 4*(y*Real.sqrt y) := by
    calc
      _ ≤ (2*y)*(2*Real.sqrt y) := mul_le_mul hx' hsx' (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hs := slope_window hx hy hyx hc
  have hd := mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr hyx)
  have hb : (c-8*η)*(y*Real.sqrt y) ≤ e := by
    linarith only [base, score, hs, hd, mul_le_mul_of_nonneg_left rel hη]
  have h28 : (1:ℝ) ≤ Real.sqrt 28 := Real.le_sqrt_of_sq_le (by norm_num)
  have hcoef : (1-τ)*Real.sqrt 28 ≤ 2*(c-8*η) := by
    linarith only [hc, hητ, hτ, mul_le_mul_of_nonneg_left h28 hτ.le]
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 28)]
  linarith only [hb, mul_le_mul_of_nonneg_right hcoef (show 0 ≤ y*Real.sqrt y by positivity)]

/-- Given a smooth `3/2` law at or above `√28/2`, extract, at **every** large
prescribed order `q`, an `F`-free graph of order in `[0.999*q,q]`. The uniform
upper degree multiplier is chosen before the order cutoff. Both degree bounds
and the volume target refer to the extracted order, not the starting order. -/
theorem exists_pruned_midpoint {X : Type u} {F : SimpleGraph X} {C c : ℝ}
    (hne : F ≠ ⊥) (hp : PowerBound F C (3/2)) (hc : Real.sqrt 28 / 2 ≤ c)
    (smooth : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (c-ε)*(n:ℝ)^(3/2:ℝ) ≤ (extremalNumber n F : ℝ) ∧
      (extremalNumber n F : ℝ) ≤ (c+ε)*(n:ℝ)^(3/2:ℝ))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      ∃ m : ℕ, 0.999*(q:ℝ) ≤ (m:ℝ) ∧ m ≤ q ∧ ∃ G : SimpleGraph (Fin m),
        F.Free G ∧ (∀ x, (G.degree x:ℝ) ≤ D*Real.sqrt m ∧ 15*(m:ℝ) ≤ (G.degree x:ℝ)^2) ∧
        (1-τ)*(m:ℝ)*Real.sqrt (28*(m:ℝ)) ≤ 2*(G.edgeFinset.card:ℝ) := by
  classical
  let η := min (τ/200) (1/200000000)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hητ : η ≤ τ/100 := (min_le_left ..).trans (by linarith)
  have hη' : η ≤ 0.00000001 := (min_le_right ..).trans (by norm_num)
  obtain ⟨D, hD, clipBound⟩ := exists_clip.{u,0} hp le_rfl (by norm_num) hη
  obtain ⟨K, hK⟩ := eventually_atTop.1 (smooth η hη)
  refine ⟨2*D, by linarith, max 2000 (2*K), ?_⟩
  intro q hlarge
  have hq : (2000:ℝ) ≤ q := by exact_mod_cast (le_trans (le_max_left ..) hlarge : 2000 ≤ q)
  have hKq : (2:ℝ)*K ≤ q := by exact_mod_cast (le_trans (le_max_right ..) hlarge : 2*K ≤ q)
  have hq₀ : 0 ≤ (q:ℝ) := Nat.cast_nonneg _
  have window_large (m : ℕ) (hm : 0.999*(q:ℝ) ≤ m) : K ≤ m := by
    exact_mod_cast (show (K:ℝ) ≤ m by linarith only [hm, hKq, hq₀])
  have hwq : 0.999*(q:ℝ) ≤ q := by linarith
  obtain ⟨A, dec, hA⟩ := exists_isExtremal_free (V := Fin q) hne
  let _ : DecidableRel A.Adj := dec
  obtain ⟨hfree, heA⟩ := isExtremal_free_iff.mp hA
  let J := clip A D
  obtain ⟨freeJ, capJ, lossJ⟩ := clipBound (Fin q) A hfree
  have cap : (J.maxDegree:ℝ) ≤ D*Real.sqrt q := by
    simpa only [J, Fintype.card_fin, show (3:ℝ)/2 - 1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow] using capJ
  have loss : (extremalNumber q F:ℝ) - (J.edgeFinset.card:ℝ) ≤ η*((q:ℝ)*Real.sqrt q) := by
    simpa only [J, heA, Fintype.card_fin, three_halves_eq hq₀] using lossJ
  have base : (c-2*η)*((q:ℝ)*Real.sqrt q) ≤ (J.edgeFinset.card:ℝ) := by
    have h := (hK q (window_large q hwq)).1
    rw [three_halves_eq hq₀] at h
    linarith only [h, loss]
  have inheritFree {m : ℕ} {G : SimpleGraph (Fin m)} (i : G ↪g J) : F.Free G :=
    fun f ↦ freeJ (f.trans ⟨i.toCopy⟩)
  obtain ⟨m, G, ⟨i⟩, hw, hmq, hmin, score⟩ := prune_induced J (L := 3.9*Real.sqrt q) hwq (by
    intro m G i hw hmq score
    have he : G.edgeFinset.card ≤ extremalNumber m F := by
      simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber (inheritFree i)
    have upper := (hK m (window_large m hw)).2
    rw [three_halves_eq (Nat.cast_nonneg m)] at upper
    exact score_interior hq hw (by exact_mod_cast hmq) hc hη.le hη' base score
      ((Nat.cast_le.mpr he).trans upper))
  have hmqR : (m:ℝ) ≤ q := by exact_mod_cast hmq
  refine ⟨m, hw, hmq, G, inheritFree i, ?_, score_density hq₀ hw hmqR hc hη.le hητ hτ base score⟩
  intro x
  constructor
  · have hs : Real.sqrt q ≤ 2*Real.sqrt m := by linarith [root_window hq₀ hw, Real.sqrt_nonneg q]
    calc
      (G.degree x:ℝ) ≤ J.maxDegree := by
        exact_mod_cast (G.degree_le_maxDegree x).trans i.toCopy.maxDegree_mono
      _ ≤ D*Real.sqrt q := cap
      _ ≤ D*(2*Real.sqrt m) := mul_le_mul_of_nonneg_left hs (by linarith)
      _ = _ := by ring
  · apply le_trans _ ((sq_le_sq₀ (by positivity) (Nat.cast_nonneg (G.degree x))).mpr (hmin x))
    rw [mul_pow, Real.sq_sqrt hq₀]
    linarith

end Compiler713.Clipping
