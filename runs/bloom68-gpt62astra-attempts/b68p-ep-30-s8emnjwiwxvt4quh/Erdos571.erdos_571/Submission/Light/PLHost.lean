import Submission.Construction.PBase

/-! # The ordered light-host quantifiers

A filter implementing the three nested threshold choices. Finite intersections give
simultaneous port estimates without exchanging the quantifiers on `ε` and `B`.
-/
namespace PP.PL
open Filter Finset SimpleGraph
noncomputable section
open Classical

structure Host (K : ℕ) where
  n : ℕ
  d : ℕ
  B : ℕ
  G : SimpleGraph (Fin n)
  col : Fin n → Bool
  b : Bool
  proper : Proper G col
  deg : ∀ v, G.degree v ≤ K*d

variable {K : ℕ}

def Host.Scale (w : Host K) (β C : ℝ) := C*(w.n:ℝ)^β ≤ w.d
def Host.Errors (w : Host K) (ε : ℝ) := ((badTwo w.G w.B).card:ℝ) ≤ ε*w.n*(w.d:ℝ)^2
def Host.Dense (w : Host K) (c : ℝ) := c*w.n*w.d ≤ w.G.edgeFinset.card

lemma Host.Scale.mono {w : Host K} {β C C' : ℝ} (h : w.Scale β C) (hc : C' ≤ C) : w.Scale β C' :=
  (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by positivity) _)).trans h
lemma Host.Errors.mono {w : Host K} {ε ε' : ℝ} (h : w.Errors ε) (he : ε ≤ ε') : w.Errors ε' :=
  h.trans (by gcongr)

/-- Notice that `ε` is a single number, not a function of the cap. -/
def regime (β : ℝ) (K : ℕ) : Filter (Host K) where
  sets := {s | ∃ ε : ℝ, 0<ε ∧ ∀ B : ℕ, ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ w : Host K,
    w.B=B → N ≤ w.n → w.Scale β C → w.Errors ε → w∈s}
  univ_sets := ⟨1,one_pos,fun _ => ⟨1,one_pos,0,by simp⟩⟩
  sets_of_superset := by
    rintro X Y ⟨ε,he,h⟩ hXY
    refine ⟨ε,he,fun B => ?_⟩
    obtain ⟨C,hC,N,hN⟩ := h B
    exact ⟨C,hC,N,fun w hB hn hs hb => hXY (hN w hB hn hs hb)⟩
  inter_sets := by
    rintro X Y ⟨ε,he,h⟩ ⟨ε',he',h'⟩
    refine ⟨min ε ε',lt_min he he',fun B => ?_⟩
    obtain ⟨C,hC,N,hN⟩ := h B
    obtain ⟨C',hC',N',hN'⟩ := h' B
    refine ⟨max C C',lt_max_of_lt_left hC,max N N',fun w hB hn hs hb => ?_⟩
    exact ⟨hN w hB ((le_max_left ..).trans hn) (hs.mono (le_max_left ..)) (hb.mono (min_le_left ..)),
      hN' w hB ((le_max_right ..).trans hn) (hs.mono (le_max_right ..)) (hb.mono (min_le_right ..))⟩

lemma eventually_scale (β : ℝ) (K : ℕ) (C : ℕ → ℝ) :
    ∀ᶠ w in regime β K, w.Scale β (C w.B) := by
  refine ⟨1,one_pos,fun B => ⟨max 1 (C B),by positivity,0,?_⟩⟩
  intro w hB _ h _
  change w.Scale β (C w.B)
  rw [hB]; exact h.mono (le_max_right ..)

lemma eventually_order (β : ℝ) (K : ℕ) (N : ℕ → ℕ) :
    ∀ᶠ w in regime β K, N w.B ≤ w.n :=
  ⟨1,one_pos,fun B => ⟨1,one_pos,N B,fun w h hn _ _ => show N w.B ≤ w.n from h.symm ▸ hn⟩⟩

lemma eventually_degree {β : ℝ} (hb : 0 ≤ β) (K : ℕ) (D : ℕ → ℕ) :
    ∀ᶠ w in regime β K, D w.B ≤ w.d := by
  filter_upwards [eventually_order β K (fun _ => 1),eventually_scale β K (fun B => (D B:ℝ))] with w hn hs
  have hn' : (1:ℝ) ≤ w.n := by exact_mod_cast hn
  exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg (D w.B)) (Real.one_le_rpow hn' hb)).trans hs

lemma eventually_error (β : ℝ) (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in regime β K, w.Errors ε := ⟨ε,he,fun _ => ⟨1,one_pos,0,fun _ _ _ _ h => h⟩⟩

lemma eventually_error_nat (β : ℝ) (K q : ℕ) :
    ∀ᶠ w in regime β K, q*(badTwo w.G w.B).card ≤ w.n*w.d^2 := by
  filter_upwards [eventually_error β K (ε := 1/((q:ℝ)+1)) (by positivity)] with w hw
  unfold Host.Errors at hw
  have hq : 0 < (q:ℝ)+1 := by positivity
  have h : ((badTwo w.G w.B).card:ℝ) ≤ (w.n*(w.d:ℝ)^2) / ((q:ℝ)+1) := by convert hw using 1; ring
  have := (le_div_iff₀ hq).mp h
  exact_mod_cast (show (q:ℝ)*(badTwo w.G w.B).card ≤ w.n*(w.d:ℝ)^2 by nlinarith)

/-- `LightBound` with finite-test intersection already built into the filter algebra. -/
theorem lightBound_iff (T : Page) (β : ℝ) : LightBound T β ↔
    ∀ t : ℕ, 0<t → ∀ K : ℕ, 1≤K → ∀ c : ℝ, 0<c → ∀ᶠ w in regime β K,
      w.Dense c → Oriented T t w.G w.col w.b := by
  constructor
  · intro hh t ht K hK c hc
    obtain ⟨ε,he,h⟩ := hh t ht K hK c hc
    refine ⟨ε,he,fun B => ?_⟩
    obtain ⟨C,hC,N,hN⟩ := h B
    refine ⟨C,hC,N,?_⟩
    intro w hB hn hs hba hden
    exact hN w.n hn w.d hs w.G w.col w.proper w.deg hden (hB ▸ hba) w.b
  · intro hh t ht K hK c hc
    obtain ⟨ε,he,h⟩ := hh t ht K hK c hc
    refine ⟨ε,he,fun B => ?_⟩
    obtain ⟨C,hC,N,hN⟩ := h B
    refine ⟨C,hC,N,?_⟩
    intro n hn d hd G col hp dg de er b
    exact hN ⟨n,d,B,G,col,b,hp,dg⟩ rfl hn hd er de

/-- At exponent equality it is the freely chosen *coefficient*, not a divergent
power of n, that finally overwhelms all cap-dependent constants. -/
theorem compare_scale {e p : ℕ} (he : 0 < e) {β : ℝ} (hp : (p:ℝ) ≤ β * e)
    (K q : ℕ) (A : ℕ → ℕ) : ∀ᶠ w in regime β K, (q*A w.B)*w.n^(p+1) < w.n*w.d^e := by
  filter_upwards [eventually_order β K (fun _ => 1), eventually_scale β K (fun B => (q*A B+1:ℕ))] with w hn hs
  have hn' : (1:ℝ) ≤ w.n := by exact_mod_cast hn
  let C := q*A w.B+1
  have hCpos : 0 < C := by dsimp [C]; omega
  have hC : (q*A w.B : ℕ) < C^e := (Nat.lt_succ_self _).trans_le (Nat.le_self_pow (by omega) _)
  have hβ : (w.n:ℝ)^p ≤ ((w.n:ℝ)^β)^e := by
    rw [← Real.rpow_natCast,← Real.rpow_natCast ((w.n:ℝ)^β),← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn' hp
  have hd : ((C:ℝ)*(w.n:ℝ)^β)^e ≤ (w.d:ℝ)^e := pow_le_pow_left₀ (by positivity) hs _
  rw [mul_pow] at hd
  have hh : (q*A w.B:ℝ)*(w.n:ℝ)^p < (w.d:ℝ)^e := calc
    _ < (C:ℝ)^e * (w.n:ℝ)^p := mul_lt_mul_of_pos_right (by exact_mod_cast hC) (by positivity)
    _ ≤ (C:ℝ)^e * ((w.n:ℝ)^β)^e := by gcongr
    _ ≤ _ := hd
  exact_mod_cast (show (q*A w.B:ℝ)*(w.n:ℝ)^(p+1) < w.n*(w.d:ℝ)^e by
    simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using mul_lt_mul_of_pos_left hh (show (0:ℝ)<w.n by linarith))

end
end PP.PL
