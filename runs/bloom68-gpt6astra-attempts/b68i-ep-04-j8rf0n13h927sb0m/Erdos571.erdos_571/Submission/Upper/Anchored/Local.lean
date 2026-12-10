import Submission.Upper.Anchored.Good

/-! # Local counting of admissible nongood paths

The endpoint set used below is the image of the simple `(ell-1)`-paths from the
specified second vertex. It is not a distance sphere.
-/

open SimpleGraph Finset
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Erdos571Proof.Anchored
open Paths

variable {V W : Type*} [Fintype V] [Fintype W] {J : SimpleGraph V}
    {c : J.Coloring (Fin 2)} {G : SimpleGraph W}

noncomputable def patternSize (J : SimpleGraph V) (c : J.Coloring (Fin 2)) (m : ℕ) :=
  Fintype.card (BmVertex J c m)
noncomputable def clusterSize (J : SimpleGraph V) (c : J.Coloring (Fin 2)) (m : ℕ) :=
  patternSize J c m + 1
noncomputable def thresholdExponent (J : SimpleGraph V) (c : J.Coloring (Fin 2)) (m : ℕ) :=
  2 * clusterSize J c m + 4
noncomputable def localCutoff (J : SimpleGraph V) (c : J.Coloring (Fin 2)) (m L : ℕ) :=
  let M := clusterSize J c m
  let Q := branching J c m
  let N := patternSize J c m
  let F := threshold L (thresholdExponent J c m) m
  (M + 1) * F ^ 2 + (N + Q + M + 2) * F ^ (2 * M + 2) + 1

/-- The family appearing on the left-hand side of manuscript (4.1). -/
noncomputable def badAt (f : ℕ → ℕ) (ell : ℕ) (he : 1 ≤ ell) (v : W) : Finset (Path G ell) :=
  Finset.univ.filter fun p => Admissible f p ∧ ¬Good f ell p ∧ p ⟨1, by omega⟩ = v

/-- A prescribed start and a good suffix give at most `f(k-1)` paths. -/
theorem card_start_good_suffix_le (f : ℕ → ℕ) (hf : ∀ k, 1 ≤ f k) {k : ℕ}
    (hk : 1 ≤ k) (P : Finset (Path G k)) (u v w : W)
    (hP : ∀ p ∈ P, p.start = u ∧ (p.segment 1 (k - 1) (by omega)).start = v ∧
      (p.segment 1 (k - 1) (by omega)).finish = w ∧ Good f (k - 1) (p.segment 1 (k - 1) (by omega))) :
    P.card ≤ f (k - 1) := by
  let g : P → goodFiber (G := G) f (k - 1) v w := fun p =>
    ⟨p.val.segment 1 (k - 1) (by omega), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hP p.val p.property).2.2.2,
        (hP p.val p.property).2.1, (hP p.val p.property).2.2.1⟩⟩
  have hg : Function.Injective g := by
    intro p q hpq
    apply Subtype.ext
    ext i
    by_cases hi : i.val = 0
    · have hi' : i = 0 := Fin.ext hi
      simpa only [hi', Path.start] using (hP p.val p.property).1.trans (hP q.val q.property).1.symm
    · have heq := congrArg (fun r : goodFiber (G := G) f (k - 1) v w =>
        r.val ⟨i.val - 1, by omega⟩) hpq
      simpa [g, show 1 + (i.val - 1) = i.val by omega] using heq
  have hh := Fintype.card_le_of_injective g hg
  have hh' : P.card ≤ (goodFiber (G := G) f (k - 1) v w).card := by
    simpa only [Fintype.card_coe] using hh
  exact hh'.trans (card_goodFiber_le f hf _ v w)

/-- Richness at every endpoint gives at least `h |Y|` distinct paths. -/
theorem rich_paths_lower {ell h : ℕ} (z : W) (Y : Finset W)
    (hr : ∀ y ∈ Y, Rich G ell h z y) :
    h * Y.card ≤ Fintype.card (PathFromTo G ell z (Y : Set W)) := by
  have hr' (y : Y) := hr y.val y.property
  choose P hP hend hpair using hr'
  let f : (Σ y : Y, P y) → PathFromTo G ell z (Y : Set W) := fun yp =>
    ⟨yp.2.val, (hend yp.1 yp.2.val yp.2.property).1,
      (hend yp.1 yp.2.val yp.2.property).2.symm ▸ yp.1.property⟩
  have hf : Function.Injective f := by
    rintro ⟨y, p⟩ ⟨y', p'⟩ heq
    have hp : p.val = p'.val := congrArg Subtype.val heq
    have hy : y = y' := Subtype.ext
      (((hend y p.val p.property).2.symm.trans (congrArg Path.finish hp)).trans
        (hend y' p'.val p'.property).2)
    subst y'
    have hpp : p = p' := Subtype.ext hp
    subst p'
    rfl
  calc
    h * Y.card = ∑ _y : Y, h := by simp [Nat.mul_comm]
    _ ≤ ∑ y : Y, (P y).card := Finset.sum_le_sum fun y _ => hP y
    _ = Fintype.card (Σ y : Y, P y) := by simp only [Fintype.card_sigma, Fintype.card_coe]
    _ ≤ _ := Fintype.card_le_of_injective f hf

theorem treeSize_mono (Q : ℕ) : Monotone (treeSize Q) := by
  intro a b hab
  unfold treeSize
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (by intros; exact Nat.zero_le _)

variable [DecidableRel G.Adj]

/-- Local admissible-nongood count, in division-free form. All constants are
chosen before the host graph. -/
theorem local_bad_count {m L ell Δ : ℕ} (he : 2 ≤ ell) (hem : ell ≤ m)
    (hL : 0 < L)
    (hLlift : patternSize J c m + Fintype.card (OrientedEdge J c) * m < L)
    (hLtree : m * (treeSize (branching J c m) m + clusterSize J c m + 2) < L ^ 2)
    (hΔ : ∀ w, G.degree w ≤ Δ)
    (hd : localCutoff J c m L ≤ G.minDegree)
    (hfree : (Bm J c m).Free G) (v : W) :
    (badAt (G := G) (threshold L (thresholdExponent J c m)) ell (by omega) v).card *
      threshold L (thresholdExponent J c m) (ell - 1) ≤ 2 * Δ ^ ell := by
  let N := patternSize J c m
  let M := clusterSize J c m
  let Q := branching J c m
  let R := thresholdExponent J c m
  let f := threshold L R
  let F := f (ell - 1)
  let B := f m
  let D := F ^ (2 * M + 2)
  let h := F ^ (2 * M + 4)
  let P := badAt (G := G) f ell (by omega) v
  let X₀ := G.neighborFinset v
  let Y₀ : Finset W := Finset.univ.image (fun p : PathFrom G (ell - 1) v => p.val.finish)
  let Rel := Rich G ell h
  have hM : 0 < M := by dsimp [M, clusterSize]; omega
  have hf (k : ℕ) : 1 ≤ f k := threshold_pos hL
  have hF : 0 < F := hf (ell - 1)
  have hB : F ≤ B := threshold_mono L R (by omega)
  have hLF : L ≤ F := threshold_ge L R (ell - 1)
  have hF2 : 0 < F ^ 2 := by positivity
  have hD : 0 < D := by positivity
  have hdeg : localCutoff J c m L ≤ G.degree v := hd.trans (G.minDegree_le_degree v)
  have hcut : (M + 1) * B ^ 2 + (N + Q + M + 2) * B ^ (2 * M + 2) + 1 ≤ G.degree v := hdeg
  have hΔ0 : 0 < Δ := by have := hΔ v; omega
  have hXcard : X₀.card = G.degree v := G.card_neighborFinset_eq_degree v
  have hXupper : X₀.card ≤ Δ := by rw [hXcard]; exact hΔ v
  have hYupper : Y₀.card ≤ Δ ^ (ell - 1) :=
    Finset.card_image_le.trans (by simpa only [Finset.card_univ] using card_pathFrom_le hΔ (ell - 1) v)
  have hMFX : M * F ^ 2 ≤ X₀.card := by
    have hb := Nat.pow_le_pow_left hB 2
    rw [hXcard]
    have hh : M * F ^ 2 ≤ (M + 1) * B ^ 2 := Nat.mul_le_mul (Nat.le_succ M) hb
    exact hh.trans (by omega)
  have hXM : M ≤ X₀.card := by
    have hh := Nat.mul_le_mul_left M (show 1 ≤ F ^ 2 from hF2)
    simpa only [Nat.mul_one] using hh.trans hMFX
  have hFbound : (N + Q + M + 2) * D ≤ Δ ^ (ell - 1) := by
    have hb := Nat.pow_le_pow_left hB (2 * M + 2)
    have hdΔ : (N + Q + M + 2) * D ≤ Δ := by
      have := hΔ v
      have hh := Nat.mul_le_mul_left (N + Q + M + 2) hb
      dsimp only [D] at hh ⊢
      omega
    exact hdΔ.trans (by
      calc
        Δ = Δ ^ 1 := by simp
        _ ≤ Δ ^ (ell - 1) := Nat.pow_le_pow_right hΔ0 (by omega))
  have hP (p : Path G ell) (hp : p ∈ P) :
      Admissible f p ∧ ¬Good f ell p ∧ p ⟨1, by omega⟩ = v := (Finset.mem_filter.mp hp).2
  have hpair (p : Path G ell) (hp : p ∈ P) :
      p.start ∈ X₀ ∧ p.finish ∈ Y₀ ∧ Rel p.start p.finish := by
    obtain ⟨hadm, hbad, hv⟩ := hP p hp
    refine ⟨?_, ?_, ?_⟩
    · have hadj := (p.consecutive ⟨0, by omega⟩).symm
      change p.start ∈ G.neighborFinset v
      rw [mem_neighborFinset]
      change G.Adj (p ⟨1, by omega⟩) p.start at hadj
      simpa only [hv] using hadj
    · apply Finset.mem_image.mpr
      refine ⟨⟨p.segment 1 (ell - 1) (by omega), by simpa using hv⟩, Finset.mem_univ _, ?_⟩
      change p ⟨1 + (ell - 1), by omega⟩ = p.finish
      congr 1 <;> apply Fin.ext <;> dsimp <;> omega
    · exact admissible_nongood_rich hL he p hadm hbad
  have hfiber (u w : W) : (P.filter fun p => p.endpoints = (u, w)).card ≤ F := by
    apply card_start_good_suffix_le f hf (by omega) _ u v w
    intro p hp
    obtain ⟨hp, hend⟩ := Finset.mem_filter.mp hp
    have hu : p.start = u := congrArg Prod.fst hend
    have hw : p.finish = w := congrArg Prod.snd hend
    refine ⟨hu, by simpa using (hP p hp).2.2, ?_, ?_⟩
    · change p ⟨1 + (ell - 1), by omega⟩ = w
      convert hw using 1 <;> congr 1 <;> apply Fin.ext <;> dsimp <;> omega
    · exact (hP p hp).1 1 (ell - 1) (by omega) (by omega) (by omega)
  have hmass : P.card ≤ Density.mass Rel X₀ Y₀ * F := by
    rw [Density.mass_eq_card_pairs]
    apply finset_card_le_mul_of_fibers _ _ Path.endpoints F
    · intro p hp
      obtain ⟨hx, hy, hr⟩ := hpair p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hr⟩
    · rintro ⟨u, w⟩ _
      convert hfiber u w using 1 <;> congr!
  by_contra hnot
  have hbadcount : 2 * Δ ^ ell < P.card * F := by exact Nat.lt_of_not_ge hnot
  have hmasslarge : 2 * Δ ^ ell < Density.mass Rel X₀ Y₀ * F ^ 2 := by
    exact hbadcount.trans_le (by simpa only [pow_two, Nat.mul_assoc] using Nat.mul_le_mul_right F hmass)
  have hpowers : Δ ^ ell = Δ * Δ ^ (ell - 1) := by
    conv_lhs => rw [show ell = (ell - 1) + 1 by omega, pow_succ']
  have hmassupper : Density.mass Rel X₀ Y₀ ≤ Δ * Y₀.card := by
    rw [Density.mass_eq_card_pairs]
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_product]; exact Nat.mul_le_mul_right _ hXupper)
  have hYlarge : 2 * Δ ^ (ell - 1) < Y₀.card * F ^ 2 := by
    have hh : Δ * (2 * Δ ^ (ell - 1)) < Δ * (Y₀.card * F ^ 2) := by
      rw [hpowers] at hmasslarge
      nlinarith
    exact (Nat.mul_lt_mul_left hΔ0).mp hh
  let p : ℝ := 2 / (F : ℝ) ^ 2
  have hFreal : 0 < (F : ℝ) ^ 2 := by positivity
  have hdensity : p * (X₀.card : ℝ) * Y₀.card ≤ Density.mass Rel X₀ Y₀ := by
    dsimp [p]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hFreal]
    have hxy : X₀.card * Y₀.card ≤ Δ ^ ell := by
      rw [hpowers]
      exact Nat.mul_le_mul hXupper hYupper
    have hh : 2 * X₀.card * Y₀.card ≤ Density.mass Rel X₀ Y₀ * F ^ 2 := by nlinarith
    exact_mod_cast hh
  have hthreshold : 2 * ((M : ℝ) - 1) ≤ p * X₀.card := by
    dsimp [p]
    rw [div_mul_eq_mul_div, le_div_iff₀ hFreal]
    have hh : (M : ℝ) * F ^ 2 ≤ X₀.card := by exact_mod_cast hMFX
    nlinarith
  obtain ⟨X, hXX, hXM', hcommon⟩ := Density.exists_common_neighborhood Rel X₀ Y₀ p M
    (by positivity) hM hXM hdensity hthreshold
  let Y₁ := Density.common Rel X Y₀
  have hscale : (p / 2) ^ M * (F : ℝ) ^ (2 * M) = 1 := by
    rw [pow_mul, ← mul_pow]
    have hh : (p / 2) * (F : ℝ) ^ 2 = 1 := by dsimp [p]; field_simp
    rw [hh, one_pow]
  have hYscale : Y₀.card ≤ Y₁.card * F ^ (2 * M) := by
    have hh := mul_le_mul_of_nonneg_right hcommon (by positivity : 0 ≤ (F : ℝ) ^ (2 * M))
    have hh' : (Y₀.card : ℝ) ≤ Y₁.card * (F : ℝ) ^ (2 * M) := by nlinarith [hscale]
    exact_mod_cast hh'
  have hcommonlarge : 2 * Δ ^ (ell - 1) < Y₁.card * D := by
    have hh := hYlarge.trans_le (Nat.mul_le_mul_right (F ^ 2) hYscale)
    simpa only [D, Nat.mul_assoc, ← pow_add] using hh
  let Y := Y₁ \ insert v X
  have hdeleted : Y₁.card ≤ Y.card + (M + 1) := by
    have hh := Finset.card_le_card_sdiff_add_card (s := Y₁) (t := insert v X)
    have hh' : (insert v X).card ≤ M + 1 := (Finset.card_insert_le _ _).trans (by omega)
    dsimp only [Y]
    omega
  have hYsize : Δ ^ (ell - 1) ≤ Y.card * D := by nlinarith
  have hYcard : N + Q ≤ Y.card := by nlinarith
  have hXnonempty : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z, hz⟩ := hXnonempty
  have hXadj (x : W) (hx : x ∈ X) : G.Adj v x := by simpa only [X₀, mem_neighborFinset] using hXX hx
  have hrel (x : W) (hx : x ∈ X) (y : W) (hy : y ∈ Y) : Rich G ell h x y :=
    ((Density.mem_common Rel X Y₀ y).mp (Finset.mem_sdiff.mp hy).1).2 x hx
  have hpaths := rich_paths_lower z Y (hrel z hz)
  let Z := insert v (X.erase z)
  have hzZ : z ∉ Z := by
    simp only [Z, Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨(hXadj z hz).ne.symm, by tauto⟩
  have hZcard : Z.card ≤ M + 1 := by
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_erase_le).trans (le_of_eq hXM')) _)
  have htree : ell * (treeSize Q ell + Z.card + 1) < F ^ 2 := by
    have hs := treeSize_mono Q hem
    have hmul : ell * (treeSize Q ell + Z.card + 1) ≤ m * (treeSize Q m + M + 2) := Nat.mul_le_mul hem (by omega)
    have hLsq := Nat.pow_le_pow_left hLF 2
    exact hmul.trans_lt (hLtree.trans_le hLsq)
  have hdecomp : h = D * F ^ 2 := by dsimp [h, D]; rw [← pow_add]
  have htreepaths : ell * (treeSize Q ell + Z.card + 1) * Δ ^ (ell - 1) <
      Fintype.card (PathFromTo G ell z (Y : Set W)) := by
    have hp : 0 < Δ ^ (ell - 1) := by positivity
    have hs := Nat.mul_lt_mul_of_pos_right htree hp
    have hb := Nat.mul_le_mul_left (F ^ 2) hYsize
    rw [hdecomp] at hpaths
    nlinarith
  obtain ⟨T, hT⟩ := rootedTreeEmbedding_avoiding_of_many_paths hΔ (Y : Set W) Z Q ell z hzZ htreepaths
  apply hfree
  refine heavy_configuration_contains_Bm he hem le_rfl v z X Y hz hXadj ?_ ?_ hYcard hrel T hT ?_
  · exact Finset.disjoint_left.mpr fun y hy hmem => (Finset.mem_sdiff.mp hy).2 hmem
  · dsimp only [M, clusterSize] at hXM'
    exact le_of_eq hXM'.symm
  · have hpow : F ≤ h := by
      calc
        F = F ^ 1 := by simp
        _ ≤ F ^ (2 * M + 4) := Nat.pow_le_pow_right hF (by omega)
    exact hLlift.trans_le (hLF.trans hpow)

end Erdos571Proof.Anchored
