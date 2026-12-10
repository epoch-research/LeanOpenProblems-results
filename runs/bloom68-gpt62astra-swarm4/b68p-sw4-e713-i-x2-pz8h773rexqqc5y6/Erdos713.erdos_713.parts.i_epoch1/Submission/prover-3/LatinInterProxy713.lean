import Submission.LatinInterBasic713

/-!
# Approximate multiplication of rows

Besides completing rows, complete each column independently. In the coordinates
of a base row this gives a permutation `u x` taking row indices to points and
agreeing with evaluation at `x` wherever the column was filled. Conjugating a
row by `u x` gives a permutation of the row indices. Three commutations suffice
to test its proposed product; averaging over the base point proves that one such
system of multiplication proxies has small mean Hamming error.
-/

namespace Erdos713.LatinInter
open Finset
open scoped Classical
variable {m : ℕ}

private lemma hamm_inv (a : Perm m) : hamm a a⁻¹ = hamm (a^2) 1 := by
  rw [← hamm_right a a a⁻¹]; simp [pow_two]

private lemma comm_bound (a c : Perm m) :
    hamm (a*c) (c*a) ≤ hamm (a^2) 1 + hamm ((a⁻¹*c)^2) 1 + hamm (c^2) 1 := by
  have h₁ := hamm_tri (a*c) (a⁻¹*c) (c*a)
  have h₂ := hamm_tri (a⁻¹*c) (c⁻¹*a) (c*a)
  have h₃ := hamm_inv (a⁻¹*c)
  rw [mul_inv_rev, inv_inv] at h₃
  rw [hamm_right, hamm_inv] at h₁
  rw [h₃, hamm_right, hamm_symm c⁻¹ c, hamm_inv] at h₂
  linarith only [h₁, h₂]

private lemma cycle₃ (f : Fin m → Fin m → Fin m → ℝ) :
    av (fun x => av (fun i => av (fun j => f i j x))) =
      av (fun i => av (fun j => av (f i j))) := by
  rw [av_swap (fun x i => av fun j => f i j x)]
  exact av_congr fun i => av_swap (fun x j => f i j x)

private lemma cycle₄ (f : Fin m → Fin m → Fin m → Fin m → ℝ) :
    av (fun x => av (fun i => av (fun j => av (fun l => f i j l x)))) =
      av (fun i => av (fun j => av (fun l => av (f i j l)))) := by
  rw [av_swap (fun x i => av (fun j => av (fun l => f i j l x)))]
  exact av_congr fun i => cycle₃ (f i)

private lemma agree_of_small {v w : Fin m} {R z : ℝ}
    (hl : err v w ≤ R) (hs : R < z) (hz : z ≤ 1) : v = w := by
  by_contra h
  rw [err_of_ne h] at hl
  linarith only [hl,hs,hz]

/-- If none of the six tests fail, commute a test row through both factors
and through their proxy, obtaining pointwise agreement. -/
private lemma proxy_test (g : Fin m → Perm m) (u : Perm m) (i j l x : Fin m)
    (k : Fin m) (hk : u k = g i (u j)) :
    err ((g i * g j) (u l)) (g k (u l)) ≤
      err (u l) (g l x) + err (u j) (g j x) + err (u k) (g k x) +
      err (g j (g l x)) (g l (g j x)) + err (g i (g l (g j x))) (g l (g i (g j x))) +
      err (g k (g l x)) (g l (g k x)) := by
  by_contra! hs
  have hz := err_le_one ((g i * g j) (u l)) (g k (u l))
  have p₁ := err_nonneg (u l) (g l x)
  have p₂ := err_nonneg (u j) (g j x)
  have p₃ := err_nonneg (u k) (g k x)
  have p₄ := err_nonneg (g j (g l x)) (g l (g j x))
  have p₅ := err_nonneg (g i (g l (g j x))) (g l (g i (g j x)))
  have p₆ := err_nonneg (g k (g l x)) (g l (g k x))
  have el : u l = g l x := agree_of_small (by linarith only [p₂,p₃,p₄,p₅,p₆]) hs hz
  have ej : u j = g j x := agree_of_small (by linarith only [p₁,p₃,p₄,p₅,p₆]) hs hz
  have ek : u k = g k x := agree_of_small (by linarith only [p₁,p₂,p₄,p₅,p₆]) hs hz
  have e₁ : g j (g l x) = g l (g j x) := agree_of_small (by linarith only [p₁,p₂,p₃,p₅,p₆]) hs hz
  have e₂ : g i (g l (g j x)) = g l (g i (g j x)) :=
    agree_of_small (by linarith only [p₁,p₂,p₃,p₄,p₆]) hs hz
  have e₃ : g k (g l x) = g l (g k x) := agree_of_small (by linarith only [p₁,p₂,p₃,p₄,p₅]) hs hz
  have eq : (g i * g j) (u l) = g k (u l) := by
    rw [Equiv.Perm.mul_apply, el, e₁, e₂, ← ej, ← hk, ek, e₃]
  rw [eq, err_self] at hs
  linarith only [p₁,p₂,p₃,p₄,p₅,p₆,hs]

/-- Average the six tests using permutations on all row indices. -/
private lemma pick_proxy [NeZero m] (g u : Fin m → Perm m) (b : Fin m) (hb : g b = 1)
    (H : Fin m → Fin m → ℝ) (he : ∀ i x, err (u x i) (g i x) ≤ H i x) :
    ∃ K : Fin m → Perm m, K b = 1 ∧
      (av fun i => av fun j => hamm (g i*g j) (g (K i j))) ≤
        3 * av (fun i => av (H i)) + 3 * av (fun i => av fun l => hamm (g i*g l) (g l*g i)) := by
  -- The index `K x i j` is the proposed product of `i` and `j` in frame `x`.
  let K (x i : Fin m) : Perm m := (u x)⁻¹ * (g i * u x)
  let c (i l x : Fin m) := err (g i (g l x)) (g l (g i x))
  let cost x i j := hamm (g i*g j) (g (K x i j))
  let h x := av (fun i => H i x)
  let c₀ x := av (fun i => av fun l => c i l x)
  let c₁ x := av (fun i => av (fun j => av fun l => c i l (g j x)))
  have test (x i j l : Fin m) : err ((g i*g j) (u x l)) (g (K x i j) (u x l)) ≤
      H l x + H j x + H (K x i j) x + c j l x + c i l (g j x) + c (K x i j) l x := by
    apply (proxy_test g (u x) i j l x (K x i j) (by simp [K, Equiv.Perm.mul_apply])).trans
    dsimp only [c]
    linarith only [he l x, he j x, he (K x i j) x]
  -- Label permutations preserve averages, both at sources and at targets.
  have per_x (x : Fin m) : av (fun i => av (cost x i)) ≤ 3*h x + 2*c₀ x + c₁ x := by
    have ht := av_le (fun i => av_le (fun j => av_le (test x i j)))
    have ec i j : av (fun l => err ((g i*g j) (u x l)) (g (K x i j) (u x l))) = cost x i j :=
      av_perm (u x) (fun t => err ((g i*g j) t) (g (K x i j) t))
    have eH i : av (fun j => H (K x i j) x) = h x := av_perm (K x i) (fun t => H t x)
    have eC i : av (fun j => av (fun l => c (K x i j) l x)) = c₀ x :=
      av_perm (K x i) (fun t => av fun l => c t l x)
    simp only [ec, av_add, av_const, eH, eC] at ht
    dsimp only [h, c₀, c₁] at *
    linarith only [ht]
  have eH : av h = av (fun i => av (H i)) := av_swap (fun x i => H i x)
  have eC : av c₀ = av (fun i => av fun l => hamm (g i*g l) (g l*g i)) := cycle₃ c
  have eC' : av c₁ = av (fun i => av fun l => hamm (g i*g l) (g l*g i)) := by
    unfold c₁
    rw [cycle₄ (fun i j l x => c i l (g j x))]
    simp only [av_perm, av_const]
    rfl
  -- Select one base point after averaging over all frames.
  obtain ⟨x, hx⟩ := pick_av (fun x => av (fun i => av (cost x i)))
  refine ⟨K x, by simp [K, hb], ?_⟩
  have ht := av_le per_x
  simp only [av_add, av_mul_left, eH, eC, eC'] at ht
  linarith only [hx, ht]

/-- Raw approximation data, before thresholding row errors. -/
structure ApproxData (L : Chart m) (ε : ℝ) where
  g : Fin m → Perm m
  K : Fin m → Perm m
  b : Fin m
  base : g b = 1
  baseK : K b = 1
  baseHole : av (hole L b) ≤ 2*ε
  separated : ∀ i j, i ≠ j → 1 ≤ hamm (g i) (g j) + av (hole L i) + av (hole L j)
  holes : av (fun i => av (hole L i)) ≤ ε
  squares : av (fun i => hamm ((g i)^2) 1) ≤ 2*ε
  products : av (fun i => av fun j => hamm (g i*g j) (g (K i j))) ≤ 18*ε

/-- Base-row normalization, near commutation, and approximate products. -/
theorem chart_approx [NeZero m] {L : Chart m} (hL : Latin L) {ε : ℝ}
    (hI : (1-ε)*(m:ℝ)^3 ≤ (intercalates L).card) : Nonempty (ApproxData L ε) := by
  choose f hf using fun i => extend_option (F := L i) hL.row
  have ⟨hH,hq⟩ := chart_estimates hL f (fun i {_ _} h => hf i h) hI
  let q i j := hamm (((f i)⁻¹ * f j)^2) 1
  obtain ⟨b, hpick⟩ := pick_av (fun i => av (hole L i) + av (q i))
  rw [av_add] at hpick
  have hbb : av (hole L b) + av (q b) ≤ 2*ε := by linarith only [hpick, hH, hq]
  have hq' : 0 ≤ av (q b) := av_nonneg fun _ => hamm_nonneg ..
  have hHb : 0 ≤ av (hole L b) := av_nonneg fun _ => ind_nonneg _
  let g i : Perm m := (f b)⁻¹ * f i
  have ge : g b = 1 := inv_mul_cancel _
  have gq i j : (g i)⁻¹ * g j = (f i)⁻¹ * f j := by simp [g, mul_assoc]
  have hsq : av (fun i => hamm ((g i)^2) 1) ≤ 2*ε := by
    change av (q b) ≤ 2*ε; linarith only [hbb, hHb]
  have hcomm : av (fun i => av fun j => hamm (g i*g j) (g j*g i)) ≤ 5*ε := by
    have ht := av_le (fun i => av_le (fun j => comm_bound (g i) (g j)))
    simp only [gq, av_add, av_const] at ht
    linarith only [ht, hsq, hq]
  choose col hc using fun x => extend_option (F := fun i => L i x) hL.col
  let u x : Perm m := (f b)⁻¹ * col x
  have hu i x : err (u x i) (g i x) ≤ hole L i x := by
    cases h : L i x with
    | none => simpa [hole, h] using err_le_one (u x i) (g i x)
    | some s => simp [hole, u, g, Equiv.Perm.mul_apply, hf i h, hc x h, h]
  obtain ⟨K, hKb, hK⟩ := pick_proxy g u b ge (hole L) hu
  refine ⟨⟨g, K, b, ge, hKb, by linarith only [hbb, hq'], ?_, hH, hsq, by linarith only [hK,hH,hcomm]⟩⟩
  intro i j hij
  have hp (x : Fin m) : 1 ≤ err (f i x) (f j x) + hole L i x + hole L j x := by
    cases hi : L i x with
    | none =>
      rw [show hole L i x = 1 from ind_of_true hi]
      linarith only [err_nonneg (f i x) (f j x), show 0 ≤ hole L j x from ind_nonneg _]
    | some s =>
      cases hj : L j x with
      | none =>
        rw [show hole L j x = 1 from ind_of_true hj]
        linarith only [err_nonneg (f i x) (f j x), show 0 ≤ hole L i x from ind_nonneg _]
      | some t =>
        have hst : s ≠ t := fun he => hij (hL.col hi (he ▸ hj))
        simp [hole, hi, hj, hf i hi, hf j hj, hst]
  dsimp only [g]; rw [hamm_left]
  simpa only [av_add,av_const,hamm] using av_le hp

end Erdos713.LatinInter
