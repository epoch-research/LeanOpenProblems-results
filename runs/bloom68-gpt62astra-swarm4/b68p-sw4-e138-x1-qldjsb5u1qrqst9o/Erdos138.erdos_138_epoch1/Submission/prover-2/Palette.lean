import Submission.Balance
import Submission.Extend
import Submission.Geometry
import Submission.Words

/-!
# Compressing fine Behrend labels to two colors

A word has a tag and an integer energy at each position. Within a tag the energies form a
quadratic with the same leading coefficient across tags. Color the tags first, then modify
at a few residue labels, then modify at a few true labels. In the two modification steps
finite families of quadratic images are kept balanced at the same time.
-/
namespace AP138
open Finset

private theorem mixer_ineq {α β X N : ℕ} (ha : α ≤ X) (hb : β ≤ N^2)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (h : 2*(X:ℝ)*C + (N:ℝ)^2*A < 1) :
    2*(α:ℝ)*C + (β:ℝ)*A < 1 := by
  have ha' : (α:ℝ) ≤ X := by exact_mod_cast ha
  have hb' : (β:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast hb
  linarith [mul_le_mul_of_nonneg_right ha' hC, mul_le_mul_of_nonneg_right hb' hA]

/-- Abstract simultaneous coloring for the labels of all words in a finite list `T`. -/
theorem two_stage {Z I : Type*} [Fintype Z] [DecidableEq Z]
    {k L H M Q N u v : ℕ} (hk : 0<k) (hL : 0<L) (hH : 2≤H) (hu : 2≤u) (hv : 2≤v)
    (F : Finset (Fin k → Z)) (T : Finset I) (w : I → Fin k → Z) (e : I → Fin k → ℕ)
    (p : Z → ℕ) (hp : ∀ z, (p z).Prime) (hkp : ∀ z, k < p z) (hpQ : ∀z, p z ≤ Q)
    (hbad : ∀ D:ℕ, 0<D → D<M → 64 * H * (univ.filter (fun z ↦ p z ∣ D)).card ≤ k)
    (hT : T.card ≤ N^2) (hF : ∀ i∈T, w i ∈F)
    (he : ∀ i∈T, ∀ t, e i t < M)
    (hrows : ∀ i∈T, ∃D:ℕ, 0<D ∧ D<M ∧ ∀ z, PolyRow (w i) (e i) z D)
    (h1 : 2*(F.card:ℝ)*Real.exp (-(k:ℝ)/(64*(L:ℝ))) < 1)
    (h2 : 2*((Fintype.card Z * (k+1) * (Q+1)^3 : ℕ):ℝ)*Real.exp (-((L/2:ℕ):ℝ)/(8*(u:ℝ)^2))
      + (N:ℝ)^2*2^k*(1/(u:ℝ))^(k/128) < 1)
    (h3 : 2*((Fintype.card Z * (k+1) * (4*M+3)^3 : ℕ):ℝ)*Real.exp (-((H/2:ℕ):ℝ)/(8*(v:ℝ)^2))
      + (N:ℝ)^2*2^k*(1/(v:ℝ))^(k/(256*u)) < 1) :
    ∃ h : Z × ℕ → Bool, ∀ i∈T, ∀ b:Bool, ∃t:Fin k, h (w i t, e i t) = b := by
  classical
  obtain ⟨c, hc⟩ := exists_dominant k L hk hL F h1
  let observ (j : I) := observed (w j) (residue (w j) (e j) p)
  let modB := T.image observ
  have hmB : modB.card ≤ N^2 := card_image_le.trans hT
  have hBm (S : Finset (Z × ℕ)) (hS : S ∈ modB) : S.card ≤ k := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hS
    exact card_observed_le ..
  have hm := mixer_ineq (modTemplates_card_le Z k Q L p) hmB
      (Real.exp_nonneg _) (show 0 ≤ (2:ℝ)^k*(1/(u:ℝ))^(k/128) by positivity) (by simpa [mul_assoc] using h2)
  obtain ⟨g, hg, hgc⟩ := exists_mixer' (fun x : Z × ℕ ↦ c x.1) u (L/2) k (k/128) hu
      (modTemplates Z k Q L p) modB (fun _ h ↦ card_of_mem_modTemplates h) hBm (by simpa [mul_assoc] using hm)
  let trueB := T.image (fun j ↦ observed (w j) (e j))
  have htB : trueB.card ≤ N^2 := card_image_le.trans hT
  have hBt (S : Finset (Z × ℕ)) (hS : S ∈ trueB) : S.card ≤ k := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hS
    exact card_observed_le ..
  have ht := mixer_ineq (trueTemplates_card_le Z k M H) htB
      (Real.exp_nonneg _) (show 0 ≤ (2:ℝ)^k*(1/(v:ℝ))^(k/(256*u)) by positivity) (by simpa [mul_assoc] using h3)
  obtain ⟨h, hh, hhg⟩ := exists_mixer' (fun x : Z × ℕ ↦ g (x.1,x.2 % p x.1)) v (H/2) k
      (k/(256*u)) hv (trueTemplates Z k M H) trueB (fun _ hs ↦ card_of_mem_trueTemplates hs) hBt
      (by simpa [mul_assoc] using ht)
  refine ⟨h, ?_⟩
  intro i hi b
  obtain ⟨D, hD, hDM, hall⟩ := hrows i hi
  apply final_word (w i) (e i) p g h hk hH hu hv hD hDM (he i hi) hall _ hh (hhg _ (mem_image_of_mem _ hi)) b
  exact fun hn b' ↦ residue_balance _ _ p c g hu hall hp hkp hpQ hn (hbad D hD hDM)
    (hc _ (hF i hi)) hg (hgc _ (mem_image_of_mem observ hi)) b'

/-- A finite two-coloring of the interval of `m`-digit numbers. -/
theorem finite_palette (k R U m L H Q u v : ℕ) [NeZero R] (hk : 2 ≤ k) (hR : 2*k ≤ R)
    (hU : 0<U) (hL : 0<L) (hH : 2≤H) (hu : 2≤u) (hv : 2≤v)
    (p : (Fin m → Fin R) → ℕ) (hp : ∀z, (p z).Prime) (hkp : ∀z, k<p z) (hpQ : ∀z, p z ≤ Q)
    (hbad : ∀ D:ℕ, 0<D → D<1+m*(R*U)^2 → 64*H*(univ.filter (fun z ↦ p z ∣ D)).card ≤ k)
    (h1 : 2*(((((k+1)*(R+1)+1)^6)^m:ℕ):ℝ)*Real.exp (-(k:ℝ)/(64*(L:ℝ))) < 1)
    (h2 : 2*((R^m * (k+1) * (Q+1)^3 : ℕ):ℝ)*Real.exp (-((L/2:ℕ):ℝ)/(8*(u:ℝ)^2))
      + (((R*U)^m:ℕ):ℝ)^2*2^k*(1/(u:ℝ))^(k/128) < 1)
    (h3 : 2*((R^m * (k+1) * (4*(1+m*(R*U)^2)+3)^3 : ℕ):ℝ)*Real.exp (-((H/2:ℕ):ℝ)/(8*(v:ℝ)^2))
      + (((R*U)^m:ℕ):ℝ)^2*2^k*(1/(v:ℝ))^(k/(256*u)) < 1) :
    ∃ C:ℕ→Fin 2, ∀a d:ℕ, 0<d → a+(k-1)*d < (R*U)^m → ∀ t:Fin 2, ¬∀j:Fin k, C (a+j.val*d)=t := by
  classical
  let N := (R*U)^m
  let T := ((range N) ×ˢ (range N)).filter (fun ad : ℕ × ℕ ↦ 0<ad.2 ∧ ad.1+(k-1)*ad.2<N)
  let w (ad : ℕ × ℕ) := tagWord k R U m ad.1 ad.2
  let e (ad : ℕ × ℕ) := eWord k (R*U) m ad.1 ad.2
  have hT : T.card ≤ N^2 := by simpa [T, sq] using card_filter_le (s := (range N) ×ˢ (range N)) _
  obtain ⟨F, hcF, hF⟩ := coarse_family k R U m hk hU
  have h1' : 2*(F.card:ℝ)*Real.exp (-(k:ℝ)/(64*(L:ℝ))) < 1 := by
    apply lt_of_le_of_lt _ h1; gcongr
  have hB : 0 < R*U := Nat.mul_pos (NeZero.pos R) hU
  have hr (ad) (had : ad∈T) := ap_geometry k R U m ad.1 ad.2 hk hR hU
    (mem_filter.mp had).2.1 (mem_filter.mp had).2.2
  obtain ⟨h, hh⟩ := two_stage (Z:= Fin m → Fin R) (by omega : 0<k) hL hH hu hv F T w e p hp hkp hpQ hbad
    hT (fun i _ ↦ hF i.1 i.2) (fun i _ t ↦ eWord_lt_energyBound hB t) hr h1'
    (by simpa only [Fintype.card_fun, Fintype.card_fin] using h2)
    (by simpa only [Fintype.card_fun, Fintype.card_fin] using h3)
  let C (x:ℕ) : Fin 2 := if h (tag R U m x, energy (R*U) m x) = true then 1 else 0
  refine ⟨C, ?_⟩
  intro a d hd ha t hmono
  have hdn : d ≤ (k-1)*d := by simpa using Nat.mul_le_mul_right d (show 1≤k-1 by omega)
  have had : (a,d)∈T := by
    apply mem_filter.mpr; refine ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp [N]; omega), mem_range.mpr (by dsimp [N]; omega)⟩, hd, ha⟩
  obtain ⟨i, hi⟩ := hh _ had false
  obtain ⟨j, hj⟩ := hh _ had true
  change h (tag R U m (a+i.val*d), energy (R*U) m (a+i.val*d)) = false at hi
  change h (tag R U m (a+j.val*d), energy (R*U) m (a+j.val*d)) = true at hj
  have hi' := hmono i
  have hj' := hmono j
  simp [C, hi] at hi'
  simp [C, hj] at hj'
  exact Fin.zero_ne_one (hi'.trans hj'.symm)

end AP138
