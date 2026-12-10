import Submission.LittlePattern
import Submission.StaticCost15

/-! Finite-height capture. -/

noncomputable section
set_option linter.style.openClassical false
open Finset Filter
open scoped Classical
namespace Erdos104.HeightPurify15
open LittleDrawing LittleTiles HeightMix

theorem mixed_card_le {S I W : Type*} [Field S] {F : Subfield S} {n B : ℕ} (cost : Cost F n B)
    {t : Pattern I (Fin 3) W} {x : W → S × S} (realizes : Realizes t x)
    (hn : (participants t.stars t.slot).card ≤ n) : (t.mixedStars F x).card ≤ B := by
  obtain ⟨d, rfl⟩ := realizes
  let V := participants t.stars t.slot
  let T := t.mixedStars F d.site
  let v := V.equivFin.symm
  let e := T.equivFin.symm
  have hT (b : Fin T.card) : (e b).val ∈ t.stars := (mem_filter.mp (e b).property).1
  let w (b : Fin T.card) (j : Fin 3) : Fin V.card :=
    V.equivFin ⟨t.slot (e b).val j, mem_participants.mpr ⟨_,hT b,j,rfl⟩⟩
  have slot (b : Fin T.card) (j : Fin 3) : (v (w b j)).val = t.slot (e b).val j := by
    simp only [v,w,Equiv.symm_apply_apply]
  let X (i : Fin V.card) := d.site (v i).val
  let Q (b : Fin T.card) := d.center (e b).val
  apply cost w X Q hn
  · intro i j hj
    exact v.injective (Subtype.ext (d.sites_inj (v i).property (v j).property hj))
  · intro a b hq
    exact e.injective (Subtype.ext (d.centers_inj (hT a) (hT b) hq))
  · intro b i j hw
    exact d.slots_inj _ (hT b) ((slot b i).symm.trans ((congrArg (fun k => (v k).val) hw).trans (slot b j)))
  · intro b j
    obtain hunit := d.unit _ (hT b) j
    simp only [X,Q,slot,sqDist] at *
    linear_combination hunit
  · intro b
    simp only [X,slot]
    exact (mem_filter.mp (e b).property).2

private def eps (D L : ℕ) : ℝ := 1 / ((D + 1 : ℝ) * L^2)

private theorem eps_pos (D L : ℕ) (hL : 0 < L) : 0 < eps D L := by unfold eps; positivity

private theorem floor_room (D L r : ℕ) (hL : 0 < L) (hr : 0 < r) :
    D * ⌊eps D L * ((L*r : ℕ):ℝ)^2⌋₊ < r^2 := by
  let B := ⌊eps D L * ((L*r : ℕ):ℝ)^2⌋₊
  change D * B < r^2
  have hx : eps D L * ((L*r : ℕ):ℝ)^2 = (r:ℝ)^2 / (D+1:ℝ) := by
    unfold eps; push_cast; field_simp
  have hpos := eps_pos D L hL
  have h : (B:ℝ) ≤ (r:ℝ)^2 / (D+1:ℝ) := by
    rw [← hx]; exact Nat.floor_le (by positivity)
  have h' := (le_div_iff₀ (show 0 < (D+1:ℝ) by positivity)).mp h
  rcases eq_zero_or_pos B with hB | hB
  · simp [hB, pow_pos hr]
  · exact_mod_cast (show (D:ℝ)*B < (r:ℝ)^2 by nlinarith [show (0:ℝ) < B by exact_mod_cast hB])

theorem allSlow_of_staticsparse {ι R : Type*} [Field R]
    (u : Ultrafilter ι) (φ : R →+* SliceField u ℝ)
    (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop) (ht : R → ℕ) (c : HeightControl ht)
    (sparse : Sparse (boundedSubfield U c))
    {V E : ℕ → Type*} {P : (n : ℕ) → Finset (V n)} {T : (n : ℕ) → Finset (E n)}
    {w : (n : ℕ) → E n → Fin 3 → V n} (d : ∀ n, Drawing R (P n) (T n) (w n))
    {N : ℕ → ℕ} (grow : Tendsto N atTop atTop) (sites : ∀ n, (P n).card ≤ N n)
    {H K : ℕ} (first : ∀ᶠ n in atTop, N n ^ 2 ≤ K *
      ((T n).filter fun e => ∃ j, siteHeight ht ((d n).site (w n e j)) ≤ H).card) :
    ∃ A : ℕ, ∀ᶠ n in atTop, ∃ G ⊆ T n, N n ^ 2 ≤ (4*(K+1))*G.card ∧
      ∀ e ∈ G, ∀ j, siteHeight ht ((d n).site (w n e j)) ≤ A := by
  let C := 4*(K+1)
  have hC : 1 ≤ C := by dsimp [C]; omega
  let L := siteFactor C
  let D := massFactor C
  have hL : 0 < L := by dsimp [L,siteFactor]; omega
  obtain ⟨m,hm⟩ := sparse _ (eps_pos D L hL)
  let r := m+1
  have hr : 0 < r := Nat.zero_lt_succ _
  have hm' : m ≤ L*r := (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ hL)
  let B := ⌊eps D L * ((L*r:ℕ):ℝ)^2⌋₊
  have hB : D*B < r^2 := floor_room _ _ _ hL hr
  let S n := (T n).filter fun e => ∃ j, siteHeight ht ((d n).site (w n e j)) ≤ H
  let q n := (S n).card / 2
  let val n (e : E n) := starHeight ht univ (fun j => (d n).site (w n e j))
  have room : ∀ᶠ n in atTop, q n + q n ≤ (S n).card := .of_forall fun n => by dsimp [q]; omega
  have space : ∀ᶠ n in atTop, r ≤ N n ∧ N n ^ 2 ≤ C*q n := by
    filter_upwards [grow.eventually_ge_atTop r, grow.eventually_gt_atTop K, first] with n hn hk hs
    change N n ^ 2 ≤ K * (S n).card at hs
    have hlt := hk.trans_le (Nat.le_self_pow (by decide : 2 ≠ 0) (N n))
    have htwo : 2 ≤ (S n).card := by
      by_contra! hl
      have := hs.trans (Nat.mul_le_mul_left K (show (S n).card ≤ 1 by omega)); omega
    have hq : (S n).card ≤ 4*q n := by dsimp [q]; omega
    refine ⟨hn, hs.trans ((Nat.mul_le_mul_left _ hq).trans ?_)⟩
    dsimp [C]; nlinarith only
  obtain ⟨A,ha⟩ := capture_of_sparse_tiles U hu c (id : LittleTemplate r L → _) S val
    (lo:=q) (hi:=q) (Hslow:=H) (B:=B) (Realizes:=fun _ t x => Realizes t x) room (by
      intro cut
      filter_upwards [space] with n hn
      intro many
      let G := (S n).filter (fun e => cut < val n e)
      have hG : G ⊆ T n := (filter_subset ..).trans (filter_subset ..)
      have hd : N n ^ 2 ≤ C * G.card := hn.2.trans (Nat.mul_le_mul_left C many)
      apply sample_via_germ u ((d n).restrict hG) φ φ.injective hC (sites n) hd hr hn.1 hB ht
      intro e he
      obtain ⟨he,hv⟩ := mem_filter.mp he
      exact marked_of_lt_starHeight ((mem_filter.mp he).2) hv) (by
      intro _ _ x t hh
      exact mixed_card_le (hm _ hm') (realizes_lift U x hh) (by
        exact (card_le_univ _).trans (by simp only [Fintype.card_fin]; exact le_rfl)))
  refine ⟨A,?_⟩
  filter_upwards [space,ha] with n hn hA
  let G := (S n).filter (fun e => val n e ≤ A)
  refine ⟨G,(filter_subset ..).trans (filter_subset ..),hn.2.trans (Nat.mul_le_mul_left _ hA),?_⟩
  intro e he j
  exact (le_sup (f:=fun j => siteHeight ht ((d n).site (w n e j))) (mem_univ j)).trans (mem_filter.mp he).2

end Erdos104.HeightPurify15
