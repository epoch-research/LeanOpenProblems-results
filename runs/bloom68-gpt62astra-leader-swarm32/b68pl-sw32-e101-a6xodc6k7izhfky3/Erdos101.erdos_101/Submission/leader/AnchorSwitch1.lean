import FormalConjecturesUtil

/-! AnchorSwitch1 -/

namespace Erdos101.AnchorSwitch1

open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

variable {A E : Type*} [Fintype A] [Nonempty A]

private abbrev size (A : Type*) [Fintype A] : ℝ := Fintype.card A
private abbrev dens (A : Type*) [Fintype A] (S : Finset E) : ℝ := S.card / (size A)^2
private abbrev frac (L : Finset A) : ℝ := L.card / size A

private lemma sp (A : Type*) [Fintype A] [Nonempty A] : 0 < size A := by
  exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty A)

private theorem anchor (S : Finset E) (N : E → Finset A) (s : ℝ)
    (hs : ∀ e ∈ S, s ≤ frac (N e)) :
    ∃ q : A, s * dens A S ≤ dens A (S.filter (fun e => q ∈ N e)) := by
  classical
  let count (q : A) : ℕ := (S.filter fun e => q ∈ N e).card
  obtain ⟨q, _, hq⟩ := univ.exists_max_image count (univ_nonempty : (univ : Finset A).Nonempty)
  have hs' (e) (he : e ∈ S) : s * size A ≤ ((N e).card : ℝ) :=
    (le_div_iff₀ (sp A)).mp (hs e he)
  have hsum : ∑ e ∈ S, (N e).card = ∑ a : A, count a := by
    dsimp only [count]
    simp_rw [card_eq_sum_ones (s := S.filter _), sum_filter]
    rw [sum_comm]
    simp
  have hbound : ∑ e ∈ S, (N e).card ≤ Fintype.card A * count q := by
    rw [hsum]; simpa using sum_le_sum hq
  have hsize := Finset.sum_le_sum hs'
  simp only [sum_const, nsmul_eq_mul, ← Nat.cast_sum] at hsize
  have hbound' : ((∑ e ∈ S, (N e).card : ℕ) : ℝ) ≤ size A * count q := by exact_mod_cast hbound
  have hm : s * (S.card : ℝ) ≤ count q := le_of_mul_le_mul_right
      (calc (s * (S.card:ℝ)) * size A = (S.card:ℝ) * (s * size A) := by ring
            _ ≤ _ := hsize.trans hbound'
            _ = _ := mul_comm _ _) (sp A)
  refine ⟨q,?_⟩
  dsimp only [dens]; rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right hm (sq_nonneg _)

private lemma half (A : Type*) [Fintype A] (S : Finset E) (P : E → Prop)
    [DecidablePred P] :
    ∃ T ⊆ S, dens A S / 2 ≤ dens A T ∧ ((∀ e ∈ T, P e) ∨ (∀ e ∈ T, ¬P e)) := by
  classical
  have hr : dens A (S.filter P) + dens A (S.filter fun e => ¬P e) = dens A S := by
    simp only [dens, ←add_div, ←Nat.cast_add, card_filter_add_card_filter_not]
  by_cases h : dens A S / 2 ≤ dens A (S.filter P)
  · exact ⟨_, filter_subset .., h, Or.inl fun _ he => (mem_filter.mp he).2⟩
  · exact ⟨_, filter_subset .., by linarith, Or.inr fun _ he => (mem_filter.mp he).2⟩

private def ball (H : A → A → ℤ) (x y : A) : Finset A := univ.filter (H x y ≤ H x ·)

private lemma few_light (H : A → A → ℤ) (x : A) (s : ℝ) (hs : 0 ≤ s) :
    frac (univ.filter fun y => frac (ball H x y) < s) ≤ s := by
  classical
  let B := univ.filter fun y => frac (ball H x y) < s
  by_cases he : B.Nonempty
  · obtain ⟨y,hy,hm⟩ := B.exists_min_image (H x) he
    have hsub : B ⊆ ball H x y := fun z hz => mem_filter.mpr ⟨mem_univ _,hm _ hz⟩
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (sp A).le).trans
      ((mem_filter.mp hy).2).le
  · change frac B ≤ s; rw [Finset.not_nonempty_iff_eq_empty.mp he]; simpa [frac]

private lemma prune_light (S : Finset E) (x y : E → A) (hp : Function.Injective fun e => (x e, y e))
    (H : A → A → ℤ) (s : ℝ) (hs : 0 ≤ s) :
    ∃ T ⊆ S, dens A S - s ≤ dens A T ∧ ∀ e ∈ T, s ≤ frac (ball H (x e) (y e)) := by
  classical
  let L := S.filter fun e => frac (ball H (x e) (y e)) < s
  let F (a : A) := univ.filter fun b => frac (ball H a b) < s
  have hcount (a : A) : (L.filter (fun e => x e = a)).card ≤ (F a).card := by
    apply Finset.card_le_card_of_injOn y
    · intro e he; rcases mem_filter.mp he with ⟨h1,h2⟩
      apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩; rw [←h2]; exact (mem_filter.mp h1).2
    · intro e he f hf hy; exact hp (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) hy)
  have hsum : (L.card : ℝ) ≤ size A * (s * size A) := calc
    _ = ∑ a : A, ((L.filter fun e => x e = a).card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise (s:=L) (t:=univ) (f:=x) (fun _ _ => mem_univ _))
    _ ≤ ∑ _a : A, s * size A := Finset.sum_le_sum fun a _ =>
      (Nat.cast_le.mpr (hcount a)).trans ((div_le_iff₀ (sp A)).mp (few_light H a s hs))
    _ = _ := by simp
  let T := S.filter fun e => ¬(frac (ball H (x e) (y e)) < s)
  have hadd : T.card + L.card = S.card := (add_comm ..).trans (S.card_filter_add_card_filter_not _)
  have hL : dens A L ≤ s := (div_le_iff₀ (sq_pos_of_pos (sp A))).mpr (by nlinarith only [hsum])
  have ht : dens A T + dens A L = dens A S := by simp only [dens, ←add_div, ←Nat.cast_add, hadd]
  exact ⟨T,filter_subset ..,by linarith, fun _ he => le_of_not_gt (mem_filter.mp he).2⟩

private lemma atom (S : Finset E) (x y : E → A) (hp : Function.Injective fun e => (x e, y e))
    (B C : A → ℤ) (f : ℤ → ℤ) (hf : Function.Injective f)
    (hs : ∀ e ∈ S, f (B (x e)) = C (y e)) (hS : S.Nonempty) :
    ∃ t, (dens A S)^2 ≤ dens A (S.filter fun e => B (x e) = t) := by
  classical
  let J := S.image (fun e => B (x e))
  let R (j : ℤ) := S.filter (fun e => B (x e) = j)
  let U (j : ℤ) := univ.filter (fun a => B a = j)
  let W (j : ℤ) := univ.filter (fun a => C a = f j)
  obtain ⟨t,ht,hmax⟩ := J.exists_max_image (fun j => (R j).card) (Finset.image_nonempty.mpr hS)
  have hmono (j) : (R j).card ≤ (U j).card * (W j).card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun e => (x e,y e)) _ hp.injOn
    intro e he; rcases mem_filter.mp he with ⟨h1,h2⟩
    apply mem_product.mpr
    exact ⟨mem_filter.mpr ⟨mem_univ _,h2⟩, mem_filter.mpr ⟨mem_univ _, (hs _ h1).symm.trans (congrArg f h2)⟩⟩
  have hZ (j) (hj : j ∈ J) : ((R j).card:ℝ) ≤ Real.sqrt ((R t).card:ℝ) *
      (Real.sqrt ((U j).card:ℝ) * Real.sqrt ((W j).card:ℝ)) := by
    have hsq : ((R j).card : ℝ)^2 ≤ ((R t).card:ℝ) * ((U j).card * (W j).card:ℝ) := by
      rw [sq]; exact mul_le_mul (Nat.cast_le.mpr (hmax _ hj)) (by exact_mod_cast hmono j) (by positivity) (by positivity)
    have hm := Real.sqrt_le_sqrt hsq
    simpa only [Real.sqrt_sq (Nat.cast_nonneg _),Real.sqrt_mul (Nat.cast_nonneg _)] using hm
  have hU : (∑ j ∈ J, (U j).card) ≤ Fintype.card A := by
    dsimp only [U]; rw [sum_card_fiberwise_eq_card_filter]; exact (card_filter_le ..).trans_eq (card_univ)
  have hW : (∑ j ∈ J, (W j).card) ≤ Fintype.card A := by
    dsimp only [W]; rw [←Finset.sum_image (f:=fun v => (univ.filter (fun a => C a = v)).card) hf.injOn]; rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le ..).trans_eq (card_univ)
  have hR : (∑ j ∈ J, (R j).card) = S.card := by
    rw [show (∑ j ∈ J, (R j).card) = (S.filter (fun e => B (x e) ∈ J)).card from sum_card_fiberwise_eq_card_filter ..]
    rw [Finset.filter_true_of_mem (fun e he => Finset.mem_image_of_mem _ he)]
  have hcs := Real.sum_sqrt_mul_sqrt_le J (fun j : ℤ => (Nat.cast_nonneg (U j).card : 0 ≤ ((U j).card : ℝ)))
      (fun j : ℤ => (Nat.cast_nonneg (W j).card : 0 ≤ ((W j).card : ℝ)))
  have hu' : (∑ j ∈ J, ((U j).card:ℝ)) ≤ size A := by exact_mod_cast hU
  have hw' : (∑ j ∈ J, ((W j).card:ℝ)) ≤ size A := by exact_mod_cast hW
  have hData : (S.card:ℝ) ≤ Real.sqrt ((R t).card:ℝ) * size A := calc
    _ = ∑ j ∈ J, ((R j).card:ℝ) := by exact_mod_cast hR.symm
    _ ≤ _ := sum_le_sum hZ
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ Real.sqrt ((R t).card:ℝ) * (Real.sqrt (size A) * Real.sqrt (size A)) := by
      gcongr; exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hu') (Real.sqrt_le_sqrt hw') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by rw [Real.mul_self_sqrt (sp A).le]
  refine ⟨t,?_⟩
  have hsq := pow_le_pow_left₀ (by positivity) hData 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  change ((S.card:ℝ) / (size A)^2)^2 ≤ ((R t).card:ℝ) / (size A)^2
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos (sp A)),div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right hsq (sq_nonneg (size A)) using 1; ring

structure Heights (A : Type*) where
  h : A → A → ℤ
  symm (x y) : h x y = h y x
  tri (x y z) : min (h x y) (h y z) ≤ h x z

def Heights.gain (D : Heights A) (u w b : A) : ℤ := D.h u b - D.h w b

private abbrev near (s : Bool) (u w : A) := if s then u else w
private abbrev far (s : Bool) (u w : A) := if s then w else u
private abbrev sg (s : Bool) (i : ℤ) := if s then i else -i

section
omit [Fintype A] [Nonempty A]

private lemma far_eq (D : Heights A) {x y z : A} (hsep : D.h x y < D.h x z) :
    D.h y z = D.h x y := by
  have h := D.tri y x z; rw [D.symm y x, min_eq_left hsep.le] at h
  have h' := D.tri x z y; rw [D.symm z y] at h'
  by_contra hn; have h2 : D.h x y < D.h y z := lt_of_le_of_ne h (Ne.symm hn)
  exact (not_lt_of_ge h') (lt_min hsep h2)

private lemma near_alt (D : Heights A) {u w b : A} (h0 : D.gain u w b ≠ 0) :
    D.h u w < D.h u b ∨ D.h u w < D.h w b := by
  rcases lt_trichotomy (D.h b u) (D.h b w) with h|h|h
  · right; rw [far_eq D h, ←D.symm b w]; exact h
  · exact False.elim (h0 (by simp only [Heights.gain,D.symm u b, D.symm w b,h,sub_self]))
  · left; rw [D.symm u w, far_eq D h, ←D.symm b u]; exact h

private lemma far_val (D : Heights A) (s : Bool) {u w b : A} (hc : D.h u w < D.h (near s u w) b) :
    D.h (far s u w) b = D.h u w := by
  cases s
  · exact (far_eq D ((D.symm w u).symm ▸ hc)).trans (D.symm w u)
  · exact far_eq D hc

private lemma gain_val (D : Heights A) (s : Bool) {u w b : A} (hc : D.h u w < D.h (near s u w) b) :
    D.gain u w b = sg s (D.h (near s u w) b - D.h u w) := by
  have hf := far_val D s hc
  cases s <;> simp_all [near,far,sg,Heights.gain]

private lemma gain_eq_sphere (D : Heights A) (s : Bool) {u w b q : A}
    (hc : D.h u w < D.h (near s u w) b) (hm : D.h (near s u w) q = D.h (near s u w) b) :
    D.gain u w q = D.gain u w b := by
  rw [gain_val D s (hc.trans_eq hm.symm),gain_val D s hc, hm]

private lemma far_pair (D : Heights A) {u w q r : A} (hq : D.h u w < D.h u q) (hr : D.h u w < D.h w r) :
    D.h q r = D.h u w := by
  have h := far_eq D hq
  exact (far_eq D (by rw [h]; exact hr : D.h w q < D.h w r)).trans h

end

omit [Nonempty A] in
private lemma choose_side (S : Finset E) (u w b : E → A) (D : Heights A)
    (h : ∀ e ∈ S, D.gain (u e) (w e) (b e) ≠ 0) :
    ∃ s : Bool, ∃ T ⊆ S, dens A S / 2 ≤ dens A T ∧
       ∀ e ∈ T, D.h (u e) (w e) < D.h (near s (u e) (w e)) (b e) := by
  obtain ⟨T,hs,hc,hp⟩ := half A S fun e => D.h (u e) (w e) < D.h (u e) (b e)
  rcases hp with hp | hp
  · exact ⟨true,T,hs,hc,hp⟩
  · exact ⟨false,T,hs,hc,fun e he => (near_alt D (h e (hs he))).resolve_left (hp e he)⟩

private def sph (H : A → A → ℤ) (x y : A) := univ.filter (fun z => H x z = H x y)
private def intBall (H : A → A → ℤ) (x y : A) := univ.filter (fun z => H x y < H x z)

private lemma int_vol (H : A → A → ℤ) (x y : A) (s : ℝ)
    (h1 : 2*s ≤ frac (ball H x y)) (h2 : frac (sph H x y) < s) : s ≤ frac (intBall H x y) := by
  have h1' := (le_div_iff₀ (sp A)).mp h1
  have h2' := (div_lt_iff₀ (sp A)).mp h2
  have hsplit : (ball H x y).card = (intBall H x y).card + (sph H x y).card := by
    rw [←Finset.card_union_of_disjoint]; congr 1
    · ext z; simp [ball,intBall,sph]; omega
    · exact Finset.disjoint_left.mpr fun z hz h'z => ((mem_filter.mp hz).2).ne' (mem_filter.mp h'z).2
  have hh : ((ball H x y).card:ℝ) = (intBall H x y).card + (sph H x y).card := by exact_mod_cast hsplit
  apply (le_div_iff₀ (sp A)).2; linarith

private abbrev Result (D : Heights A) (u w b : E → A) (S : Finset E) (m : ℝ) :=
  ∃ T ⊆ S, m ≤ dens A T ∧ ∃ F G : A → ℤ, ∀ e ∈ T, D.gain (u e) (w e) (b e) = F (u e) - G (w e)

private lemma sphere_done (D : Heights A) (u w b x : E → A) (S T : Finset E) (hts : T ⊆ S)
    (s : Bool) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (htc : t ≤ dens A T) (offset : ℤ)
    (hc : ∀ e ∈ T, D.h (u e) (w e) < D.h (near s (u e) (w e)) (x e))
    (hbig : ∀ e ∈ T, t ≤ frac (sph D.h (near s (u e) (w e)) (x e)))
    (hoff : ∀ e ∈ T, D.gain (u e) (w e) (b e) = D.gain (u e) (w e) (x e) + offset) :
    Result D u w b S (t^6) := by
  obtain ⟨q,hq⟩ := anchor T (fun e => sph D.h (near s (u e) (w e)) (x e)) t hbig
  refine ⟨T.filter (fun e => q ∈ sph D.h (near s (u e) (w e)) (x e)),(filter_subset ..).trans hts,?_,fun a => D.h a q + offset, fun a => D.h a q,?_⟩
  · have hx : t^6 ≤ t^2 := pow_le_pow_of_le_one ht ht1 (by decide)
    exact hx.trans ((by simpa [sq] using (mul_le_mul_of_nonneg_left htc ht) : t^2 ≤ t*dens A T).trans hq)
  · intro e he; obtain ⟨hT,hm⟩ := mem_filter.mp he
    rw [hoff _ hT, ←gain_eq_sphere D s (hc _ hT) (mem_filter.mp hm).2]
    dsimp [Heights.gain]; omega

private lemma near_done (D : Heights A) (u w b c : E → A) (S Z : Finset E) (hzs : Z ⊆ S)
    (sb sc : Bool) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hzc : 16*t ≤ dens A Z) (k : ℤ)
    (hb : ∀ e ∈ Z, D.h (u e) (w e) < D.h (near sb (u e) (w e)) (b e))
    (hc : ∀ e ∈ Z, D.h (u e) (w e) < D.h (near sc (u e) (w e)) (c e))
    (hkin : ∀ e ∈ S, D.gain (u e) (w e) (b e) - D.gain (u e) (w e) (c e) = k)
    (hpb : Function.Injective fun e => (near sb (u e) (w e), b e))
    (hpc : Function.Injective fun e => (near sc (u e) (w e), c e))
    (hbc : Function.Injective fun e => (b e,c e)) : Result D u w b S (t^6) := by
  classical
  let nb (e : E) := near sb (u e) (w e)
  let nc (e : E) := near sc (u e) (w e)
  obtain ⟨Zb,hbZ,hbC,hballB⟩ := prune_light Z nb b hpb D.h (2*t) (by positivity)
  obtain ⟨Zc,hcB,hcC,hballC⟩ := prune_light Zb nc c hpc D.h (2*t) (by positivity)
  obtain ⟨Y,hY,hYm,hSB⟩ := half A Zc fun e => t ≤ frac (sph D.h (nb e) (b e))
  obtain ⟨T,hT,hTm,hSC⟩ := half A Y fun e => t ≤ frac (sph D.h (nc e) (c e))
  have htC := hT.trans hY
  have htB := htC.trans hcB
  have htZ := htB.trans hbZ
  have htS := htZ.trans hzs
  have htm : t ≤ dens A T := by linarith
  rcases hSB with hSB | hSB
  · apply sphere_done D u w b b S T htS sb t ht.le ht1 htm 0
    · exact fun e he => hb e (htZ he)
    · exact fun e he => hSB e (hT he)
    · simp
  rcases hSC with hSC | hSC
  · apply sphere_done D u w b c S T htS sc t ht.le ht1 htm k
    · exact fun e he => hc e (htZ he)
    · exact hSC
    · intro e he; have := hkin e (htS he); omega
  obtain ⟨q,hq⟩ := anchor T (fun e => intBall D.h (nb e) (b e)) t fun e he =>
    int_vol _ _ _ t (hballB e (htB he)) (lt_of_not_ge (hSB e (hT he)))
  let Q := T.filter fun e => q ∈ intBall D.h (nb e) (b e)
  obtain ⟨r,hr⟩ := anchor Q (fun e => intBall D.h (nc e) (c e)) t fun e he =>
    int_vol _ _ _ t (hballC e (htC (mem_filter.mp he).1)) (lt_of_not_ge (hSC e (mem_filter.mp he).1))
  let R := Q.filter fun e => r ∈ intBall D.h (nc e) (c e)
  have hRD : t^3 ≤ dens A R := calc
    _ = t*(t*t) := by ring
    _ ≤ t*(t*dens A T) := by gcongr
    _ ≤ t * dens A Q := mul_le_mul_of_nonneg_left hq ht.le
    _ ≤ _ := hr
  have hRT : R ⊆ T := (filter_subset ..).trans (filter_subset ..)
  have qprop {e} (he : e ∈ R) : D.h (nb e) (b e) < D.h (nb e) q :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).2).2
  have rprop {e} (he : e ∈ R) : D.h (nc e) (c e) < D.h (nc e) r := (mem_filter.mp (mem_filter.mp he).2).2
  let f (j : ℤ) := if sb = sc then j - sg sb k else 2 * D.h q r + sg sb k - j
  have hfinj : Function.Injective f := by intro j i h; dsimp only [f] at h; split_ifs at h <;> omega
  have hf {e} (he : e ∈ R) : f (D.h (b e) q) = D.h (c e) r := by
    have hZ := htZ (hRT he)
    have hK := hkin e (hzs hZ)
    rw [gain_val D sb (hb e hZ), gain_val D sc (hc e hZ)] at hK
    rw [far_eq D (qprop he),far_eq D (rprop he)]
    have hQ := (hb e hZ).trans (qprop he)
    have hR := (hc e hZ).trans (rprop he)
    dsimp only [nb,nc,f] at *
    cases sb <;> cases sc <;> simp [near,sg] at hK hQ hR ⊢
    · omega
    · rw [D.symm q r,far_pair D hR hQ]; omega
    · rw [far_pair D hQ hR]; omega
    · omega
  have hRne : R.Nonempty := by
    by_contra! hem; simp [hem,dens] at hRD; linarith [pow_pos ht 3]
  obtain ⟨j,hj⟩ := atom R b c hbc (D.h · q) (D.h · r) f hfinj (fun _ he => hf he) hRne
  let P := R.filter fun e => D.h (b e) q = j
  have hPD : t^6 ≤ dens A P := calc
    _ = (t^3)^2 := by ring
    _ ≤ (dens A R)^2 := pow_le_pow_left₀ (by positivity) hRD 2
    _ ≤ _ := hj
  refine ⟨P,(filter_subset ..).trans (hRT.trans htS),hPD,?_⟩
  have ff (e) (he : e ∈ P) : D.gain (u e) (w e) (b e) = sg sb (j - D.h (far sb (u e) (w e)) q) := by
    have hp := (mem_filter.mp he).1
    have hZ := htZ (hRT hp)
    have hfq := far_val D sb ((hb e hZ).trans (qprop hp))
    have hbj := (far_eq D (qprop hp)).symm.trans (mem_filter.mp he).2
    rw [gain_val D sb (hb e hZ),hfq]; exact congrArg _ (congrArg (· - _) hbj)
  cases sb
  · exact ⟨fun a => D.h a q,fun _ => j,fun e he => by simpa [far,sg] using ff e he⟩
  · exact ⟨fun _ => j,fun a => D.h a q,fun e he => by simpa [far,sg] using ff e he⟩

theorem switch (D : Heights A) (u w b c : E → A) (S : Finset E) (k : ℤ)
    (hAll : ∀ e ∈ S, D.gain (u e) (w e) (b e) - D.gain (u e) (w e) (c e) = k)
    (hub : Function.Injective fun e => (u e,b e)) (hwb : Function.Injective fun e => (w e,b e))
    (huc : Function.Injective fun e => (u e,c e)) (hwc : Function.Injective fun e => (w e,c e))
    (hbc : Function.Injective fun e => (b e,c e)) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hS : δ * (Fintype.card A : ℝ)^2 ≤ S.card) :
    ∃ T ⊆ S, (δ/256)^6 * (Fintype.card A : ℝ)^2 ≤ T.card ∧
      ∃ F G : A → ℤ, ∀ e ∈ T, D.gain (u e) (w e) (b e) = F (u e) - G (w e) := by
  classical
  let t := δ/256
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hSmall : t^6 ≤ t := by simpa using (pow_le_pow_of_le_one ht.le ht1 (by decide : 1 ≤ 6))
  have hdS : 256*t ≤ dens A S := (le_div_iff₀ (sq_pos_of_pos (sp A))).2 (by dsimp [t,size]; linarith only [hS])
  suffices hh : Result D u w b S (t^6) by
    obtain ⟨T,hTS,hm,hw⟩ := hh
    exact ⟨T,hTS,(le_div_iff₀ (sq_pos_of_pos (sp A))).mp hm,hw⟩
  obtain ⟨X,hXS,hXm,hX⟩ := half A S fun e => D.gain (u e) (w e) (b e) = 0
  rcases hX with hX | hX
  · exact ⟨X,hXS,by linarith,fun _ => 0,fun _ => 0, by simpa using hX⟩
  obtain ⟨Y,hYX,hYm,hY⟩ := half A X fun e => D.gain (u e) (w e) (c e) = 0
  rcases hY with hY | hY
  · refine ⟨Y,hYX.trans hXS,by linarith,fun _ => k,fun _ => 0,?_⟩
    intro e he; simpa [hY e he] using hAll e (hXS (hYX he))
  obtain ⟨sb,Zb,hbY,hbD,hB⟩ := choose_side Y u w b D fun e he => hX e (hYX he)
  obtain ⟨sc,Z,hZb,hZD,hC⟩ := choose_side Zb u w c D fun e he => hY e (hbY he)
  exact near_done D u w b c S Z (hZb.trans (hbY.trans (hYX.trans hXS))) sb sc t ht ht1 (by linarith) k
    (fun e he => hB e (hZb he)) hC hAll (by cases sb; exact hwb; exact hub)
    (by cases sc; exact hwc; exact huc) hbc

end
end Erdos101.AnchorSwitch1
