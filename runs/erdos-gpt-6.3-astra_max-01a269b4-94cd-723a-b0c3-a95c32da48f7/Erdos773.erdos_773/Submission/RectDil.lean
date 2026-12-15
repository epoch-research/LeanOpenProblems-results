import Submission.Lists
import Submission.PairCountSoft

/-! # Rectangular differences of the two-function relation

Short shifts in the second coordinate, taken twice, give one parallelogram
common to many first coordinates. Its mixed square difference is moderate.
Rectangular subtraction cancels the two pure terms, leaving only `F + G`.
-/

noncomputable section
open Filter Finset
namespace E773
namespace RectDil

private abbrev Z := ℕ → ℤ

/-! ## A common parallelogram -/

private def edge (S : Finset ZZ) (a : ℤ) : Finset ZZ :=
  S.filter fun p => (p.1, p.2 + a) ∈ S

/-- Use shifts divisible by four, so that the eventual mixed difference `2ab`
is at least 16. Points not initiating any edge pack disjointly under translation. -/
private theorem pack {S : Finset ZZ} {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (hs : S ⊆ box (4*n)) (hd : 600*n^2 ≤ k*S.card) :
    ∃ a : ℤ, 4 ≤ a ∧ a ≤ 4*(k : ℤ) ∧ S.card ≤ 2*k*(edge S a).card := by
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_mul] at hd
    exact (by positivity : 0 < 600*n^2).not_ge hd
  let J := Icc 1 k
  let T := J.biUnion fun u => edge S (4*(u : ℤ))
  let X := S \ T
  have inside {p : ZZ} (h : p ∈ X) : p ∈ S := (mem_sdiff.mp h).1
  let f (z : ℕ × ZZ) : ZZ := (z.2.1, z.2.2 + 4*(z.1 : ℤ))
  have key {u v : ℕ} {p q : ZZ} (hu : u < k) (hp : p ∈ X) (hq : q ∈ X)
      (e : f (u,p) = f (v,q)) : u ≤ v := by
    by_contra! hv
    apply (mem_sdiff.mp hp).2
    refine mem_biUnion.mpr ⟨u-v, mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_filter.mpr ⟨inside hp, ?_⟩⟩
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    dsimp only at e₁ e₂
    rw [show (p.1, p.2 + 4*((u-v : ℕ) : ℤ)) = q from Prod.ext e₁ (by dsimp; omega)]
    exact inside hq
  have hx : k * X.card ≤ 289*n^2 := by
    have h : (range k ×ˢ X).card ≤ (box (8*n)).card := by
      apply card_le_card_of_injOn f
      · rintro ⟨u,p⟩ hp
        obtain ⟨hu,hp⟩ := mem_product.mp hp
        have hlt : u < k := mem_range.mp hu
        obtain ⟨hc,hd⟩ := mem_box.mp (hs (inside hp))
        rw [mem_bs_bounds] at hd
        dsimp only at hd
        exact mem_box.mpr ⟨bs_mono (by omega) hc, mem_bs_bounds.mpr (by dsimp [f]; omega)⟩
      · rintro ⟨u,p⟩ hp ⟨v,q⟩ hq e
        obtain ⟨hu,hp⟩ := mem_product.mp hp
        obtain ⟨hv,hq⟩ := mem_product.mp hq
        have huv : u = v := le_antisymm (key (mem_range.mp hu) hp hq e)
          (key (mem_range.mp hv) hq hp e.symm)
        subst v
        exact Prod.ext rfl (Prod.ext (Prod.mk.inj e).1 (add_right_cancel (Prod.mk.inj e).2))
    rw [card_product,card_range,card_box] at h
    exact h.trans <| (Nat.pow_le_pow_left (by omega : 2*(8*n)+1 ≤ 17*n) 2).trans_eq
      (by rw [mul_pow]; rfl)
  obtain ⟨j,hj,hm⟩ := J.exists_max_image (fun u => (edge S (4*(u : ℤ))).card)
    ⟨1, mem_Icc.mpr ⟨le_rfl,hk0⟩⟩
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  refine ⟨4*(j : ℤ), by omega, by omega, ?_⟩
  have hT : T.card ≤ k*(edge S (4*(j : ℤ))).card := by
    simpa [J] using card_biUnion_le_card_mul J (fun u => edge S (4*(u : ℤ))) _ hm
  have hS : S.card ≤ X.card + k*(edge S (4*(j : ℤ))).card := by
    have sub : S ⊆ X ∪ T := fun p hp => mem_union.mpr <|
      or_iff_not_imp_right.mpr fun h => mem_sdiff.mpr ⟨hp,h⟩
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hT _))
  have hm' := Nat.mul_le_mul_left k hS
  rw [Nat.mul_add] at hm'
  apply Nat.le_of_mul_le_mul_left _ hk0
  rw [Nat.mul_assoc 2, Nat.mul_left_comm k 2]
  omega

variable [Scale]

private theorem dense_edge {S : ℕ → Finset ZZ} (hd : qH ≪ₛ sz S)
    (hs : ∀ᶠ i in U, S i ⊆ box (4*R i)) :
    ∃ a : Z, Mild (vz a) ∧ (∀ᶠ i in U, 4 ≤ a i) ∧
      qH ≪ₛ sz (fun i => edge (S i) (a i)) := by
  obtain ⟨B,hB,h⟩ := hd
  rw [abs_of_pos qH_pos, abs_of_nonneg (sz_nonneg _)] at h
  obtain ⟨k,hk,hkB⟩ := mild_majorant ((mild_num 600).mul hB)
  have hle : 600*qH ≤ vn k * sz S := by
    apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:H) ≤ 600))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hkB) (sz_nonneg _)
  obtain ⟨a,ha⟩ := ev_ex.mp (show ∀ᶠ i in U, ∃ a : ℤ, 4 ≤ a ∧ a ≤ 4*(k i : ℤ) ∧
      (S i).card ≤ 2*k i*(edge (S i) a).card from by
    filter_upwards [hs, R_pos, vn_le.mp hk.lt_rH.le, vle.mp hle] with i hsi hi hki hli
    apply pack hi hki hsi
    change (600 : ℝ) * (↑(R i ^ 2) : ℝ) ≤ ↑(k i) * ↑(S i).card at hli
    exact_mod_cast hli)
  refine ⟨a,?_,ha.mono fun _ hi => hi.1,?_⟩
  · apply ((mild_num 4).mul hk).mono
    · to_ev
      filter_upwards [ha] with i hi
      exact_mod_cast (show 0 ≤ a i by have := hi.1; omega)
    · to_ev
      filter_upwards [ha] with i hi
      exact_mod_cast hi.2.1
  · apply SLe.trans (SLe.intro hB qH_pos.le h)
    apply SLe.intro ((mild_num 2).mul hk) (sz_nonneg _)
    to_ev
    filter_upwards [ha] with i hi
    exact_mod_cast hi.2.2

private theorem slice_dense {S : ℕ → Finset ZZ} (hd : qH ≪ₛ sz S)
    (hs : ∀ᶠ i in U, S i ⊆ box (4*R i)) :
    ∃ (d : Z) (C : Dom), rH ≪ₛ sz C ∧
      ∀ᶠ i in U, C i ⊆ bs (4*R i) ∧ ∀ c ∈ C i, (c,d i) ∈ S i := by
  let T (i : ℕ) (d : ℤ) := (bs (4*R i)).filter fun c => (c,d) ∈ S i
  obtain ⟨d,_,hmax⟩ := ev_max (s := fun i => bs (4*R i))
    (.of_forall fun _ => ⟨0,zero_mem_bs _⟩) (fun i y => (T i y).card)
  let C : Dom := fun i => T i (d i)
  refine ⟨d,C,?_,.of_forall fun _ => ⟨filter_subset _ _,fun _ h => (mem_filter.mp h).2⟩⟩
  have hb : sz S ≤ 9 * (rH * sz C) := by
    to_ev
    filter_upwards [hs,hmax,R_pos] with i hi hm hr
    let B (y : ℤ) := (T i y).image fun x => (x,y)
    have ht : S i ⊆ (bs (4*R i)).biUnion B := by
      rintro ⟨x,y⟩ hxy
      obtain ⟨hx,hy⟩ := mem_box.mp (hi hxy)
      exact mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hxy⟩,rfl⟩⟩
    have h : (S i).card ≤ 9*R i*(C i).card := (card_le_card ht).trans <|
      (card_biUnion_le_card_mul _ B (C i).card fun y hy => card_image_le.trans (hm y hy)).trans
        (Nat.mul_le_mul_right _ (by rw [card_bs]; omega))
    rw [← mul_assoc]
    exact_mod_cast h
  have hh := (hd.trans (SLe.intro (mild_num 9) (sz_nonneg _) hb)).div_right rH
  rwa [qH_eq, sq, mul_div_cancel_right₀ _ rH_pos.ne', mul_div_cancel_left₀ _ rH_pos.ne'] at hh

/-! ## Many distinct positive square differences divisible by a fixed modulus -/

private def posPairs (C : Finset ℤ) : Finset ZZ :=
  (C ×ˢ C).filter fun p => p.2^2 < p.1^2

omit [Scale] in
private theorem many_posPairs {C : Finset ℤ} (hc : 4 ≤ C.card) :
    C.card^2 ≤ 4*(posPairs C).card := by
  let P := posPairs C
  let D := C.image fun x => (x,x)
  let E := C.image fun x => (x,-x)
  have sub : C ×ˢ C ⊆ (P ∪ P.image Prod.swap) ∪ (D ∪ E) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    rcases lt_trichotomy (y^2) (x^2) with h|h|h
    · exact mem_union_left _ <| mem_union_left _ <| mem_filter.mpr ⟨hp,h⟩
    · apply mem_union_right
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
      · exact mem_union_left _ (mem_image.mpr ⟨x,hx,Prod.ext rfl he.symm⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨x,hx,Prod.ext rfl he.symm⟩)
    · exact mem_union_left _ <| mem_union_right _ <| mem_image.mpr
        ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,h⟩,rfl⟩
  have h : (C ×ˢ C).card ≤ P.card + P.card + (C.card + C.card) :=
    (card_le_card sub).trans <| (card_union_le _ _).trans <| Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [card_product] at h
  have := Nat.mul_le_mul_right C.card hc
  change C.card^2 ≤ 4*P.card
  rw [sq]
  omega

omit [Scale] in
/-- Pigeonhole the **squares** modulo `r`. For the chosen class any positive
square difference gives a dilation in `[1,n²]`, since `r ≥ 16`. -/
private theorem finite_diffs {n : ℕ} {r : ℤ} {K : ℝ} {C : Finset ℤ}
    (hn : 16 ≤ n) (hr : 16 ≤ r) (hc : C ⊆ bs (4*n)) (hd : 4*r.toNat ≤ C.card)
    (hK : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ n^3 → ∀ P : Finset ZZ,
      (∀ p ∈ P, pyV p = k) → (P.card : ℝ) ≤ K) :
    ∃ S : Finset ℤ, (C.card : ℝ)^2 ≤ (r : ℝ)^2*4*K*S.card ∧
      ∀ s ∈ S, 0 < s ∧ s ≤ (↑(n^2) : ℤ) ∧
        ∃ x ∈ C, ∃ y ∈ C, x^2-y^2 = r*s := by
  have hr0 : 0 < r := by omega
  let residues := Ico 0 r
  let T (z : ℤ) := C.filter fun x => x^2 % r = z
  obtain ⟨z,_,hm⟩ := residues.exists_max_image (fun z => (T z).card)
    ⟨0,mem_Ico.mpr ⟨le_rfl,hr0⟩⟩
  let A := T z
  have ha : C.card ≤ r.toNat * A.card := by
    have sub : C ⊆ residues.biUnion T := by
      intro x hx
      refine mem_biUnion.mpr ⟨x^2 % r, mem_Ico.mpr ⟨Int.emod_nonneg _ hr0.ne',
        Int.emod_lt_of_pos _ hr0⟩,mem_filter.mpr ⟨hx,rfl⟩⟩
    have h := (card_le_card sub).trans (card_biUnion_le_card_mul residues T A.card hm)
    simpa only [residues, Int.card_Ico, sub_zero] using h
  have ha4 : 4 ≤ A.card := Nat.le_of_mul_le_mul_left
    (by rw [mul_comm] at hd; exact hd.trans ha) (by omega : 0 < r.toNat)
  let P := posPairs A
  let f (p : ZZ) := pyV p / r
  let S := P.image f
  have quot (p : ZZ) (hp : p ∈ P) : 0 < pyV p ∧ pyV p ≤ 16*(↑(n^2) : ℤ) ∧
      pyV p = r * f p ∧ p.1 ∈ C ∧ p.2 ∈ C := by
    obtain ⟨hp,hlt⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hxc,hxz⟩ := mem_filter.mp hx
    obtain ⟨hyc,hyz⟩ := mem_filter.mp hy
    have he : Int.ModEq r (p.2^2) (p.1^2) := hyz.trans hxz.symm
    refine ⟨sub_pos.mpr hlt,?_,(Int.mul_ediv_cancel' he.dvd).symm,hxc,hyc⟩
    calc
      _ ≤ p.1^2 := sub_le_self _ (sq_nonneg _)
      _ ≤ (↑(4*n) : ℤ)^2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ ↑(4*n))]; exact mem_bs_abs.mp (hc hxc))
      _ = _ := by push_cast; ring
  have hval (s : ℤ) (hs : s ∈ S) : 0 < r*s ∧ r*s ≤ 16*(↑(n^2) : ℤ) ∧
      ∃ x ∈ C, ∃ y ∈ C, x^2-y^2 = r*s := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    obtain ⟨h₁,h₂,e,hx,hy⟩ := quot p hp
    rw [← e]
    exact ⟨h₁,h₂,p.1,hx,p.2,hy,rfl⟩
  refine ⟨S,?_,?_⟩
  · have hcard : (P.card : ℝ) ≤ K * S.card := by
      have he := sum_card_fiberwise_eq_card_filter P S f
      rw [filter_eq_self.mpr (fun p hp => mem_image_of_mem f hp)] at he
      calc
        _ = ∑ s ∈ S, ((P.filter fun p => f p = s).card : ℝ) := by rw [← he, Nat.cast_sum]
        _ ≤ ∑ _ ∈ S, K := by
          apply sum_le_sum
          intro s hs
          obtain ⟨h₁,h₂,_⟩ := hval s hs
          apply hK (r*s) h₁.ne'
          · have : 16 * n^2 ≤ n^3 := by
              simpa [pow_succ' n 2] using Nat.mul_le_mul_right (n^2) hn
            omega
          · intro p hp
            obtain ⟨hp,e⟩ := mem_filter.mp hp
            rw [← e]
            exact (quot p hp).2.2.1
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    have hh : C.card^2 ≤ r.toNat^2 * (4*P.card) := by
      apply le_trans (Nat.pow_le_pow_left ha 2)
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (many_posPairs ha4)
    have hreal : (C.card : ℝ)^2 ≤ (r : ℝ)^2 * (4*P.card) := by
      rw [← Int.toNat_of_nonneg hr0.le, Int.cast_natCast]
      exact_mod_cast hh
    calc
      _ ≤ _ := hreal
      _ = (r : ℝ)^2*4*P.card := by ring
      _ ≤ (r : ℝ)^2*4*(K*S.card) := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = _ := by ring
  · intro s hs
    obtain ⟨h₁,h₂,h⟩ := hval s hs
    exact ⟨pos_of_mul_pos_right h₁ hr0.le,le_of_mul_le_mul_left
      (h₂.trans (mul_le_mul_of_nonneg_right hr (by positivity))) hr0,h⟩

private theorem dense_diffs {C : Dom} {r : Z} (hd : rH ≪ₛ sz C)
    (hc : ∀ᶠ i in U, C i ⊆ bs (4*R i)) (hm : Mild (vz r)) (hr : ∀ᶠ i in U, 16 ≤ r i) :
    ∃ S : Dom, qH ≪ₛ sz S ∧ ∀ᶠ i in U, ∀ s ∈ S i, 0 < s ∧ s ≤ (Q i : ℤ) ∧
      ∃ x ∈ C i, ∃ y ∈ C i, x^2-y^2 = r i*s := by
  have hl : 4*vz r ≤ sz C := by
    by_contra! h
    have h' := hd.mild (((mild_num 4).mul hm).mono (sz_nonneg _) h.le)
    exact lt_irrefl _ h'.lt_rH
  obtain ⟨K,hK,hrep⟩ := reps_mild 3
  obtain ⟨S,hS⟩ := ev_ex.mp (show ∀ᶠ i in U, ∃ S : Finset ℤ,
      ((C i).card : ℝ)^2 ≤ (r i : ℝ)^2*4*K i*S.card ∧ ∀ s ∈ S, 0 < s ∧ s ≤ (Q i : ℤ) ∧
        ∃ x ∈ C i, ∃ y ∈ C i, x^2-y^2 = r i*s from by
    filter_upwards [hc,hr,vle.mp hl,R_atTop 16,hrep] with i hci hri hli hi hki
    apply finite_diffs hi hri hci
    · change 4*(r i : ℝ) ≤ ↑(C i).card at hli
      rw [← Int.toNat_of_nonneg (by omega : 0 ≤ r i), Int.cast_natCast] at hli
      exact_mod_cast hli
    · intro k h₁ h₂ P hp
      exact hki.2 k h₁ h₂ P (Or.inr (Or.inr hp)))
  refine ⟨S,?_,hS.mono fun _ hi => hi.2⟩
  rw [qH_eq]
  apply (hd.pow 2).trans
  apply SLe.intro (((hm.pow 2).mul (mild_num 4)).mul hK) (sq_nonneg _)
  exact vle.mpr (hS.mono fun _ hi => hi.1)

/-! ## List algebra for the rectangle -/

private def act (F : TF) (x : Z) : TF := fun i t => F i (x i*t)

private def skew (J : TF) (x y : Z) : TF := x • act J y - y • act J x

private def expr (F G : TF) (x y : Z) : TF :=
  x • act (F-G) x - y • act (F-G) y + skew (F+G) x y

variable {F G J : TF}

private theorem act_add (hf : Flat F) (x y : Z) :
    Listed 0 bM (act F (x+y) - act F x - act F y) := by
  apply (hf.defect (s := bM) (fun i t => x i*t) (fun i t => y i*t)).congr
  filter_upwards with i t _
  simp only [act, Pi.sub_apply, Pi.add_apply, add_mul]

private theorem act_sub (hf : Flat F) (x y : Z) :
    Listed 0 bM (act F (x-y) - act F x + act F y) := by
  apply (hf.defect_sub (s := bM) (fun i t => x i*t) (fun i t => y i*t)).congr
  filter_upwards with i t _
  simp only [act, Pi.sub_apply, Pi.add_apply, sub_mul]

/-- Expanding the two arguments only uses exact lists, so even the large
multipliers in the original relation do not magnify the error. -/
private theorem expand (hf : Flat F) (hg : Flat G) (x y : Z)
    (h : Listed (qH/nH) bM ((x-y) • act F (x+y) - (x+y) • act G (x-y))) :
    Listed (qH/nH) bM (expr F G x y) := by
  have h' := (h.sub ((act_add hf x y).smul_zero (x-y)).of_zero).add
    ((act_sub hg x y).smul_zero (x+y)).of_zero
  convert h' using 1
  rw [expr, skew, show act (F-G) x = act F x - act G x from rfl,
    show act (F-G) y = act F y - act G y from rfl,
    show act (F+G) x = act F x + act G x from rfl,
    show act (F+G) y = act F y + act G y from rfl]
  simp only [smul_sub, smul_add, add_smul, sub_smul]
  abel

private theorem listed_expr (h : TRel F G) (hf : Flat F) (hg : Flat G) :
    ∃ S : ℕ → Finset ZZ, qH ≪ₛ sz S ∧ (∀ᶠ i in U, S i ⊆ box (4*R i)) ∧
      ∀ c d : Z, (∀ᶠ i in U, (c i,d i) ∈ S i) →
        Listed (qH/nH) bM (expr F G (c^2) (d^2)) := by
  obtain ⟨S,K,hd,hm,hS⟩ := h
  refine ⟨S,hd,hS.mono fun _ hi p hp => (hi p hp).1,?_⟩
  intro c d hcd
  apply expand hf hg
  obtain ⟨A,hA⟩ := ev_ex.mp ((hS.and hcd).mono fun _ hi => (hi.1 _ hi.2).2)
  refine ⟨fun i => K i * Q i / N i,A,?_,
    hm.mono (sz_nonneg _) (vle.mpr (hA.mono fun _ hi => hi.1)),hA.mono fun _ hi => hi.2⟩
  change val K * qH / nH ≪ₛ qH / nH
  rw [mul_div_assoc]
  exact SLe.smul hm (SLe.refl _)

private theorem sub_first (hj : Flat (F+G)) {x z y : Z}
    (hx : Listed (qH/nH) bM (expr F G x y))
    (hz : Listed (qH/nH) bM (expr F G z y)) :
    Listed (qH/nH) bM (x • act (F-G) x - z • act (F-G) z + skew (F+G) (x-z) y) := by
  convert (hx.sub hz).sub ((act_sub hj x z).smul_zero y).of_zero using 1
  simp only [expr, skew, smul_sub, smul_add, sub_smul]
  abel

/-- A difference in the second argument cancels any common `C`. -/
private theorem sub_second (hj : Flat J) {C : TF} {k y z : Z}
    (hy : Listed (qH/nH) bM (C + skew J k y))
    (hz : Listed (qH/nH) bM (C + skew J k z)) :
    Listed (qH/nH) bM (skew J k (y-z)) := by
  convert (hy.sub hz).add ((act_sub hj y z).smul_zero k).of_zero using 1
  simp only [skew, smul_sub, smul_add, sub_smul]
  abel

private theorem rectangle (hj : Flat (F+G)) {S : ℕ → Finset ZZ} {a b c c' d : Z}
    (h : ∀ x y : Z, (∀ᶠ i in U, (x i,y i) ∈ S i) →
      Listed (qH/nH) bM (expr F G (x^2) (y^2)))
    (hc : ∀ᶠ i in U, (c i,d i) ∈ edge (edge (S i) (a i)) (b i))
    (hc' : ∀ᶠ i in U, (c' i,d i) ∈ edge (edge (S i) (a i)) (b i)) :
    Listed (qH/nH) bM (skew (F+G) (c^2-c'^2) (2*a*b)) := by
  have row (y : Z) (h₁ : ∀ᶠ i in U, (c i,y i) ∈ S i) (h₂ : ∀ᶠ i in U, (c' i,y i) ∈ S i) :=
    sub_first hj (h c y h₁) (h c' y h₂)
  have pair (y : Z) (h₁ : ∀ᶠ i in U, (c i,y i) ∈ edge (S i) (a i))
      (h₂ : ∀ᶠ i in U, (c' i,y i) ∈ edge (S i) (a i)) :=
    sub_second hj
      (row (y+a) (h₁.mono fun _ hi => (mem_filter.mp hi).2) (h₂.mono fun _ hi => (mem_filter.mp hi).2))
      (row y (h₁.mono fun _ hi => (mem_filter.mp hi).1) (h₂.mono fun _ hi => (mem_filter.mp hi).1))
  rw [show 2*a*b = ((d+b+a)^2-(d+b)^2) - ((d+a)^2-d^2) by ring]
  apply sub_second hj (C := 0)
  · rw [zero_add]
    exact pair (d+b) (hc.mono fun _ hi => (mem_filter.mp hi).2)
      (hc'.mono fun _ hi => (mem_filter.mp hi).2)
  · rw [zero_add]
    exact pair d (hc.mono fun _ hi => (mem_filter.mp hi).1)
      (hc'.mono fun _ hi => (mem_filter.mp hi).1)

/-- Pass from lists for arbitrary sequences of dilations to simultaneous
bounds on the number of centres and the error, uniformly in the dilation. -/
private theorem dilates_of_listed {S : Dom} {I : TF} (hd : qH ≪ₛ sz S)
    (hs : ∀ᶠ i in U, ∀ s ∈ S i, 0 < s ∧ s ≤ (Q i : ℤ))
    (h : ∀ s : Z, (∀ᶠ i in U, s i ∈ S i) →
      Listed (qH/nH) bM (fun i t => I i (s i*t) - s i • I i t)) : Dilates I := by
  let P (i : ℕ) (s : ℤ) (n : ℕ) := s ∈ S i → ∃ A : Finset Tor,
    A.card ≤ n ∧ ∀ t ∈ bM i, ∃ a ∈ A,
      ‖(I i (s*t) - s • I i t) - a‖ ≤ (n : ℝ) * Q i / N i
  obtain ⟨k,hk,hp⟩ : ∃ k : ℕ → ℕ, Mild (vn k) ∧ ∀ᶠ i in U, ∀ s, ∃ n ≤ k i, P i s n := by
    apply uniform_forall
    intro s
    rcases ev_cases (fun i => s i ∈ S i) with he|he
    · obtain ⟨B,A,hb,ha,h⟩ := h s he
      obtain ⟨b,hm,h0,hb⟩ := hb.bound
      obtain ⟨n,hn,he⟩ := mild_majorant (ha.add hm)
      have hsum := (le_abs_self _).trans he
      have hca : sz A ≤ vn n := (le_add_of_nonneg_right h0).trans hsum
      have hbn : b ≤ vn n := (le_add_of_nonneg_left (sz_nonneg _)).trans hsum
      have hB : val B ≤ vn n * qH / nH := by
        rw [mul_div_assoc]
        rw [abs_of_pos (div_pos qH_pos nH_pos)] at hb
        exact (le_abs_self _).trans (hb.trans
          (mul_le_mul_of_nonneg_right hbn (div_pos qH_pos nH_pos).le))
      refine ⟨n,hn,?_⟩
      filter_upwards [vn_le.mp hca,vle.mp hB,h] with i hi hbi hli _
      refine ⟨A i,hi,?_⟩
      intro t ht
      obtain ⟨a,ha,hea⟩ := hli t ht
      exact ⟨a,ha,hea.trans hbi⟩
    · exact ⟨fun _ => 0, by simpa [vn] using (show Mild (rc 0) from mild_zero),
        he.mono fun _ hi hm => (hi hm).elim⟩
  refine ⟨S,fun i => k i,hd,hk,?_⟩
  filter_upwards [hs,hp] with i hi hpi s hsi
  obtain ⟨n,hn,h⟩ := hpi s
  obtain ⟨A,ha,hl⟩ := h hsi
  refine ⟨(hi s hsi).1,(hi s hsi).2,A,Nat.cast_le.mpr (ha.trans hn),?_⟩
  intro t ht
  obtain ⟨a,ha,hea⟩ := hl t ht
  exact ⟨a,ha,hea.trans (by gcongr)⟩

end RectDil

open RectDil in
/-- Rectangular subtraction gives dense dilations of `F + G` after a single
positive moderate rescaling, without any estimate on `F - G`. -/
theorem TRel.get_dilates [Scale] {F G : TF} (h : TRel F G) (hf : Flat F) (hg : Flat G) :
    ∃ r : ℕ → ℤ, Mild (vz r) ∧ (∀ᶠ i in U, 0 < r i) ∧
      Dilates (fun i t => (F+G) i (r i*t)) := by
  obtain ⟨S,hd,hs,hexpr⟩ := listed_expr h hf hg
  -- Both overlaps are taken in the full set of pairs; only then fix `d`.
  obtain ⟨a,hma,ha,hda⟩ := dense_edge hd hs
  have hsa : ∀ᶠ i in U, edge (S i) (a i) ⊆ box (4*R i) :=
    hs.mono fun _ hi => (filter_subset _ _).trans hi
  obtain ⟨b,hmb,hb,hdb⟩ := dense_edge hda hsa
  obtain ⟨d,C,hdC,hC⟩ := slice_dense hdb (hsa.mono fun _ hi => (filter_subset _ _).trans hi)
  let r : Z := 2*a*b
  have hm : Mild (vz r) := by
    have e : vz r = 2*vz a*vz b := by
      to_ev
      filter_upwards with i
      simp only [r, Pi.mul_apply, Pi.ofNat_apply, Int.cast_mul, Int.cast_ofNat]
    rw [e]
    exact ((mild_num 2).mul hma).mul hmb
  have hr : ∀ᶠ i in U, 16 ≤ r i := by
    filter_upwards [ha,hb] with i hi hj
    change 16 ≤ 2*a i*b i
    have := mul_le_mul hi hj (by norm_num) (by omega)
    rw [mul_assoc]; omega
  have hp : ∀ᶠ i in U, 0 < r i := hr.mono fun _ hi => by omega
  obtain ⟨D,hdD,hD⟩ := dense_diffs hdC (hC.mono fun _ hi => hi.1) hm hr
  refine ⟨r,hm,hp,dilates_of_listed hdD (hD.mono fun _ hi s hs =>
    ⟨(hi s hs).1,(hi s hs).2.1⟩) ?_⟩
  intro s hs
  obtain ⟨x,hx⟩ := ev_ex.mp ((hD.and hs).mono fun _ hi => (hi.1 _ hi.2).2.2)
  obtain ⟨y,hy⟩ := ev_ex.mp (hx.mono fun _ hi => hi.2)
  have hxy := rectangle (hf.add hg) (a := a) (b := b) (c := x) (c' := y) (d := d) hexpr
    ((hC.and hx).mono fun _ hi => hi.1.2 _ hi.2.1)
    ((hC.and hy).mono fun _ hi => hi.1.2 _ hi.2.1)
  -- The skew expression with first argument `r*s` is minus `r` times the defect.
  apply Listed.of_smul (k := r) _ (hp.mono fun _ hi => hi.ne') hm
  apply hxy.neg.congr
  filter_upwards [hy] with i hi t _
  change -((x i^2-y i^2) • (F+G) i (r i*t) - r i • (F+G) i ((x i^2-y i^2)*t)) =
    r i • ((F+G) i (r i*(s i*t)) - s i • (F+G) i (r i*t))
  rw [hi.2, neg_sub, smul_sub, mul_smul, mul_assoc]

end E773
