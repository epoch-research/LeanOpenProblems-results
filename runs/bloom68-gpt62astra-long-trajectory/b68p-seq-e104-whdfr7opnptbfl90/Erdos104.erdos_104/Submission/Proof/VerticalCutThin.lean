import Submission.Proof.VerticalCutChart

/-! Pass to simple auxiliary rosters at fixed density, with explicit losses. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MesoPack
open scoped Classical

private def K (e : ℝ) : ℕ := ⌈2/e⌉₊+1
private def nextDensity (e : ℝ) := e/(2*K e)
private theorem next_pos {e : ℝ} (h : 0<e) : 0<nextDensity e := div_pos h (by dsimp [K]; positivity)
private theorem thin_dense {T : Table} {n : ℕ} {e : ℝ} (he : 0<e) (mass : e*(n:ℝ)^2<T.sites.card) (sz : T.pins.card ≤ n)
    (i : Fin 3) {A : Type*} (key : ℂ → A) (cap : ∀ a, (T.sites.filter (fun z ↦ key (T.w z i)=a)).card≤n) :
    ∃ S ⊆ T.sites, Set.InjOn key (S.image (fun z ↦ T.w z i)) ∧ nextDensity e*(n:ℝ)^2<S.card := by
  obtain ⟨S,hs,inj,pay⟩ := thin_one T.pins T.sites (fun z ↦ T.w z i) key (fun z hz ↦ T.pin_mem z hz i) sz (Nat.succ_pos ⌈2/e⌉₊) cap
  have kp : (0:ℝ)<K e := by dsimp [K]; positivity
  have a : 2/e ≤ (K e:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have p : (K e:ℝ)*T.sites.card ≤ (n:ℝ)^2+(K e:ℝ)^2*S.card := by exact_mod_cast pay
  refine ⟨S,hs,inj,?_⟩; dsimp [nextDensity]; rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  by_contra! bad
  nlinarith only [mul_lt_mul_of_pos_left mass kp,p,mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp a) (sq_nonneg (n:ℝ)),mul_le_mul_of_nonneg_left bad kp.le]

private theorem eq_cost {T : Table} {D : ℕ} (C : Chart T D) (inj : Set.InjOn (name ∘ C.graph 1) (pinsAt T 1)) :
    (T.sites.filter (fun z ↦ ¬(C.atG 0 z).Distinct (C.atG 1 z))).card ≤ 2*T.pins.card := by
  let bad := T.sites.filter (fun z ↦ ¬(C.atG 0 z).Distinct (C.atG 1 z))
  have same {z : ℂ} (hz : z∈bad) : name (C.atG 0 z)=name (C.atG 1 z) := by
    have d (j : Fin 2) : (C.atG j z).den≠0 := fun e ↦ C.definedAt z (mem_filter.mp hz).1 j (by change (C.atG j z).den.eval _=0; simp [e])
    exact (RatFunc.mk_eq_mk (d 0) (d 1)).mpr (not_not.mp (mem_filter.mp hz).2)
  apply (card_le_mul_card_image (f := fun z ↦ T.w z 0) bad 2 ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card (image_subset_iff.mpr fun z hz ↦ T.pin_mem z (mem_filter.mp hz).1 0)))
  intro p hp; obtain ⟨h,hh,rfl⟩ := mem_image.mp hp
  apply Audit104.CrossPower.two_circle_card_le_two ((T.distinct h (mem_filter.mp hh).1).ne (by decide : (0:Fin 3)≠1)) (r := 1) (s := 1)
  intro z hz; obtain ⟨hb,eq⟩ := mem_filter.mp hz; have hs := (mem_filter.mp hb).1
  have eq' : T.w z 1=T.w h 1 := inj (mem_image_of_mem _ hs) (mem_image_of_mem _ (mem_filter.mp hh).1) ((same hb).symm.trans ((congrArg (name ∘ C.graph 0) eq).trans (same hh)))
  rw [←eq,←eq']; exact ⟨T.incident z hs _,T.incident z hs _⟩

/-- The new density, hence every subsequent choice of cut constants, is
fixed before scale or parent. Each retained auxiliary point remains the
ORIGINAL point of its physical site. -/
theorem regularize (ε : ℝ) (he : 0<ε) : ∃ δ> (0:ℝ), ∃ N : ℕ, ∀ n≥N, ∀ {T : Table} {D : ℕ} (C : Chart T D),
    T.pins.card≤n → ε*(n:ℝ)^2 < T.sites.card → ∃ S : Finset ℂ, ∃ sub : S⊆T.sites,
      δ*(n:ℝ)^2<S.card ∧ (C.restrict sub).regular := by
  let u := nextDensity ε; let v := nextDensity u; let w := nextDensity v
  have up := next_pos he; have vp := next_pos up; have wp := next_pos vp
  obtain ⟨N,hn⟩ := exists_nat_gt (4/w)
  refine ⟨w/2,half_pos wp,N,?_⟩; intro n big T D C sz mass
  obtain ⟨S,hs,A,m⟩ := thin_dense he mass sz 0 (name ∘ C.graph 0) (fun a ↦ (C.name_cap 0 _ (filter_subset ..) a (fun _ h ↦ (mem_filter.mp h).2)).trans sz)
  let U := T.restrict S hs; let C₁ := C.restrict hs
  have su : U.pins.card≤n := (card_le_card (T.used_subset hs)).trans sz
  obtain ⟨R,hr,B,m'⟩ := thin_dense (T := U) up m su 1 (name ∘ C.graph 1) (fun a ↦ (C₁.name_cap 1 _ (filter_subset ..) a (fun _ h ↦ (mem_filter.mp h).2)).trans su)
  let V := U.restrict R hr; let C₂ := C₁.restrict hr
  have sv : V.pins.card≤n := (card_le_card (U.used_subset hr)).trans su
  obtain ⟨L,hl,X,m''⟩ := thin_dense (T := V) vp m' sv 2 C.vertical (fun a ↦ (C₂.x_cap _ (filter_subset ..) a (fun _ h ↦ (mem_filter.mp h).2)).trans sv)
  let W := V.restrict L hl; let C₃ := C₂.restrict hl
  let test (z : ℂ) := (C.atG 0 z).Distinct (C.atG 1 z)
  let Z := L.filter test
  have sub : Z ⊆ L := filter_subset ..; have hL : L ⊆ R := hl; have hR : R ⊆ S := hr
  have bill := (eq_cost C₃ (B.mono (image_subset_image hL))).trans (Nat.mul_le_mul_left _ ((card_le_card (V.used_subset hl)).trans sv))
  have bn : ((L.filter fun z ↦ ¬ test z).card:ℝ) ≤ 2*n := by exact_mod_cast bill
  have total : (Z.card:ℝ)+(L.filter fun z ↦ ¬test z).card=L.card := by exact_mod_cast card_filter_add_card_filter_not (s := L) test
  have enough := (div_lt_iff₀ wp).mp (hn.trans_le (Nat.cast_le.mpr big))
  refine ⟨Z,sub.trans (hL.trans (hR.trans hs)),?_,?_,X.mono (image_subset_image sub),fun z hz ↦ (mem_filter.mp hz).2⟩
  · change w*(n:ℝ)^2<L.card at m''; nlinarith only [m'',bn,total,mul_le_mul_of_nonneg_right enough.le (Nat.cast_nonneg n)]
  · intro j; fin_cases j; exact A.mono (image_subset_image (sub.trans (hL.trans hR))); exact B.mono (image_subset_image (sub.trans hL))

end
end Research104.VerticalCut
