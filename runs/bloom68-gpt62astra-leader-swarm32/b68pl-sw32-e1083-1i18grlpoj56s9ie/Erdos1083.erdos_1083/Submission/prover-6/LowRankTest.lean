import Submission.DistanceEstimateImports

/-! # Low Rank Test and its supporting estimates -/

section File_CayleyPlane
/-  # Cayley motion lines in the Euclidean plane -/
namespace Erdos1083.CayleyPlane
noncomputable section
abbrev Motion := Fin 3 → ℝ
abbrev phys : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
def denom (t : ℝ) : ℂ := ⟨1,-t⟩
def numer (t : ℝ) : ℂ := ⟨1,t⟩
def rot (t : ℝ) : ℂ := numer t / denom t
@[simp] theorem denom_ne (t : ℝ) : denom t ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  norm_num [denom] at e
@[simp] theorem numer_ne (t : ℝ) : numer t ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  norm_num [numer] at e
@[simp] theorem rot_ne_zero (t : ℝ) : rot t ≠ 0 := div_ne_zero (numer_ne _) (denom_ne _)
@[simp] theorem norm_rot (t : ℝ) : ‖rot t‖ = 1 := by
  rw [rot, norm_div]
  have h : numer t = star (denom t) := by apply Complex.ext <;> simp [denom, numer]
  rw [h, norm_star, div_self (norm_ne_zero_iff.mpr (denom_ne t))]
theorem rot_injective : Function.Injective rot := by
  intro t s eq
  obtain h := (div_eq_div_iff (denom_ne t) (denom_ne s)).mp eq
  have hi := congrArg Complex.im h
  simp [denom, numer, Complex.mul_im] at hi
  linarith
theorem one_add_rot_ne (t : ℝ) : 1 + rot t ≠ 0 := by
  intro e
  have h : rot t = -1 := by linear_combination e
  have h' := (div_eq_iff (denom_ne t)).mp h
  have hr := congrArg Complex.re h'
  norm_num [numer, denom] at hr
theorem exists_rot {u : ℂ} (hu : ‖u‖ = 1) (hn : u ≠ -1) : ∃ t : ℝ, rot t = u := by
  have he := Complex.sq_norm u
  rw [hu, one_pow, Complex.normSq_apply] at he
  have hd : 1 + u.re ≠ 0 := by
    intro e
    have hi : u.im = 0 := by nlinarith [sq_nonneg u.im]
    apply hn; apply Complex.ext <;> simp [hi]; linarith
  refine ⟨u.im / (1 + u.re), (div_eq_iff (denom_ne _)).2 ?_⟩
  apply Complex.ext
  · simp [numer, denom, Complex.mul_re]
    field_simp
    linarith
  · simp [numer, denom, Complex.mul_im]
    field_simp
    ring
def pack (t : ℝ) (h : ℂ) : Motion := ![t,h.re,h.im]
def coeff (g : Motion) : ℂ := ⟨g 1, g 2⟩
@[simp] theorem pack_time (t : ℝ) (h : ℂ) : pack t h 0 = t := rfl
@[simp] theorem coeff_pack (t : ℝ) (h : ℂ) : coeff (pack t h) = h := rfl
theorem motion_ext {g h : Motion} (ht : g 0 = h 0) (hc : coeff g = coeff h) : g = h := by
  have h1 := congrArg Complex.re hc
  have h2 := congrArg Complex.im hc
  ext i
  fin_cases i
  exacts [ht, h1, h2]
def move (g : Motion) (a : ℂ) : ℂ := rot (g 0) * a + coeff g / denom (g 0)
theorem move_sub (g : Motion) (a c : ℂ) : move g a - move g c = rot (g 0) * (a - c) := by
  dsimp [move]; ring
def base (a b : ℂ) : Motion := pack 0 (b - a)
def dir (a b : ℂ) : Motion := ![1,(a+b).im,-(a+b).re]
def pt (a b : ℂ) (t : ℝ) : Motion := fun j => base a b j + t * dir a b j
theorem pt_time (a b : ℂ) (t : ℝ) : pt a b t 0 = t := by simp [pt,base,dir]
theorem coeff_pt (a b : ℂ) (t : ℝ) : coeff (pt a b t) = b * denom t - a * numer t := by
  apply Complex.ext <;> simp [coeff,pt,base,dir,pack,denom,numer,Complex.mul_re,Complex.mul_im] <;> ring
def On (g : Motion) (a b : ℂ) : Prop := ∃ t, pt a b t = g
theorem on_iff (g : Motion) (a b : ℂ) : On g a b ↔ move g a = b := by
  constructor
  · rintro ⟨t,rfl⟩
    simp only [move, pt_time, coeff_pt, rot]
    field_simp
    ring
  · intro h
    refine ⟨g 0, motion_ext (pt_time _ _ _) ?_⟩
    rw [coeff_pt]
    simp only [move, rot] at h
    field_simp at h
    linear_combination -h
theorem eq_of_two_matches {g h : Motion} {a b c d : ℂ} (hac : a ≠ c)
    (hab : On g a b) (hcd : On g c d) (hab' : On h a b) (hcd' : On h c d) : g = h := by
  rw [on_iff] at hab hcd hab' hcd'
  have hr : rot (g 0) = rot (h 0) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hac)
    rw [← move_sub, ← move_sub, hab, hcd, hab', hcd']
  have ht := rot_injective hr
  apply motion_ext ht
  rw [move, ht] at hab
  rw [move] at hab'
  exact (div_left_inj' (denom_ne _)).1 (add_left_cancel (hab.trans hab'.symm))
theorem unique_common_label {g h : Motion} (hne : g ≠ h) {z w : ℂ × ℂ}
    (hz : On g z.1 z.2) (hw : On g w.1 w.2)
    (hz' : On h z.1 z.2) (hw' : On h w.1 w.2) : z = w := by
  by_cases eq : z.1 = w.1
  · exact Prod.ext eq (((on_iff ..).1 hz).symm.trans <| (congrArg (move g) eq).trans ((on_iff ..).1 hw))
  · exact (hne (eq_of_two_matches eq hz hw hz' hw')).elim
theorem match_segment {a b c d : ℂ} (hac : a ≠ c) (hN : dist a c = dist b d)
    (hn : a-c ≠ -(b-d)) : ∃! g : Motion, On g a b ∧ On g c d := by
  let u := (b-d)/(a-c)
  have ha := sub_ne_zero.mpr hac
  have hu : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_div, ← dist_eq_norm, ← dist_eq_norm, ← hN, div_self (dist_ne_zero.mpr hac)]
  have hn' : u ≠ -1 := by
    intro e
    have h := (div_eq_iff ha).1 e
    exact hn (by linear_combination h)
  obtain ⟨t,hr⟩ := exists_rot hu hn'
  let h := (b - u*a)*denom t
  let g := pack t h
  have he (a' : ℂ) : move g a' = u*a' + (b-u*a) := by simp [move,g,h,hr]
  have hab : On g a b := (on_iff ..).2 (by rw [he]; ring)
  have hcd : On g c d := by
    rw [on_iff,he]
    have e : b-d = u*(a-c) := ((div_eq_iff ha).1 rfl)
    linear_combination e
  exact ⟨g,⟨hab,hcd⟩,fun _ h' => eq_of_two_matches hac h'.1 h'.2 hab hcd⟩
theorem exists_good_frame (P Q : Finset ℂ) : ∃ q : ℂ, ‖q‖ = 1 ∧
    ∀ a ∈ P, ∀ c ∈ P, a ≠ c → ∀ b ∈ Q, ∀ d ∈ Q, q*(a-c) ≠ -(b-d) := by
  classical
  let bad := ((P ×ˢ P) ×ˢ (Q ×ˢ Q)).image
    (fun z => -(z.2.1 - z.2.2) / (z.1.1 - z.1.2))
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := (Set.infinite_range_of_injective rot_injective).exists_notMem_finset bad
  refine ⟨rot t,norm_rot _,?_⟩
  intro a ha c hc hac b hb d hd h
  apply ht
  exact Finset.mem_image.mpr ⟨((a,c),(b,d)),by simp [ha,hb,hc,hd],
    (div_eq_iff (sub_ne_zero.mpr hac)).2 h.symm⟩
theorem exists_complete_frame (P Q : Finset ℂ) : ∃ q : ℂ, ‖q‖ = 1 ∧
    ∀ a ∈ P, ∀ c ∈ P, a ≠ c → ∀ b ∈ Q, ∀ d ∈ Q, dist a c = dist b d →
      ∃! g : Motion, On g (q*a) b ∧ On g (q*c) d := by
  obtain ⟨q,hq,h⟩ := exists_good_frame P Q
  have hq' : q ≠ 0 := by intro e; simp [e] at hq
  refine ⟨q,hq,?_⟩
  intro a ha c hc hac b hb d hd hN
  apply match_segment ((mul_right_inj' hq').not.mpr hac)
  · simpa [dist_eq_norm, ← mul_sub, norm_mul, hq] using hN
  · simpa [← mul_sub] using h a ha c hc hac b hb d hd
theorem hyperplane_pullback (g : Motion) {n : Fin 3 → ℝ} (hn : n ≠ 0)
    {q : ℂ} (hq : q ≠ 0) : ∃ (v : ℂ) (k : ℝ), v ≠ 0 ∧
    ∀ a b : ℂ, On g (q*a) b → (∑ j, n j * dir (q*a) b j) = 0 → (v*a).re = k := by
  let s : ℂ := ⟨-n 2,-n 1⟩
  have hdot (u b : ℂ) : ∑ j, n j * dir u b j = n 0 + (s*(u+b)).re := by
    simp [Fin.sum_univ_three, dir, s, Complex.mul_re]
    ring
  by_cases hs : s = 0
  · have h1 := congrArg Complex.im hs
    have h2 := congrArg Complex.re hs
    simp [s] at h1 h2
    have h0 : n 0 ≠ 0 := by
      intro e
      apply hn
      ext j; fin_cases j <;> assumption
    refine ⟨1,0,one_ne_zero,?_⟩
    intro a b _ h
    rw [hdot, hs, zero_mul, Complex.zero_re, add_zero] at h
    exact (h0 h).elim
  · refine ⟨s*(1+rot (g 0))*q, -n 0 - (s*(coeff g / denom (g 0))).re,
      mul_ne_zero (mul_ne_zero hs (one_add_rot_ne _)) hq,?_⟩
    intro a b hb h
    rw [hdot, ← (on_iff ..).1 hb, move] at h
    have e : s*(q*a + (rot (g 0)*(q*a)+coeff g/denom (g 0))) =
        (s*(1 + rot (g 0))*q)*a + s*(coeff g/denom (g 0)) := by ring
    rw [e,Complex.add_re] at h
    linarith
theorem star_source_injOn (g : Motion) (q : ℂ) :
    Set.InjOn Prod.fst {z : ℂ × ℂ | On g (q*z.1) z.2} := by
  rintro z hz w hw he
  refine Prod.ext he ?_
  have h := (on_iff ..).1 hz
  rw [he, (on_iff ..).1 hw] at h
  exact h.symm
def Retained (P : Finset ℂ) (T : ℕ) (a c : ℂ) : Prop := a ≠ c ∧
    ∀ (v : ℂ) (k : ℝ), v ≠ 0 → (v*a).re = k → (v*c).re = k →
      (P.filter fun x => (v*x).re = k).card ≤ T
theorem no_retained_in_plane (P : Finset ℂ) (T : ℕ) {q : ℂ} (hq : q ≠ 0)
    (g : Motion) {n : Fin 3 → ℝ} (hn : n ≠ 0) (U : Finset (ℂ × ℂ)) (hsize : T < U.card)
    (hP : ∀ z ∈ U, z.1 ∈ P) (hm : ∀ z ∈ U, On g (q*z.1) z.2)
    (hplane : ∀ z ∈ U, (∑ j, n j * dir (q*z.1) z.2 j) = 0) :
    ∀ z ∈ U, ∀ w ∈ U, ¬Retained P T z.1 w.1 := by
  classical
  obtain ⟨v,k,hv,h⟩ := hyperplane_pullback g hn hq
  have hline (z) (hz : z ∈ U) := h z.1 z.2 (hm z hz) (hplane z hz)
  have hi : (U.image Prod.fst).card = U.card :=
    Finset.card_image_of_injOn ((star_source_injOn g q).mono (fun z hz => hm z hz))
  have hsub : U.image Prod.fst ⊆ P.filter (fun x => (v*x).re=k) :=
    Finset.image_subset_iff.mpr (fun z hz => Finset.mem_filter.mpr ⟨hP z hz,hline z hz⟩)
  intro z hz w hw hret
  exact (not_le_of_gt hsize) (hi ▸ (Finset.card_le_card hsub).trans (hret.2 _ _ hv (hline _ hz) (hline _ hw)))
end
end Erdos1083.CayleyPlane
end File_CayleyPlane

section File_RankForcing
/-  # Hereditary rank forcing and sparse graphs -/
namespace Erdos1083.RankForcing
noncomputable section
open Finset
variable {α : Type*} [DecidableEq α]
private def before (s : Finset α) (o : α → ℕ) (x : α) : Finset α :=
  s.filter fun y => o y < o x
omit [DecidableEq α] in
private theorem before_injOn (s : Finset α) {o : α → ℕ} (hi : Function.Injective o) :
    Set.InjOn (fun x => (before s o x).card) s := by
  have hlt {x y : α} (hx : x ∈ s) (h : o x < o y) : (before s o x).card < (before s o y).card := by
    apply card_lt_card
    apply (ssubset_iff_of_subset _).2
    · exact ⟨x,mem_filter.mpr ⟨hx,h⟩,by simp [before]⟩
    · intro z hz
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,hz'.trans h⟩
  intro x hx y hy he
  exact hi (le_antisymm (not_lt.mp (fun h => (hlt hy h).ne' he))
    (not_lt.mp (fun h => (hlt hx h).ne he)))
omit [DecidableEq α] in
private theorem few_early (s : Finset α) {o : α → ℕ} (hi : Function.Injective o) (b : ℕ) :
    (s.filter fun x => (before s o x).card ≤ b).card ≤ b+1 := by
  rw [← card_range (b+1)]
  refine card_le_card_of_injOn _ (fun x h => mem_range.mpr <| Nat.lt_succ_of_le (mem_filter.mp h).2) ?_
  exact (before_injOn s hi).mono (filter_subset _ _)
private theorem mem_swap_iff {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s) (z : α) :
    (Equiv.swap x y) z ∈ s ↔ z ∈ s := by
  by_cases e : z = x
  · simp [e,hx,hy]
  by_cases e' : z = y
  · simp [e',hx,hy]
  rw [Equiv.swap_apply_of_ne_of_ne e e']
variable [Fintype α]
private abbrev Orders (α : Type*) := Equiv.Perm α
private noncomputable def idx (α : Type*) [Fintype α] (v : α) : ℕ := (Fintype.equivFin α v).val
private def ord (π : Orders α) (v : α) : ℕ := idx α (π v)
omit [DecidableEq α] in
private theorem ord_inj (π : Orders α) : Function.Injective (ord π) := by
  intro a b h
  exact π.injective ((Fintype.equivFin α).injective (Fin.ext h))
private noncomputable def good (s : Finset α) (b : ℕ) (z : α) : Finset (Orders α) :=
  univ.filter (fun π => (before s (ord π) z).card ≤ b)
private theorem good_card_const {s : Finset α} (b : ℕ) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    (good s b x).card = (good s b y).card := by
  classical
  refine card_equiv (Equiv.mulRight (Equiv.swap x y)) (fun π => ?_)
  have h : (before s (ord π) x).card = (before s (ord (π * Equiv.swap x y)) y).card := by
    apply card_equiv (Equiv.swap x y)
    intro z
    simp only [before,mem_filter,ord,Equiv.Perm.mul_apply,Equiv.swap_apply_self,
      Equiv.swap_apply_right,mem_swap_iff hx hy]
    exact mem_filter
  change π ∈ good s b x ↔ π * Equiv.swap x y ∈ good s b y
  simp only [good,mem_filter,mem_univ,true_and,h]
private theorem good_card_mul {s : Finset α} (b : ℕ) {x : α} (hx : x ∈ s) :
    (good s b x).card * s.card ≤ Fintype.card (Orders α) * (b+1) := by
  classical
  calc
    _ = ∑ y ∈ s, (good s b y).card := by
      rw [mul_comm]; exact (sum_const_nat fun y hy => good_card_const b hy hx).symm
    _ = ∑ π : Orders α, (s.filter fun y => (before s (ord π) y).card ≤ b).card := by
      simp only [good,card_filter]; exact sum_comm
    _ ≤ ∑ _π : Orders α, (b+1) := sum_le_sum fun π _ => few_early s (ord_inj π) b
    _ = _ := by simp
variable (R : α → α → Prop) [DecidableRel R]
def deg (s : Finset α) (x : α) : ℕ := (s.filter <| R x).card
omit [Fintype α] in
private theorem rank_le_early {ρ : Finset α → ℕ} {U : Finset α} {q b : ℕ} (h0 : ρ ∅ = 0)
    (hstep : ∀ s ⊆ U, ∀ x ∈ U, x ∉ s → ρ (insert x s) ≤ ρ s + if deg R s x ≤ b then q else 0)
    {o : α → ℕ} (ho : Function.Injective o) :
    ∀ s ⊆ U, ρ s ≤ ∑ y ∈ s, if deg R (before s o y) y ≤ b then q else 0 := by
  classical
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp [h0]
    obtain ⟨x,hx,hm⟩ := exists_max_image s o hne
    let t := s.erase x
    have ht : t ⊆ s := erase_subset ..
    have hxt : x ∉ t := by simp [t]
    have heq : before s o x = t := by
      ext y
      constructor
      · intro h
        obtain ⟨hy,h⟩ := mem_filter.mp h
        exact mem_erase.mpr ⟨fun he => (he ▸ h).false,hy⟩
      · intro h
        obtain ⟨hn,hy⟩ := mem_erase.mp h
        exact mem_filter.mpr ⟨hy,lt_of_le_of_ne (hm _ hy) (fun e => hn (ho e))⟩
    have heq' (y : α) (hy : y ∈ t) : before t o y = before s o y := by
      ext z
      have hm' := hm y (ht hy)
      constructor
      · exact fun h => mem_filter.mpr ⟨ht (mem_filter.mp h).1,(mem_filter.mp h).2⟩
      · intro h
        obtain ⟨hz,hz'⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => (not_lt_of_ge hm') (e ▸ hz'), hz⟩,hz'⟩
    have hi := ih t (erase_ssubset hx) (ht.trans hs)
    have hsu := hstep t (ht.trans hs) x (hs hx) hxt
    have hρ : ρ s ≤ ρ t + if deg R t x ≤ b then q else 0 := by
      simpa only [t,insert_erase hx] using hsu
    rw [← sum_erase_add _ _ hx,heq]
    refine hρ.trans <| Nat.add_le_add_right (hi.trans_eq ?_) _
    exact sum_congr rfl fun y hy => by rw [heq' y hy]
theorem mindeg_le_of_forcing {ρ : Finset α → ℕ} {U : Finset α} {q b d : ℕ} (h0 : ρ ∅ = 0)
    (hstep : ∀ s ⊆ U, ∀ x ∈ U, x ∉ s → ρ (insert x s) ≤ ρ s + if deg R s x ≤ b then q else 0)
    {s : Finset α} (hs : s ⊆ U) (hd : ∀ x ∈ s, d ≤ deg R s x) :
    ρ s * d ≤ q * s.card * (b+1) := by
  classical
  let M := Fintype.card (Orders α)
  let N (y : α) := insert y (s.filter (R y))
  have heq (π : Orders α) (y : α) : (before (N y) (ord π) y).card = deg R (before s (ord π) y) y := by
    apply congrArg card
    ext x
    by_cases ex : x = y
    · simp [N, before, ex]
    · simp only [N,before,mem_filter,mem_insert,ex,false_or]
      tauto
  have hup (y) (hy : y ∈ s) : (good (N y) b y).card * d ≤ M * (b+1) := by
    have hd' : d ≤ (N y).card := (hd y hy).trans <| card_le_card (subset_insert _ _)
    exact (Nat.mul_le_mul_left _ hd').trans (good_card_mul b (mem_insert_self ..))
  have hsum (y : α) : (∑ π : Orders α, if deg R (before s (ord π) y) y ≤ b then q else 0) =
      (good (N y) b y).card * q := by
    simp only [good,card_filter,heq,sum_mul]
    apply sum_congr rfl
    intro π _
    split <;> simp_all
  have hs' : M*(ρ s * d) ≤ M*(q*s.card*(b+1)) := calc
    _ = (∑ _π : Orders α, ρ s) * d := by simp [M,mul_assoc]
    _ ≤ (∑ π : Orders α, ∑ y ∈ s, if deg R (before s (ord π) y) y ≤ b then q else 0)*d :=
      Nat.mul_le_mul_right _ (sum_le_sum fun π _ => rank_le_early R h0 hstep (ord_inj π) s hs)
    _ = ∑ y ∈ s, q*((good (N y) b y).card*d) := by
      rw [sum_comm,sum_mul]
      apply sum_congr rfl
      intro y _
      rw [hsum]; ring
    _ ≤ ∑ _y ∈ s, q*(M*(b+1)) := sum_le_sum fun y hy => Nat.mul_le_mul_left _ (hup y hy)
    _ = _ := by simp; ring
  exact Nat.le_of_mul_le_mul_left hs' Fintype.card_pos
theorem degree_sum_le {ρ : Finset α → ℕ} {U : Finset α} {p q b K : ℕ} (hp : 0 < p)
    (h0 : ρ ∅ = 0) (hstep : ∀ s ⊆ U, ∀ x ∈ U, x ∉ s →
      ρ (insert x s) ≤ ρ s + if deg R s x ≤ b then q else 0)
    (hlow : ∀ s ⊆ U, p*s.card ≤ ρ s) (hK : q*(b+1) ≤ p*K)
    (hsym : ∀ x ∈ U, ∀ y ∈ U, R x y ↔ R y x) :
    ∀ s ⊆ U, ∑ x ∈ s, deg R s x ≤ 2*K*s.card := by
  classical
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    have h : ∃ x ∈ s, deg R s x ≤ K := by
      by_contra! h
      have hv := mindeg_le_of_forcing R h0 hstep hs h
      have hv2 := (Nat.mul_le_mul_right _ (hlow s hs)).trans hv
      have : (p*(K+1))*s.card ≤ (q*(b+1))*s.card := by calc
        _ = p*s.card * (K+1) := by ring
        _ ≤ q*s.card * (b+1) := hv2
        _ = _ := by ring
      have hh := (Nat.le_of_mul_le_mul_right this hne.card_pos).trans hK
      nlinarith
    obtain ⟨x,hx,hdx⟩ := h
    let t := s.erase x
    have ht : t ⊆ s := erase_subset ..
    have he (y : α) : deg R s y = deg R t y + if R y x then 1 else 0 := by
      have hst : s = insert x t := (insert_erase hx).symm
      rw [hst,deg,filter_insert]
      by_cases H : R y x <;> simp [H,deg,t]
    have hh : (∑ y ∈ t, if R y x then 1 else 0) = deg R t x := by
      rw [deg,card_filter]
      apply sum_congr rfl
      intro y hy
      simp only [hsym _ (hs (ht hy)) _ (hs hx)]
    have hdxt : deg R t x ≤ K := (card_le_card (filter_subset_filter _ ht)).trans hdx
    have hcnt : t.card+1 = s.card := card_erase_add_one hx
    calc
      _ = (∑ y ∈ t, deg R s y) + deg R s x := (sum_erase_add _ _ hx).symm
      _ = ((∑ y ∈ t, deg R t y) + deg R t x) + deg R s x := by
        simp_rw [he]; rw [sum_add_distrib,hh]
      _ ≤ (2*K*t.card + K) + K := by gcongr; exact ih t (erase_ssubset hx) (ht.trans hs)
      _ = 2*K*s.card := by rw [← hcnt]; ring
section Linear
variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
def joint (l : α → V →ₗ[k] W) (s : Finset α) : V →ₗ[k] (s → W) := LinearMap.pi fun z => l z.val
omit [DecidableEq α] [Fintype α] in
@[simp] theorem joint_apply (l : α → V →ₗ[k] W) (s : Finset α) (f : V) (z : s) :
    joint l s f z = l z.val f := rfl
omit [Fintype α] [DecidableEq α] in
private theorem ker_joint (l : α → V →ₗ[k] W) (s : Finset α) (f : V) :
    f ∈ (joint l s).ker ↔ ∀ z ∈ s, l z f = 0 := by
  rw [LinearMap.mem_ker,funext_iff]; simp
omit [Fintype α] in
private theorem ker_joint_insert (l : α → V →ₗ[k] W) (s : Finset α) (z : α) :
    (joint l (insert z s)).ker = (joint l s).ker ⊓ (l z).ker := by
  ext f
  change f ∈ _ ↔ f ∈ (joint l s).ker ∧ f ∈ (l z).ker
  rw [ker_joint, ker_joint, LinearMap.mem_ker]
  simp only [forall_mem_insert, and_comm]
theorem degree_sum_of_linear_forcing [FiniteDimensional k V] (l : α → V →ₗ[k] W) {U : Finset α} {p q b K : ℕ}
    (hp : 0 < p) (hsing : ∀ z ∈ U, Module.finrank k (l z).range ≤ q)
    (hlow : ∀ s ⊆ U, p*s.card ≤ Module.finrank k (joint l s).range)
    (hext : ∀ s ⊆ U, ∀ x ∈ U, x ∉ s → ∀ f : V, (∀ y ∈ s, l y f = 0) → l x f ≠ 0 → deg R s x ≤ b)
    (hK : q*(b+1) ≤ p*K) (hsym : ∀ x ∈ U, ∀ y ∈ U, R x y ↔ R y x) :
    ∀ s ⊆ U, ∑ x ∈ s, deg R s x ≤ 2*K*s.card := by
  classical
  apply degree_sum_le R hp (ρ := fun s => Module.finrank k (joint l s).range) _ _ hlow hK hsym
  · have h : joint l ∅ = 0 := by ext f ⟨z,h⟩; exact (notMem_empty _ h).elim
    simp [h]
  · intro s hs x hx hxs
    have h1 := (joint l (insert x s)).finrank_range_add_finrank_ker
    rw [ker_joint_insert] at h1
    have h2 := (joint l s).finrank_range_add_finrank_ker
    have h3 := (l x).finrank_range_add_finrank_ker
    split_ifs with h
    · have h4 := Submodule.finrank_sup_add_finrank_inf_eq (joint l s).ker (l x).ker
      have h5 := Submodule.finrank_le ((joint l s).ker ⊔ (l x).ker)
      have h6 := hsing x hx
      omega
    · have hh : (joint l s).ker ≤ (l x).ker := by
        intro f hf
        by_contra h'
        exact h (hext s hs x hx hxs f ((ker_joint ..).mp hf) h')
      rw [inf_eq_left.mpr hh] at h1
      omega
end Linear
end
end Erdos1083.RankForcing
end File_RankForcing

section File_LowLineEdges
/-  # Low-multiplicity edges for real lines with large complex section rank -/
namespace Erdos1083.LowLineEdges
noncomputable section
open Finset
variable {α X V : Type*}
def On (pt : α → ℝ → X) (g : X) (z : α) : Prop := ∃ t, pt z t = g
def star (L : Finset α) (pt : α → ℝ → X) (g : X) : Finset α := by
  classical exact L.filter (On pt g)
def lowEdges (L : Finset α) (pt : α → ℝ → X) (r : ℕ) : Finset (α × α) := by
  classical exact L.offDiag.filter (fun e => ∃ g, On pt g e.1 ∧ On pt g e.2 ∧ (star L pt g).card < r)
section
variable [AddCommGroup V] [Module ℂ V]
private theorem rank_le_of_natDegree (l : V →ₗ[ℂ] Polynomial ℂ) {D : ℕ}
    (h : ∀ f, (l f).natDegree ≤ D) : Module.finrank ℂ l.range ≤ D+1 := by
  have hm : l.range ≤ Polynomial.degreeLT ℂ (D+1) := by
    rintro _ ⟨f,rfl⟩
    apply Polynomial.mem_degreeLT.mpr
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (h f)))
  let e := Polynomial.degreeLTEquiv ℂ (D+1)
  let b : l.range →ₗ[ℂ] (Fin (D+1) → ℂ) := e.toLinearMap.comp (Submodule.inclusion hm)
  simpa using b.finrank_le_finrank_of_injective (e.injective.comp <| Submodule.inclusion_injective _)
theorem rank_joint_image (l : α → V →ₗ[ℂ] Polynomial ℂ) (L : Finset α) (s : Finset ↥L) [DecidableEq α]
    [FiniteDimensional ℂ V] : Module.finrank ℂ (RankForcing.joint (fun z : L => l z.val) s).range =
      Module.finrank ℂ (RankForcing.joint l (s.image Subtype.val)).range := by
  have h (l' : α → V →ₗ[ℂ] Polynomial ℂ) (f : V) :
      (∀ z ∈ s, l' z f = 0) ↔ ∀ z ∈ s.image Subtype.val, l' z f = 0 := by simp
  have hk : (RankForcing.joint (fun z : L => l z.val) s).ker = (RankForcing.joint l (s.image Subtype.val)).ker := by
    ext f
    change (RankForcing.joint _ _ f = 0) ↔ (RankForcing.joint _ _ f = 0)
    simpa only [funext_iff,RankForcing.joint_apply,Pi.zero_apply,Subtype.forall] using h l f
  have h1 := (RankForcing.joint (fun z : L => l z.val) s).finrank_range_add_finrank_ker
  have h2 := (RankForcing.joint l (s.image Subtype.val)).finrank_range_add_finrank_ker
  rw [hk] at h1
  omega
theorem low_edges_bound [FiniteDimensional ℂ V] (L : Finset α) (pt : α → ℝ → X)
    (l : α → V →ₗ[ℂ] Polynomial ℂ) (value : X → V → ℂ) {m D r K : ℕ} (hm : 0 < m)
    (hdeg : ∀ z ∈ L, ∀ f, (l z f).natDegree ≤ D)
    (hval : ∀ z ∈ L, ∀ (t : ℝ) f, (l z f).eval (t : ℂ) = value (pt z t) f)
    (hrank : ∀ s ⊆ L, m*s.card ≤ Module.finrank ℂ (RankForcing.joint l s).range)
    (hK : (D+1)*(D*r+1) ≤ m*K) : (lowEdges L pt r).card ≤ 2*K*L.card := by
  classical
  have tcard (p : α → Prop) [DecidablePred p] :
      (L.attach.filter fun z => p z.val).card = (L.filter p).card := by
    simp only [card_filter]; exact sum_attach L (fun x => if p x then (1 : ℕ) else 0)
  let R (a b : α) := a ≠ b ∧ ∃ g, On pt g a ∧ On pt g b ∧ (star L pt g).card < r
  let E : ↥L → ↥L → Prop := fun x y => R x y
  let l' (z : ↥L) := l z.val
  have hlow (s : Finset ↥L) (_ : s ⊆ univ) : m*s.card ≤ Module.finrank ℂ (RankForcing.joint l' s).range := by
    have hsub : s.image Subtype.val ⊆ L := image_subset_iff.mpr (fun a _ => a.property)
    simpa only [l',rank_joint_image,card_image_of_injective s Subtype.val_injective] using hrank _ hsub
  have hext (s : Finset ↥L) (_ : s ⊆ univ) (x : ↥L) (_ : x ∈ univ) (_ : x ∉ s)
      (f : V) (hs : ∀ y ∈ s, l' y f = 0) (hx : l' x f ≠ 0) : RankForcing.deg E s x ≤ D*r := by
    let F := l' x f
    let P := (F.roots.toFinset.image (fun t => pt x t.re)).filter (fun g => (star L pt g).card < r)
    have hP : P.card ≤ D := (card_filter_le ..).trans <| card_image_le.trans <|
      F.roots.toFinset_card_le.trans (F.card_roots'.trans (hdeg x x.property f))
    let st (g : X) := L.attach.filter fun z => On pt g z.val
    have hst (g : X) (hg : g ∈ P) : (st g).card ≤ r := by
      have hh := (mem_filter.mp hg).2
      have he : (st g).card = (star L pt g).card := tcard (On pt g)
      exact he.le.trans hh.le
    have hsub : s.filter (E x) ⊆ P.biUnion st := by
      intro y hy
      obtain ⟨hys,_,g,⟨t,ht⟩,⟨u,hu⟩,hsize⟩ := mem_filter.mp hy
      refine mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_image.mpr ⟨(t : ℂ),?_,?_⟩,hsize⟩,
        mem_filter.mpr ⟨mem_attach _ _,⟨u,hu⟩⟩⟩
      · apply Multiset.mem_toFinset.mpr <| (Polynomial.mem_roots hx).mpr ?_
        change (l x f).eval (t : ℂ) = 0
        rw [hval x x.property,ht,← hu,← hval y y.property]
        simp [show l y f = 0 from hs y hys]
      · simpa using ht
    exact (card_le_card hsub).trans <| (card_biUnion_le_card_mul P st r hst).trans
      (Nat.mul_le_mul_right _ hP)
  have h := RankForcing.degree_sum_of_linear_forcing E l' hm
    (fun z _ => rank_le_of_natDegree _ (hdeg z z.property)) hlow hext hK
    (fun x _ y _ => by
      change (_ ∧ ∃ _, _) ↔ (_ ∧ ∃ _, _)
      constructor <;> rintro ⟨hn,g,hg,hg',hsize⟩ <;> exact ⟨hn.symm,g,hg',hg,hsize⟩)
    univ Subset.rfl
  have he (x : ↥L) : RankForcing.deg E univ x = (L.filter (R x.val)).card := by
    rw [RankForcing.deg, univ_eq_attach]; exact tcard (R x.val)
  have heq : lowEdges L pt r = (L ×ˢ L).filter fun z => R z.1 z.2 := by
    ext ⟨z,w⟩
    simp only [lowEdges,R,mem_product,mem_filter,mem_offDiag]
    tauto
  rw [heq,card_filter,sum_product]
  simp_rw [he] at h
  rw [univ_eq_attach, sum_attach L (fun x => (L.filter <| R x).card),card_attach] at h
  simpa only [card_filter] using h
end
end
end Erdos1083.LowLineEdges
end File_LowLineEdges

section File_CayleyRank
/-  # Hereditary section rank of the Euclidean Cayley motion-line family -/
namespace Erdos1083.CayleyRank
noncomputable section
open Finset MvPolynomial CayleyPlane
open scoped ComplexConjugate
abbrev Pol := MvPolynomial (Fin 3) ℂ
abbrev Tests (D : ℕ) := restrictTotalDegree (Fin 3) ℂ D
def coords (g : Motion) : Fin 3 → ℂ := ![↑(g 0),coeff g,conj (coeff g)]
def cb (a b : ℂ) : Fin 3 → ℂ := ![0,b-a,conj b-conj a]
def cv (a b : ℂ) : Fin 3 → ℂ := ![1,-Complex.I*(a+b),Complex.I*(conj a+conj b)]
def lin (a b : ℂ) (t : ℂ) (j : Fin 3) : ℂ := cb a b j + cv a b j * t
private theorem denom_eq (t : ℝ) : denom t = 1 - Complex.I*t := by
  apply Complex.ext <;> simp [denom]
private theorem numer_eq (t : ℝ) : numer t = 1 + Complex.I*t := by
  apply Complex.ext <;> simp [numer]
theorem coord_pt (a b : ℂ) (t : ℝ) : coords (pt a b t) = lin a b t := by
  funext j
  fin_cases j <;> simp [coords,lin,cb,cv,pt_time,coeff_pt,denom_eq,numer_eq] <;> ring
def res (a b : ℂ) : Pol →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (cb a b i) + Polynomial.C (cv a b i) * Polynomial.X
theorem eval_res (a b t : ℂ) (p : Pol) : (res a b p).eval t = eval (lin a b t) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [res]
  | add f g hf hg => simp [hf,hg]
  | mul_X f i h => simp [h, res, lin] at *
theorem degree_res (a b : ℂ) (f : Pol) : (res a b f).natDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  rw [res, aeval_monomial, Polynomial.algebraMap_apply]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans <| (sum_le_sum fun i _ => ?_).trans (le_totalDegree he)
  refine (Polynomial.natDegree_pow_le_of_le _ ?_).trans (Nat.mul_one _).le
  exact Polynomial.natDegree_add_le_of_degree_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
@[simp] theorem res_time (a b : ℂ) : res a b (X 0) = Polynomial.X := by simp [res,cb,cv]
theorem at_I (a b : ℂ) : lin a b Complex.I = ![Complex.I,2*b,-2*conj a] := by
  funext j
  fin_cases j <;> simp [lin,cb,cv] <;> ring_nf <;> rw [Complex.I_sq] <;> ring
private def factor (i : Fin 3) (v : ℂ) : Pol := X i - C v
private theorem degree_factor (i : Fin 3) (v : ℂ) : (factor i v).totalDegree ≤ 1 :=
  (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le
private def select (i : Fin 3) (A : Finset ℂ) (u : ℂ → ℂ) (a : ℂ) : Pol :=
  ∏ v ∈ A.erase a, factor i (u v)
private theorem degree_select (i : Fin 3) (A : Finset ℂ) (u : ℂ → ℂ) (a : ℂ) :
    (select i A u a).totalDegree ≤ A.card := by
  have := (totalDegree_finsetProd (A.erase a) (fun v => factor i (u v))).trans
    (sum_le_sum fun v _ => degree_factor i (u v))
  exact (by simpa [select] using this : (select i A u a).totalDegree ≤ (A.erase a).card).trans
    (card_le_card <| erase_subset ..)
private theorem eval_select {i : Fin 3} {A : Finset ℂ} {u : ℂ → ℂ} (hu : Function.Injective u)
    {a a' : ℂ} (ha' : a' ∈ A) {y : Fin 3 → ℂ} (hy : y i = u a') :
    eval y (select i A u a) ≠ 0 ↔ a' = a := by
  simp only [select,map_prod,factor,map_sub,eval_X,eval_C,hy,prod_ne_zero_iff,sub_ne_zero,ne_eq]
  constructor
  · intro h
    by_contra h'
    exact h _ (mem_erase.mpr ⟨h',ha'⟩) rfl
  · rintro rfl z hz e
    exact (ne_of_mem_erase hz) (hu e).symm
private def selector (P Q : Finset ℂ) (q : ℂ) (z : ℂ × ℂ) : Pol :=
  select 2 P (fun a => -2 * conj (q*a)) z.1 * select 1 Q (fun b => 2*b) z.2
private theorem selector_degree (P Q : Finset ℂ) (q : ℂ) (z : ℂ × ℂ) :
    (selector P Q q z).totalDegree ≤ P.card+Q.card :=
  (totalDegree_mul ..).trans <| Nat.add_le_add (degree_select ..) (degree_select ..)
private theorem diag_selector (P Q : Finset ℂ) {q : ℂ} (hq : q ≠ 0) {z w : ℂ × ℂ} (hw : w ∈ P ×ˢ Q) :
    (res (q*w.1) w.2 (selector P Q q z)).eval Complex.I ≠ 0 ↔ w=z := by
  have hi : Function.Injective (fun a : ℂ => -2 * conj (q*a)) := fun _ _ h =>
    (mul_left_cancel₀ hq <| (starRingEnd ℂ).injective <| mul_left_cancel₀ (by norm_num : (-2:ℂ) ≠ 0) h)
  have hj : Function.Injective (fun b : ℂ => 2*b) := fun _ _ h => mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h
  change _ ↔ w = z
  rw [eval_res,at_I,selector,map_mul,mul_ne_zero_iff,eval_select hi (mem_product.mp hw).1 (by rfl),
    eval_select hj (mem_product.mp hw).2 (by rfl),Prod.ext_iff]
def restr (D : ℕ) (q : ℂ) (z : ℂ × ℂ) : Tests D →ₗ[ℂ] Polynomial ℂ :=
  (res (q*z.1) z.2).toLinearMap.domRestrict (Tests D)
@[simp] theorem restr_apply (D : ℕ) (q : ℂ) (z : ℂ × ℂ) (f : Tests D) :
    restr D q z f = res (q*z.1) z.2 f.val := rfl
set_option maxHeartbeats 600000 in
theorem rank_ge (P Q : Finset ℂ) {q : ℂ} (hq : q ≠ 0) (m : ℕ) (S : Finset (ℂ × ℂ)) (hS : S ⊆ P ×ˢ Q) :
    m*S.card ≤ Module.finrank ℂ (RankForcing.joint (restr (P.card+Q.card+m) q) S).range := by
  classical
  let D := P.card+Q.card+m
  let A : Matrix S S (Polynomial ℂ) := fun i j => res (q*i.val.1) i.val.2 (selector P Q q j.val)
  let ev := Polynomial.evalRingHom Complex.I
  have hval (i j : S) : ev (A i j) ≠ 0 ↔ i=j :=
    (diag_selector P Q hq (hS i.property)).trans Subtype.val_injective.eq_iff
  have hd : ev.mapMatrix A = Matrix.diagonal (fun i => ev (A i i)) := by
    ext i j
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.diagonal_apply]
    split_ifs with h
    · rw [h]
    · exact not_ne_iff.mp (fun he => h ((hval ..).mp he))
  have hdet : A.det ≠ 0 := by
    intro h
    have e := ev.map_det A
    rw [h,map_zero,hd,Matrix.det_diagonal] at e
    exact (prod_ne_zero_iff.mpr fun i _ => (hval i i).mpr rfl) e.symm
  let J := RankForcing.joint (restr D q) S
  let w (s : S × Fin m) : Tests D := ⟨selector P Q q s.1.val * X 0 ^ s.2.val,
    (mem_restrictTotalDegree _ D _).mpr ((totalDegree_mul ..).trans <| Nat.add_le_add
      (selector_degree ..) ((totalDegree_pow ..).trans <| by simp))⟩
  have hInd : LinearIndependent ℂ (fun i => J (w i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h
    let v (i : S) : Polynomial ℂ := ∑ j : Fin m, Polynomial.C (c (i,j)) * Polynomial.X ^ j.val
    have hAv : A.mulVec v = 0 := by
      funext z
      have h' := congrFun h z
      simp only [Finset.sum_apply,Pi.smul_apply,J,RankForcing.joint_apply,Fintype.sum_prod_type] at h'
      simp only [restr_apply,w,Pi.zero_apply,map_mul,map_pow,res_time,Polynomial.smul_eq_C_mul] at h'
      change ∑ i, A z i * v i = 0
      convert h' using 1
      apply sum_congr rfl
      intro i _
      dsimp [v]; rw [mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp [A]; ring
    have hv := Matrix.eq_zero_of_mulVec_eq_zero hdet hAv
    rintro ⟨i,j⟩
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff j.val) (congrFun hv i)
    simpa [v,Polynomial.coeff_X_pow,← Fin.ext_iff,mul_ite] using hc
  let w' (s : S × Fin m) : J.range := ⟨_,⟨w s,rfl⟩⟩
  have h' : LinearIndependent ℂ w' := LinearIndependent.of_comp J.range.subtype hInd
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,mul_comm] using h'.fintype_card_le_finrank
theorem low_edges (P : Finset ℂ) {q : ℂ} (hq : q ≠ 0) (r : ℕ) :
    (LowLineEdges.lowEdges (P ×ˢ P) (fun z t => pt (q*z.1) z.2 t) r).card ≤
      48*(r+1)*P.card^3 := by
  classical
  by_cases he : P.card = 0
  · simp [card_eq_zero.mp he, LowLineEdges.lowEdges]
  have hp : 0 < P.card := Nat.pos_of_ne_zero he
  let D := P.card+P.card+P.card
  let K := 12*(r+1)*P.card
  have hK : (D+1)*(D*r+1) ≤ P.card*K := by
    calc
      _ ≤ (4*P.card)*(3*P.card*r+3*P.card) := by dsimp [D]; gcongr <;> omega
      _ = _ := by dsimp [K]; ring
  have h := LowLineEdges.low_edges_bound (P ×ˢ P) (fun z t => pt (q*z.1) z.2 t) (restr D q)
    (fun g f => eval (coords g) f.val) hp
    (fun z _ f => (degree_res _ _ _).trans ((mem_restrictTotalDegree _ D _).mp f.property))
    (fun z _ t f => (eval_res _ _ _ _).trans (by rw [coord_pt]; rfl))
    (rank_ge P P hq P.card) hK
  apply h.trans
  simp only [card_product, K]
  nlinarith [Nat.zero_le ((r+1)*P.card^3)]
end
end Erdos1083.CayleyRank
end File_CayleyRank

section File_PlanarST
/-  # A polynomial-partition proof of planar point–line incidences -/
namespace Erdos1083.PlanarST
open Finset MvPolynomial
open scoped Polynomial
abbrev Point := Fin 2 → ℝ
abbrev Line := ℝ × ℝ
abbrev BiPoly := MvPolynomial (Fin 2) ℝ
def lineY (l : Line) (t : ℝ) := l.1 * t + l.2
def graphPoint (l : Line) (t : ℝ) : Point := ![t, lineY l t]
def On (x : Point) (l : Line) : Prop := x 1 = lineY l (x 0)
private theorem point_eta (x : Point) : ![x 0,x 1] = x := by ext i; fin_cases i <;> rfl
private theorem on_graph {x : Point} {l : Line} (hx : On x l) : graphPoint l (x 0) = x := by
  rw [graphPoint, ← hx]; exact point_eta x
private theorem eq_line_of_two {a b : Point} {l k : Line} (hab : a ≠ b)
    (ha : On a l) (hb : On b l) (h'a : On a k) (h'b : On b k) : l = k := by
  have h0 : a 0 ≠ b 0 := fun he => hab (by rw [← on_graph ha, he, on_graph hb])
  have hx : l.1 = k.1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (l.1-k.1)*(a 0-b 0)=0 by
      dsimp [On, lineY] at ha hb h'a h'b; linarith only [ha,hb,h'a,h'b])).resolve_right
    exact sub_ne_zero.mpr h0
  exact Prod.ext hx (by have e := ha.symm.trans h'a; simpa [lineY,hx] using e)
noncomputable def traceHom (v : Fin 2 → Polynomial ℝ) : BiPoly →+* Polynomial ℝ :=
  eval₂Hom Polynomial.C v
private theorem trace_eval (v : Fin 2 → Polynomial ℝ) (f : BiPoly) (t : ℝ) :
    ((traceHom v) f).eval t = eval (fun i => (v i).eval t) f := by
  rw [traceHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.polynomial_eval_eval₂]
  have h : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by ext r; simp
  rw [h, eval₂_id]
private theorem trace_degree (v : Fin 2 → Polynomial ℝ) (hv : ∀ i, (v i).natDegree ≤ 1)
    (f : BiPoly) : ((traceHom v) f).natDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a ha
  change (eval₂ Polynomial.C v (monomial a (f.coeff a))).natDegree ≤ _
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (by simp)]
  refine (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (v i ^ a i).natDegree ≤ ∑ i, a i := Finset.sum_le_sum fun i _ =>
            (Polynomial.natDegree_pow_le_of_le _ (hv i)).trans (by simp)
       _ ≤ f.totalDegree := by
            have h := Finset.le_sup (f := fun a : Fin 2 →₀ ℕ => a.sum fun _ k => k) ha
            simpa [totalDegree, Finsupp.sum_fintype] using h
noncomputable def linePolys (l : Line) : Fin 2 → Polynomial ℝ :=
  ![Polynomial.X, Polynomial.C l.1 * Polynomial.X + Polynomial.C l.2]
private theorem linePolys_deg (l : Line) : ∀ i, (linePolys l i).natDegree ≤ 1 := by
  intro i; fin_cases i
  · simp [linePolys]
  · change (Polynomial.C l.1 * Polynomial.X + Polynomial.C l.2).natDegree ≤ 1
    exact (Polynomial.natDegree_add_le ..).trans (max_le ((Polynomial.natDegree_C_mul_le ..).trans
      Polynomial.natDegree_X_le) (by simp))
theorem linePolys_eval (l : Line) (t : ℝ) :
    (fun i => (linePolys l i).eval t) = graphPoint l t := by
  ext i; fin_cases i <;> simp [linePolys, graphPoint, lineY]
open Filter
private theorem lineY_eventually_inj (L : Finset Line) :
    ∀ᶠ t : ℝ in cofinite, Set.InjOn (fun l => lineY l t) (L : Set Line) := by
  classical
  have h (l k : Line) : ∀ᶠ t : ℝ in cofinite, lineY l t = lineY k t → l = k := by
    by_cases H : l = k
    · exact .of_forall fun _ _ => H
    have hz : {t : ℝ | lineY l t = lineY k t}.Subsingleton := by
      intro a ha b hb
      by_contra! hne
      apply H
      exact eq_line_of_two (a := graphPoint l a) (b := graphPoint l b)
        (fun he => hne (congrFun he 0)) rfl rfl ha hb
    filter_upwards [hz.finite.eventually_cofinite_notMem] with t ht
    exact fun he => (ht he).elim
  filter_upwards [L.eventually_all.mpr (fun l _ => L.eventually_all.mpr (fun k _ => h l k))] with t ht
  exact fun _ ha _ hb => ht _ ha _ hb
theorem card_contained (L : Finset Line) (F : BiPoly) (hF : F ≠ 0)
    (h : ∀ l ∈ L, traceHom (linePolys l) F = 0) : L.card ≤ F.totalDegree := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, eval x F ≠ 0 := by
    by_contra! h0; apply hF; apply MvPolynomial.funext; simpa using h0
  let u : Fin 2 → Polynomial ℝ := ![Polynomial.X, Polynomial.C (x 1)]
  have hu : traceHom u F ≠ 0 := by
    intro e; apply hx
    have h := congrArg (Polynomial.eval (x 0)) e
    rw [trace_eval] at h
    have he : (fun i => (u i).eval (x 0)) = x := by ext i; fin_cases i <;> simp [u]
    simpa [he] using h
  obtain ⟨t, hti, htv⟩ := ((lineY_eventually_inj L).and
    (Polynomial.finite_setOfPred_isRoot hu).eventually_cofinite_notMem).exists
  let v : Fin 2 → Polynomial ℝ := ![Polynomial.C t, Polynomial.X]
  have hev (s : ℝ) : (fun i => (v i).eval s) = ![t,s] := by ext i; fin_cases i <;> simp [v]
  have hn : traceHom v F ≠ 0 := by
    intro hz; apply htv
    change (traceHom u F).eval t = 0
    have e := congrArg (Polynomial.eval (x 1)) hz
    rw [trace_eval, hev, Polynomial.eval_zero] at e
    have he : (fun i => (u i).eval t) = ![t,x 1] := by ext i; fin_cases i <;> simp [u]
    rwa [trace_eval, he]
  refine (card_le_card_of_injOn (fun l => lineY l t) (t := (traceHom v F).roots.toFinset)
    (fun l hl => ?_) hti).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (trace_degree v ?_ F)))
  · simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot]
    rw [trace_eval, hev]
    have e := congrArg (Polynomial.eval t) (h l hl)
    simpa only [trace_eval, linePolys_eval, graphPoint, Polynomial.eval_zero] using e
  · intro i; fin_cases i <;> simp [v]
noncomputable def rootRank (p : Polynomial ℝ) (t : ℝ) := (p.roots.toFinset.filter (· < t)).card
private theorem rank_strict {x y z : ℝ} {p : Polynomial ℝ} (hxz : x < z) (hzy : z < y)
    (hz : z ∈ p.roots) : rootRank p x < rootRank p y := by
  classical
  apply card_lt_card
  apply (ssubset_iff_of_subset (show {t ∈ p.roots.toFinset | t < x} ⊆ {t ∈ p.roots.toFinset | t < y} from fun t ht => by obtain ⟨h, h'⟩ := mem_filter.mp ht; exact mem_filter.mpr ⟨h, lt_trans h' (lt_trans hxz hzy)⟩)).mpr
  exact ⟨z, mem_filter.mpr ⟨by simpa using hz, hzy⟩, fun hg => lt_asymm (mem_filter.mp hg).2 hxz⟩
def Nonwall {ι : Type*} (p : ι → BiPoly) (x : Point) := ∀ i, eval x (p i) ≠ 0
noncomputable def signature {ι : Type*} (p : ι → BiPoly) (x : Point) : ι → Bool :=
  fun i => decide (0 < eval x (p i))
private theorem rank_same_sign {ι : Type*} [Fintype ι] (p : ι → BiPoly) (l : Line)
    {a b : Point} (ha : On a l) (hb : On b l) (ha' : Nonwall p a) (hb' : Nonwall p b)
    (hn : traceHom (linePolys l) (∏ i, p i) ≠ 0)
    (hr : rootRank (traceHom (linePolys l) (∏ i, p i)) (a 0) =
      rootRank (traceHom (linePolys l) (∏ i, p i)) (b 0)) : signature p a = signature p b := by
  classical
  let q (i : ι) := traceHom (linePolys l) (p i)
  have he (i : ι) (t : ℝ) : (q i).eval t = eval (graphPoint l t) (p i) := by
    simp only [q, trace_eval, linePolys_eval]
  have aux (x y : ℝ) (hxy : x < y) (hr' : rootRank (traceHom (linePolys l) (∏ i, p i)) x =
      rootRank (traceHom (linePolys l) (∏ i, p i)) y) (i : ι)
      (hnx : (q i).eval x ≠ 0) (hny : (q i).eval y ≠ 0) :
      (0 < (q i).eval x) ↔ 0 < (q i).eval y := by
    have hnot : ¬ ∃ z ∈ Set.Ioo x y, (q i).eval z = 0 := by
      rintro ⟨z, hz, hez⟩
      apply hr'.not_lt (rank_strict hz.1 hz.2 ((Polynomial.mem_roots hn).mpr ?_))
      change Polynomial.eval z (traceHom _ _) = 0
      rw [trace_eval, linePolys_eval, map_prod]
      exact Finset.prod_eq_zero (mem_univ i) (by rwa [he] at hez)
    constructor
    · intro hx; by_contra! hy
      apply hnot; exact intermediate_value_Ioo' hxy.le (q i).continuous.continuousOn
        ⟨lt_of_le_of_ne hy hny,hx⟩
    · intro hy; by_contra! hx
      apply hnot; exact intermediate_value_Ioo hxy.le (q i).continuous.continuousOn
        ⟨lt_of_le_of_ne hx hnx,hy⟩
  funext i
  change decide _ = decide _
  apply decide_eq_decide.mpr
  have heA := he i (a 0); rw [on_graph ha] at heA
  have heB := he i (b 0); rw [on_graph hb] at heB
  rw [← heA, ← heB]
  have h1 : (q i).eval (a 0) ≠ 0 := heA ▸ ha' i
  have h2 : (q i).eval (b 0) ≠ 0 := heB ▸ hb' i
  rcases lt_trichotomy (a 0) (b 0) with hh|hh|hh
  · exact aux _ _ hh hr _ h1 h2
  · rw [hh]
  · exact (aux _ _ hh hr.symm _ h2 h1).symm
private theorem card_image_le_of_refines {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ A, ∀ b ∈ A, f a = f b → g a = g b) : (A.image g).card ≤ (A.image f).card := by
  classical
  apply Finset.card_le_card_of_forall_subsingleton (fun y z => ∃ x ∈ A, g x = y ∧ f x = z)
  · rintro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact ⟨f x, mem_image_of_mem _ hx, x, hx, rfl, rfl⟩
  · intro z _ y hy y' hy'
    obtain ⟨_, x, hx, rfl, hx'⟩ := hy
    obtain ⟨_, w, hw, rfl, hw'⟩ := hy'
    exact h _ hx _ hw (hx'.trans hw'.symm)
theorem card_signatures_line {ι : Type*} [Fintype ι] [DecidableEq (ι → Bool)]
    (p : ι → BiPoly) (l : Line) (S : Finset Point) (h : ∀ x ∈ S, On x l ∧ Nonwall p x)
    (hn : traceHom (linePolys l) (∏ i, p i) ≠ 0) :
    (S.image (signature p)).card ≤ (∏ i, p i).totalDegree + 1 := by
  classical
  let f := traceHom (linePolys l) (∏ i, p i)
  refine (card_image_le_of_refines S (fun x => rootRank f (x 0)) (signature p)
    (fun a ha b hb => rank_same_sign p l (h a ha).1 (h b hb).1 (h a ha).2 (h b hb).2 hn)).trans ?_
  suffices S.image (fun x => rootRank f (x 0)) ⊆ range ((∏ i, p i).totalDegree + 1) by
    simpa only [card_range] using card_le_card this
  intro k hk
  obtain ⟨x,_,rfl⟩ := mem_image.mp hk
  apply mem_range.mpr; apply Nat.lt_succ_of_le
  exact (card_filter_le ..).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (trace_degree _ (linePolys_deg _) _)))
theorem pair_floor {α β : Type*} (S : Finset α) (L : Finset β) (g : β → Finset α)
    (sub : ∀ l ∈ L, g l ⊆ S)
    (uniq : ∀ l ∈ L, ∀ k ∈ L, ∀ a ∈ g l, ∀ b ∈ g l, a ≠ b → a ∈ g k → b ∈ g k → l = k) :
    (∑ l ∈ L, (g l).card) ≤ (L.filter fun l => (g l).Nonempty).card + S.card ^ 2 := by
  classical
  have hh (T : Finset α) : T.card ≤ (if T.Nonempty then 1 else 0) + T.offDiag.card := by
    rw [offDiag_card]; split_ifs with h
    · have h0 := h.card_pos
      cases hu : T.card with
      | zero => omega
      | succ u => cases u <;> (simp [Nat.mul_add,Nat.add_mul]; try omega)
    · simp [not_nonempty_iff_eq_empty.mp h]
  have hd : (L : Set β).PairwiseDisjoint fun l => (g l).offDiag := by
    intro l hl k hk hlk
    exact disjoint_left.mpr fun {v} hv h' => hlk (uniq l hl k hk _ (mem_offDiag.mp hv).1 _
      (mem_offDiag.mp hv).2.1 (mem_offDiag.mp hv).2.2 (mem_offDiag.mp h').1 (mem_offDiag.mp h').2.1)
  have hyp : L.biUnion (fun l => (g l).offDiag) ⊆ S ×ˢ S := by
    intro v hv
    obtain ⟨l, hl, hv⟩ := mem_biUnion.mp hv
    exact mem_product.mpr ⟨sub l hl (mem_offDiag.mp hv).1, sub l hl (mem_offDiag.mp hv).2.1⟩
  calc ∑ l ∈ L, (g l).card ≤ ∑ l ∈ L, ((if (g l).Nonempty then 1 else 0) + (g l).offDiag.card) :=
            sum_le_sum fun l _ => hh _
       _ ≤ _ := by rw [sum_add_distrib, sum_boole, ← card_biUnion hd]
                   exact Nat.add_le_add_left ((card_le_card hyp).trans (by simp [pow_two])) _
noncomputable def incident (P : Finset Point) (l : Line) : Finset Point := by
  classical exact P.filter (fun x => On x l)
@[simp] theorem mem_incident {P : Finset Point} {l : Line} {x : Point} :
    x ∈ incident P l ↔ x ∈ P ∧ On x l := by classical simp [incident]
noncomputable def incidence (P : Finset Point) (L : Finset Line) := ∑ l ∈ L, (incident P l).card
open scoped Classical in
private theorem incidence_dual (P : Finset Point) (L : Finset Line) :
    incidence P L = ∑ x ∈ P, (L.filter fun l => On x l).card := by
  classical
  simp only [incidence, incident, card_filter]; rw [sum_comm]
private theorem incidence_crude (P : Finset Point) (L : Finset Line) :
    incidence P L ≤ P.card + L.card ^ 2 := by
  classical
  rw [incidence_dual]
  apply (pair_floor L P (fun x => L.filter fun l => On x l) (fun _ _ => filter_subset ..) ?_).trans
    (Nat.add_le_add_right (card_filter_le ..) _)
  intro a _ b _ l hl k hk hlk hl' hk'
  by_contra! he
  apply hlk (eq_line_of_two he (mem_filter.mp hl).2 (mem_filter.mp hl').2
    (mem_filter.mp hk).2 (mem_filter.mp hk').2)
open scoped Classical in
private theorem zero_hits {ι : Type*} [Fintype ι] (p : ι → BiPoly) (l : Line) (P : Finset Point)
    (hn : traceHom (linePolys l) (∏ i, p i) ≠ 0) :
    ((incident P l).filter (fun x => ¬ Nonwall p x)).card ≤ (∏ i, p i).totalDegree := by
  classical
  let f := traceHom (linePolys l) (∏ i, p i)
  apply (card_le_card_of_injOn (fun x : Point => x 0) (t := f.roots.toFinset) ?_ ?_).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (trace_degree (linePolys l) (linePolys_deg l) _)))
  · intro x hx
    obtain ⟨hI, hw⟩ := mem_filter.mp hx
    have hg := on_graph (mem_incident.mp hI).2
    change x 0 ∈ f.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (show f ≠ 0 from hn)]
    change _ = (0 : ℝ)
    dsimp only [f]; rw [trace_eval, linePolys_eval, hg, map_prod]
    by_contra hpos; exact hw (fun i => prod_ne_zero_iff.mp hpos i (mem_univ i))
  · intro a ha b hb he
    change a 0 = b 0 at he
    rw [← on_graph (mem_incident.mp (mem_filter.mp ha).1).2, he,
      on_graph (mem_incident.mp (mem_filter.mp hb).1).2]
theorem incidence_colored {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Finset Point) (L : Finset Line) (color : Point → κ) (b k : ℕ)
    (hc : ∀ j, (P.filter (fun x => color x = j)).card ≤ b)
    (hits : ∀ l ∈ L, ((incident P l).image color).card ≤ k) :
    incidence P L ≤ L.card * k + P.card * b := by
  classical
  let C (j) := P.filter (fun x => color x = j)
  have hdecomp (l : Line) : (incident P l).card = ∑ j, (incident (C j) l).card := by
    convert card_eq_sum_card_fiberwise (s := incident P l) (t := univ) (f := color)
        (fun _ _ => mem_univ _) using 1
    congr 1; funext j; congr 1; ext x
    simp [C, and_left_comm, and_comm]
  have h1 (j : κ) : (∑ l ∈ L, (incident (C j) l).card) ≤
      (∑ l ∈ L, if j ∈ (incident P l).image color then 1 else 0) + (C j).card ^ 2 := by
    have hh := pair_floor (C j) L (incident (C j)) (fun l _ => filter_subset ..)
      (fun l _ k _ a ha b hb hn h'a h'b =>
        eq_line_of_two hn (mem_incident.mp ha).2 (mem_incident.mp hb).2
          (mem_incident.mp h'a).2 (mem_incident.mp h'b).2)
    apply hh.trans
    rw [sum_boole]; apply Nat.add_le_add_right; apply card_le_card
    intro l hl
    obtain ⟨hl, x, hx⟩ := mem_filter.mp hl
    obtain ⟨hxC,hxO⟩ := mem_incident.mp hx
    exact mem_filter.mpr ⟨hl,mem_image.mpr ⟨x,mem_incident.mpr ⟨(mem_filter.mp hxC).1,hxO⟩,
      (mem_filter.mp hxC).2⟩⟩
  have h2 : (∑ j, ∑ l ∈ L, if j ∈ (incident P l).image color then 1 else 0) ≤ L.card*k := by
    rw [sum_comm]
    calc (∑ l ∈ L, ∑ j, if j ∈ (incident P l).image color then 1 else 0)
            = ∑ l ∈ L, ((incident P l).image color).card := by
              apply sum_congr rfl; intro l _; simp only [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
         _ ≤ ∑ _ ∈ L, k := sum_le_sum hits
         _ = _ := by simp
  have h3 : (∑ j, (C j).card ^ 2) ≤ P.card*b := by
    calc ∑ j, (C j).card ^ 2 ≤ ∑ j, (C j).card*b :=
            sum_le_sum fun j _ => by rw [sq]; gcongr; exact hc j
         _ = P.card*b := by
            rw [← sum_mul]; congr 1
            exact (card_eq_sum_card_fiberwise (s := P) (t := univ) (f := color) (fun _ _ => mem_univ _)).symm
  rw [incidence, show (fun l => (incident P l).card) = (fun l => ∑ j, (incident (C j) l).card) from funext hdecomp,
    sum_comm]
  apply (sum_le_sum (fun j _ => h1 j)).trans; rw [sum_add_distrib]; exact Nat.add_le_add h2 h3
open scoped Classical in
def Partition2D : Prop := ∀ (P : Finset Point) (r : ℕ),
    ∃ p : Fin (r*2) → BiPoly, (∀ i, p i ≠ 0) ∧ (∑ i, (p i).totalDegree) ≤ 8 * 2^r ∧
      ∀ b, (2^r)^2 * (P.filter (fun x => Nonwall p x ∧ signature p x = b)).card ≤ P.card
theorem partitionParameterBound (hp : Partition2D) (P : Finset Point) (L : Finset Line) (r : ℕ) :
    incidence P L ≤ P.card + (24 * 2^r + 1) * L.card + P.card * (P.card / (2^r)^2) := by
  classical
  obtain ⟨p, hne, hdeg, hparts⟩ := hp P r
  let F := ∏ i, p i
  have Fne : F ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hne i)
  have Fdeg : F.totalDegree ≤ 8*2^r := (totalDegree_finsetProd _ _).trans hdeg
  let contained (l : Line) := traceHom (linePolys l) F = 0
  let L₀ := L.filter contained
  let L₁ := L.filter fun l => ¬ contained l
  let P₁ := P.filter (Nonwall p)
  have L₀size : L₀.card ≤ F.totalDegree := card_contained _ _ Fne (fun _ hl => (mem_filter.mp hl).2)
  have L₀le : L₀.card ≤ L.card := card_filter_le ..
  have L₁le : L₁.card ≤ L.card := card_filter_le ..
  have P₁le : P₁.card ≤ P.card := card_filter_le ..
  have I₀ : incidence P L₀ ≤ P.card + F.totalDegree * L.card :=
    (incidence_crude ..).trans (Nat.add_le_add_left (by rw [sq]; gcongr) _)
  have Isplit : incidence P L = incidence P L₀ + incidence P L₁ :=
    (sum_filter_add_sum_filter_not L contained (fun l => (incident P l).card)).symm
  have hsplit (l : Line) (hl : l ∈ L₁) : (incident P l).card ≤ (incident P₁ l).card + F.totalDegree := by
    have hz := zero_hits p l P (mem_filter.mp hl).2
    have eq : incident P₁ l = (incident P l).filter (Nonwall p) := by
      ext x; simp [P₁, and_comm, and_left_comm]
    rw [eq, ← card_filter_add_card_filter_not (Nonwall p) (s := incident P l)]
    exact Nat.add_le_add_left hz _
  have I₁ : incidence P L₁ ≤ incidence P₁ L₁ + F.totalDegree * L.card := by
    unfold incidence
    refine (sum_le_sum hsplit).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm]; gcongr; exact L₁le
  have Ioff : incidence P₁ L₁ ≤ L₁.card * (F.totalDegree + 1) + P₁.card * (P.card / (2^r)^2) := by
    apply incidence_colored P₁ L₁ (signature p)
    · intro j; apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      simpa [P₁, filter_filter, Nat.mul_comm] using hparts j
    · intro l hl
      apply card_signatures_line
      · intro x hx
        exact ⟨(mem_incident.mp hx).2, (mem_filter.mp (mem_incident.mp hx).1).2⟩
      · exact (mem_filter.mp hl).2
  rw [Isplit]
  calc incidence P L₀ + incidence P L₁
       ≤ (P.card + F.totalDegree * L.card) + ((L₁.card * (F.totalDegree + 1) +
          P₁.card * (P.card / (2^r)^2)) + F.totalDegree * L.card) :=
            Nat.add_le_add I₀ (I₁.trans (Nat.add_le_add_right Ioff _))
     _ ≤ (P.card + (8 * 2^r) * L.card) + ((L.card * (8 * 2^r + 1) +
          P.card * (P.card / (2^r)^2)) + (8*2^r) * L.card) := by gcongr
     _ = _ := by ring
private theorem parameter_real (hp : Partition2D) (P : Finset Point) (L : Finset Line) (r : ℕ) :
    (incidence P L : ℝ) ≤ P.card + (24 * (2 : ℝ)^r + 1) * L.card + (P.card : ℝ)^2 / ((2 : ℝ)^r)^2 := by
  have H := partitionParameterBound hp P L r
  have H' := Nat.cast_le (α := ℝ).mpr H
  push_cast at H'
  refine H'.trans (add_le_add_right ?_ _)
  calc (P.card : ℝ) * ((P.card / (2^r)^2 : ℕ) : ℝ) ≤ P.card * ((P.card : ℝ) / (↑((2^r)^2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity)
       _ = _ := by push_cast; ring
private theorem count_le_sq {P : Finset Point} {L : Finset Line} (h : ∀ l ∈ L, 2 ≤ (incident P l).card) :
    L.card ≤ P.card ^ 2 := by
  classical
  have hq := pair_floor P L (incident P) (fun _ _ => filter_subset ..)
      (fun l _ k _ a ha b hb hn h'a h'b => eq_line_of_two hn (mem_incident.mp ha).2 (mem_incident.mp hb).2
          (mem_incident.mp h'a).2 (mem_incident.mp h'b).2)
  have hh := sum_le_sum h
  simp only [sum_const, nsmul_eq_mul] at hh
  have hc := card_filter_le L (fun l => (incident P l).Nonempty)
  simp only [Nat.cast_id] at hh
  omega
theorem richLines_of_partition (hp : Partition2D) (P : Finset Point) (L : Finset Line) {t : ℕ}
    (ht : 2 ≤ t) (h : ∀ l ∈ L, t ≤ (incident P l).card) :
    (L.card : ℝ) ≤ 1000000 * (P.card : ℝ)^2 / (t : ℝ)^3 + 2 * P.card / t := by
  have hT : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  let T := (t : ℝ)
  let m := (P.card : ℝ)
  let n := (L.card : ℝ)
  change 0 < T at hT
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hn : 0 ≤ n := by dsimp [n]; positivity
  change n ≤ 1000000*m^2/T^3 + 2*m/T
  by_cases hc : T < 100
  · have he : n ≤ m^2 := by dsimp [m, n]; exact_mod_cast count_le_sq (fun l hl => ht.trans (h l hl))
    apply he.trans; apply le_add_of_le_of_nonneg _ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have : T^3 ≤ 100^3 := by gcongr
    nlinarith only [mul_le_mul_of_nonneg_left this (sq_nonneg m)]
  have h100 : 1 ≤ T/100 := by linarith
  obtain ⟨r,hr,hrt⟩ := exists_nat_pow_near h100 (by norm_num : (1:ℝ)<2)
  let B := (2 : ℝ)^r
  change B ≤ T/100 at hr
  rw [pow_succ] at hrt; change T/100 < B*2 at hrt
  have hB : 0 < B := by dsimp [B]; positivity
  have hpow : T^2 ≤ 40000 * B^2 := by
    calc T^2 ≤ (200*B)^2 := by gcongr; linarith
         _ = _ := by ring
  have hrec : m^2/B^2 ≤ 40000*m^2/T^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hpow (sq_nonneg m)]
  have hs := sum_le_sum h
  simp only [sum_const, nsmul_eq_mul] at hs
  have hI : n*T ≤ (incidence P L : ℝ) := by dsimp [n,T,incidence]; exact_mod_cast hs
  have hi := parameter_real hp P L r
  change (incidence P L : ℝ) ≤ m + (24*B+1)*n + m^2/B^2 at hi
  have hlin := mul_le_mul_of_nonneg_right (show 24*B+1 ≤ T/2 by linarith) hn
  have hA : n*T ≤ (m + T/2*n) + 40000*m^2/T^2 :=
    (hI.trans hi).trans (add_le_add (add_le_add_right hlin _) hrec)
  have hmain : n*T ≤ 2*m + 80000*m^2/T^2 := by
    rw [show 80000*m^2/T^2 = 2*(40000*m^2/T^2) by ring]
    linarith only [hA]
  have hx := mul_le_mul_of_nonneg_right hmain (sq_nonneg T)
  field_simp [hT.ne'] at hx ⊢
  nlinarith only [hx, sq_nonneg m]
end Erdos1083.PlanarST
end File_PlanarST

section File_RichLinePrune
/-  # Projection of finite line incidence systems to nonvertical lines in the plane -/
namespace Erdos1083.RichLinePrune
open Finset Erdos1083.PlanarST
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
theorem exists_projection (P : Finset V) : ∃ (g : V → Point) (L : V → V → Line),
    Set.InjOn g P ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ z ∈ P,
      On (g z) (L x y) ↔ z ∈ affineSpan ℝ ({x,y} : Set V) := by
  classical
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun u : P.offDiag => u.val.2 - u.val.1)
    (fun u => sub_ne_zero.mpr (mem_offDiag.mp u.property).2.2.symm)
  have hf' {x y : V} (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) : f y - f x ≠ 0 := by
    simpa using hf ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hne⟩⟩
  let a (x y z : V) := (f z - f x) / (f y - f x)
  let w (x y z : V) := z - x - (a x y z) • (y - x)
  let W := ((P ×ˢ P ×ˢ P).image (fun h : V × V × V => w h.1 h.2.1 h.2.2)).erase 0
  obtain ⟨h,hh⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun u : W => u.val) (fun u => (mem_erase.mp u.property).1)
  have hreg {x y z : V} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) :
      h (w x y z) = 0 → w x y z = 0 := by
    intro he; by_contra! hw
    exact hh ⟨_, mem_erase.mpr ⟨hw,mem_image.mpr ⟨(x,y,z),by simp [hx,hy,hz],rfl⟩⟩⟩ he
  let g (x : V) : Point := ![f x, h x]
  let slope (x y : V) := (h y - h x)/(f y - f x)
  let line (x y : V) : Line := (slope x y, h x - slope x y * f x)
  refine ⟨g,line, ?_, fun x hx y hy hxy z hz => ?_⟩
  · intro x hx y hy he; by_contra! hne
    exact hf' hx hy hne <| sub_eq_zero.mpr (congrFun he 0).symm
  · have d := hf' hx hy hxy
    constructor
    · intro hrow
      have hr : h (w x y z) = 0 := by
        change h z = slope x y * f z + (h x - slope x y * f x) at hrow
        simp only [w, map_sub,map_smul,smul_eq_mul,a]
        dsimp only [slope] at hrow
        field_simp [d] at hrow ⊢; linarith only [hrow]
      have hw' := hreg hx hy hz hr
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨a x y z, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      exact eq_sub_iff_add_eq.mp (sub_eq_zero.mp hw').symm
    · intro hline
      obtain ⟨c,hc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hc
      change h z = slope x y * f z + (h x - slope x y * f x)
      rw [←hc]; simp only [map_add,map_sub,map_smul,smul_eq_mul,slope]
      field_simp [d]; ring
open scoped Classical in
noncomputable def spanned (P : Finset V) : Finset (AffineSubspace ℝ V) :=
  P.offDiag.image fun ab => affineSpan ℝ ({ab.1,ab.2} : Set V)
open scoped Classical in
theorem richLines (hp : Partition2D) (P : Finset V) (U : Finset (AffineSubspace ℝ V))
    (hU : U ⊆ spanned P) {t : ℕ} (ht : 2 ≤ t)
    (h : ∀ u ∈ U, t ≤ (P.filter (· ∈ u)).card) :
    (U.card : ℝ) ≤ 1000000 * (P.card : ℝ)^2 / (t : ℝ)^3 + 2 * P.card / t := by
  classical
  obtain ⟨g,L,hi,hL⟩ := exists_projection P
  let Q := P.image g
  have qq : Q.card = P.card := card_image_of_injOn hi
  have hrep (u) (hu : u ∈ U) : ∃ ab ∈ P.offDiag, affineSpan ℝ ({ab.1,ab.2} : Set V) = u :=
    mem_image.mp (hU hu)
  choose ab hab heq using hrep
  let row (u : U) : Line := L (ab u u.property).1 (ab u u.property).2
  have eqI (u : U) (z : V) (hz : z ∈ P) : On (g z) (row u) ↔ z ∈ u.val := by
    obtain ⟨a,b,c⟩ := mem_offDiag.mp (hab u u.property)
    simpa only [row, heq u u.property] using hL _ a _ b c z hz
  have rowi : Function.Injective row := by
    intro u v hrow
    have eqrow (z : V) (hz : z ∈ P) : z ∈ u.val ↔ z ∈ v.val := by rw [← eqI _ _ hz, ← eqI _ _ hz, hrow]
    obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp (hab u u.property)
    have eq1 := heq u u.property; have eq2 := heq v v.property
    apply Subtype.ext
    rw [← eq1, ← eq2]
    apply affineSpan_pair_eq_of_mem_of_mem_of_ne _ _ hn
    · rw [eq2, ← eqrow _ ha]; exact (congrArg ((ab u u.property).1 ∈ ·) eq1).mp (left_mem_affineSpan_pair ..)
    · rw [eq2, ← eqrow _ hb]; exact (congrArg ((ab u u.property).2 ∈ ·) eq1).mp (right_mem_affineSpan_pair ..)
  let U' := univ.image row
  have uu : U'.card = U.card := (card_image_of_injective _ rowi).trans (by simp)
  rw [←qq, ←uu]; apply richLines_of_partition hp Q U' ht
  intro l hl
  obtain ⟨u, _, rfl⟩ := mem_image.mp hl
  apply (h u u.property).trans
  apply card_le_card_of_injOn g (fun x hx => ?_) (hi.mono (filter_subset ..))
  obtain ⟨hx,hu⟩ := mem_filter.mp hx
  exact mem_incident.mpr ⟨mem_image_of_mem _ hx,(eqI u _ hx).mpr hu⟩
theorem tail_sq {ι : Type*} (I : Finset ι) (w : ι → ℕ) {t M : ℕ} {A B : ℝ}
    (ht : 0 < t) (htM : t ≤ M) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hw : ∀ i ∈ I, t ≤ w i ∧ w i ≤ M)
    (hcount : ∀ q ≥ t, ((I.filter fun i => q ≤ w i).card : ℝ) ≤ A / (q : ℝ)^3 + B/q) :
    (∑ i ∈ I, (w i : ℝ)^2) ≤ 3*A/t + 2*B*M := by
  classical
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have hinc (k : ℕ) (hk : t ≤ k) :
      (2*(k:ℝ)+1)*(A / (k+1 : ℝ)^3 + B/(k+1:ℝ)) ≤ 2*A/k - 2*A/(k+1:ℝ) + 2*B := by
    have hkR : (0:ℝ)<k := htR.trans_le (by exact_mod_cast hk)
    have hk1 : 0 < (k:ℝ)+1 := by positivity
    field_simp
    nlinarith only [mul_nonneg ha hkR.le, ha, hb, mul_nonneg hb hkR.le,
      mul_nonneg hb (sq_nonneg (k:ℝ)), mul_nonneg hb (pow_nonneg hkR.le 3)]
  have aux (k : ℕ) (hk : t ≤ k) : (∑ i ∈ I, ((min k (w i) : ℕ):ℝ)^2) ≤
      3*A/t - 2*A/k + 2*B*k - B*t := by
    induction k, hk using Nat.le_induction with
    | base =>
      have hi : I.filter (fun i => t ≤ w i) = I := filter_eq_self.mpr (fun i h => (hw i h).1)
      have h0 := hcount t le_rfl; rw [hi] at h0
      simp only [sum_congr rfl (show ∀ i ∈ I, ((min t (w i) : ℕ):ℝ)^2 = (t:ℝ)^2 from
                                      fun i h => by rw [min_eq_left (hw i h).1]), sum_const, nsmul_eq_mul]
      calc (I.card : ℝ)*(t:ℝ)^2 ≤ (A/(t:ℝ)^3+B/t)*(t:ℝ)^2 := by gcongr
           _ = _ := by field_simp; ring
    | succ k hk ih =>
      let R := I.filter (fun i => k+1 ≤ w i)
      have hdiff (i : ι) : ((min (k+1) (w i) : ℕ):ℝ)^2 =
          ((min k (w i) : ℕ):ℝ)^2 + (if k+1 ≤ w i then 1 else 0)*(2*(k:ℝ)+1) := by
        split_ifs with h
        · rw [min_eq_left h, min_eq_left (by omega : k ≤ w i)]; push_cast; ring
        · simp [min_eq_right (show w i ≤ k + 1 by omega), min_eq_right (show w i ≤ k by omega)]
      simp only [hdiff, sum_add_distrib, ← sum_mul, sum_boole, Nat.cast_add, Nat.cast_one]
      have cc : (R.card : ℝ) ≤ A/((k:ℝ)+1)^3 + B/((k:ℝ)+1) := by
        simpa [R] using hcount (k+1) (by omega)
      have c := (mul_le_mul_of_nonneg_left cc (by positivity : 0 ≤ 2*(k:ℝ)+1)).trans (hinc k hk)
      change _ + (R.card : ℝ)*_ ≤ _
      linarith only [ih,c]
  have hh := aux M htM
  rw [sum_congr rfl (show ∀ i ∈ I, ((min M (w i) : ℕ):ℝ)^2 = (w i:ℝ)^2 from
                         fun i h => by rw [min_eq_right (hw i h).2])] at hh
  have haM : 0 ≤ 2*A/M := by positivity
  have hbt : 0 ≤ B*(t:ℝ) := by positivity
  linarith
open scoped Classical in
noncomputable def discarded (P : Finset V) (t : ℕ) := P.offDiag.filter fun xy =>
  t ≤ (P.filter (· ∈ affineSpan ℝ ({xy.1,xy.2} : Set V))).card
open scoped Classical in
theorem discarded_bound (hp : Partition2D) (P : Finset V) {t M : ℕ} (ht : 2 ≤ t)
    (hm : ∀ l ∈ spanned P, (P.filter (· ∈ l)).card ≤ M) :
    ((discarded P t).card : ℝ) ≤ 3000000 * (P.card : ℝ)^2 / t + 4 * P.card * M := by
  classical
  let w (l : AffineSubspace ℝ V) := (P.filter (· ∈ l)).card
  let U := (spanned P).filter (fun l => t ≤ w l)
  let c (xy : V × V) := affineSpan ℝ ({xy.1,xy.2} : Set V)
  have maps : Set.MapsTo c (discarded P t) U := fun xy h =>
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have cardfiber (l : AffineSubspace ℝ V) : ((discarded P t).filter (fun xy => c xy = l)).card ≤ (w l)^2 := by
    let T := P.filter (· ∈ l)
    suffices (discarded P t).filter (fun xy => c xy = l) ⊆ T ×ˢ T by simpa only [card_product, sq] using card_le_card this
    intro xy hxy
    obtain ⟨hr,hcl⟩ := mem_filter.mp hxy
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp (mem_filter.mp hr).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨ha,hcl ▸ left_mem_affineSpan_pair ..⟩,
      mem_filter.mpr ⟨hb,hcl ▸ right_mem_affineSpan_pair ..⟩⟩
  have hh : (discarded P t).card ≤ ∑ l ∈ U, (w l)^2 :=
    (card_eq_sum_card_fiberwise maps).le.trans (sum_le_sum (fun l _ => cardfiber l))
  rcases le_or_gt t M with htm | hmt
  · have hh' : ((discarded P t).card : ℝ) ≤ ∑ l ∈ U, (w l:ℝ)^2 := by exact_mod_cast hh
    have hg := tail_sq U w (A := 1000000 * (P.card:ℝ)^2) (B := 2*P.card)
      (by omega : 0<t) htm (by positivity) (by positivity)
      (fun l hl => ⟨(mem_filter.mp hl).2,hm _ (mem_filter.mp hl).1⟩) (by
        intro j hj; exact richLines hp P _ ((filter_subset ..).trans (filter_subset ..)) (ht.trans hj)
          (fun l hl => (mem_filter.mp hl).2))
    exact hh'.trans (hg.trans_eq (by ring))
  · have hU : U = ∅ := eq_empty_iff_forall_notMem.mpr (fun l hl =>
      hmt.not_ge ((mem_filter.mp hl).2.trans (hm _ (mem_filter.mp hl).1)))
    rw [hU] at hh; simp only [sum_empty, Nat.le_zero] at hh; rw [hh, Nat.cast_zero]; positivity
end Erdos1083.RichLinePrune
end File_RichLinePrune

section File_ProjectivePrune
/-  # Deleting rich pairs in real projective space, in representative coordinates -/
namespace Erdos1083.ProjectivePrune
open Finset Erdos1083.PlanarST Erdos1083.RichLinePrune
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def Separated (P : Finset V) := ∀ x ∈ P, ∀ y ∈ P, ∀ c : ℝ, c • x = y → x = y
private theorem slice (f : V →ₗ[ℝ] ℝ) {x y z : V} (hx : f x = 1) (hy : f y = 1) (hz : f z = 1) :
    z ∈ Submodule.span ℝ ({x,y} : Set V) ↔ z ∈ affineSpan ℝ ({x,y} : Set V) := by
  rw [Submodule.mem_span_pair, mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro ⟨a,b,e⟩; refine ⟨b,?_⟩
    have hab := congrArg f e; simp only [map_add, map_smul,smul_eq_mul,hx,hy,hz,mul_one] at hab
    rw [← e, show a = 1-b by linarith]; module
  · rintro ⟨b, e⟩; exact ⟨1-b,b,by rw [← e]; module⟩
theorem exists_chart (P : Finset V) (h0 : 0 ∉ P) (hs : Separated P) :
    ∃ g : V → V, Set.InjOn g P ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P,
      z ∈ Submodule.span ℝ ({x,y} : Set V) ↔ g z ∈ affineSpan ℝ ({g x,g y} : Set V) := by
  classical
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun x : P => x.val) (fun x => ne_of_mem_of_not_mem x.property h0)
  have hfn {x} (hx : x ∈ P) : f x ≠ 0 := hf ⟨x,hx⟩
  let g (x : V) := (f x)⁻¹ • x
  have hg {x} (hx : x ∈ P) : f (g x) = 1 := by simp [g,hfn hx]
  refine ⟨g,?_,fun x hx y hy z hz => ?_⟩
  · intro x hx y hy h
    apply hs x hx y hy (f y * (f x)⁻¹)
    rw [mul_smul]; change (f y) • g x = y
    rw [h]; simp [g,hfn hy]
  · rw [← slice f (hg hx) (hg hy) (hg hz)]
    have eqspan : Submodule.span ℝ ({g x,g y} : Set V) = Submodule.span ℝ ({x,y} : Set V) := by
      rw [Submodule.span_insert,Submodule.span_insert]
      simp only [g,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (hfn hx))),
        Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (hfn hy)))]
    rw [eqspan]; constructor
    · exact fun h => Submodule.smul_mem _ _ h
    · intro hh; simpa [g,hfn hz] using (Submodule.smul_mem _ (f z) hh)
open scoped Classical in
noncomputable def prDiscarded (P : Finset V) (t : ℕ) := P.offDiag.filter fun xy =>
  t ≤ (P.filter (· ∈ Submodule.span ℝ ({xy.1,xy.2} : Set V))).card
open scoped Classical in
theorem discarded_bound (hp : Partition2D) (P : Finset V) (h0 : 0 ∉ P) (hsep : Separated P)
    {t M : ℕ} (ht : 2 ≤ t)
    (hm : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → (P.filter (· ∈ Submodule.span ℝ ({a,b} : Set V))).card ≤ M) :
    ((prDiscarded P t).card : ℝ) ≤ 3000000 * (P.card : ℝ)^2 / t + 4 * P.card * M := by
  classical
  obtain ⟨g,hi,hg⟩ := exists_chart P h0 hsep
  let Q := P.image g
  have hQ : Q.card = P.card := card_image_of_injOn hi
  have eql (a : V) (ha : a ∈ P) (b : V) (hb : b ∈ P) :
      (Q.filter (· ∈ affineSpan ℝ ({g a,g b} : Set V))).card =
      (P.filter (· ∈ Submodule.span ℝ ({a,b} : Set V))).card := by
    have e : Q.filter (· ∈ affineSpan ℝ ({g a,g b} : Set V)) =
        (P.filter (· ∈ Submodule.span ℝ ({a,b} : Set V))).image g := by
      ext z; constructor
      · rintro hz; obtain ⟨hQ',hzr⟩ := mem_filter.mp hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hQ'
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,(hg _ ha _ hb _ hx).mpr hzr⟩,rfl⟩
      · rintro hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz; obtain ⟨hx,hxr⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_image_of_mem _ hx,(hg _ ha _ hb _ hx).mp hxr⟩
    rw [e,card_image_of_injOn (hi.mono (filter_subset ..))]
  have hM (l) (hl : l ∈ spanned Q) : (Q.filter (· ∈ l)).card ≤ M := by
    obtain ⟨⟨q₁,q₂⟩,hq,rfl⟩ := mem_image.mp hl
    obtain ⟨h1,h2,hne⟩ := mem_offDiag.mp hq
    obtain ⟨a,ha,e⟩ := mem_image.mp h1; change g a = q₁ at e; subst q₁
    obtain ⟨b,hb,e⟩ := mem_image.mp h2; change g b = q₂ at e; subst q₂
    rw [eql _ ha _ hb]; exact hm _ ha _ hb (fun e => hne (congrArg g e))
  have bound := RichLinePrune.discarded_bound hp Q ht hM
  rw [hQ] at bound
  refine (Nat.cast_le (α := ℝ).mpr ?_).trans bound
  apply card_le_card_of_injOn (fun xy : V×V => (g xy.1,g xy.2))
  · intro xy hxy
    obtain ⟨d,hl⟩ := mem_filter.mp hxy; obtain ⟨a,b,c⟩ := mem_offDiag.mp d
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ a,mem_image_of_mem _ b,fun e => c (hi a b e)⟩,
      (eql _ a _ b).symm ▸ hl⟩
  · intro xy hxy uv huv e
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_filter.mp hxy).1
    obtain ⟨hu,hv,_⟩ := mem_offDiag.mp (mem_filter.mp huv).1
    exact Prod.ext (hi hx hu (congrArg Prod.fst e)) (hi hy hv (congrArg Prod.snd e))
theorem exists_noAntipodes_subset (P : Finset V) (h0 : 0 ∉ P) :
    ∃ Q ⊆ P, P.card ≤ 2*Q.card ∧ ∀ x ∈ Q, -x ∉ Q := by
  classical
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun x : P => x.val) (fun x => ne_of_mem_of_not_mem x.property h0)
  let S := P.filter fun x => 0 < f x
  let T := P.filter fun x => ¬ 0 < f x
  have hst : S.card + T.card = P.card := card_filter_add_card_filter_not ..
  rcases le_total S.card T.card with h | h
  · refine ⟨T,filter_subset ..,by omega,?_⟩
    intro x hx hneg
    have hx' := mem_filter.mp hx; have hn' := (mem_filter.mp hneg).2
    change ¬ 0 < f (-x) at hn'; rw [map_neg] at hn'
    exact hf ⟨x,hx'.1⟩ (le_antisymm (not_lt.mp hx'.2) (by linarith only [hn']))
  · refine ⟨S,filter_subset ..,by omega,?_⟩
    intro x hx hneg
    have h1 := (mem_filter.mp hx).2; have h2 := (mem_filter.mp hneg).2
    change 0 < f (-x) at h2; rw [map_neg] at h2; linarith
theorem separated_of_unit_noAntipodes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Finset E) (hP : ∀ x ∈ P, ‖x‖ = 1) (hanti : ∀ x ∈ P, -x ∉ P) : Separated P := by
  intro x hx y hy s hxy
  have he := congrArg norm hxy
  simp only [norm_smul,Real.norm_eq_abs,hP x hx,hP y hy,mul_one] at he
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp he with hp | hm
  · simpa [hp] using hxy
  · exact (hanti x hx ((by simpa [hm] using hxy : -x=y) ▸ hy)).elim
end Erdos1083.ProjectivePrune
end File_ProjectivePrune

section File_PalettePrune
/-  # Pruning bounds from the observed distance palette -/
namespace Erdos1083.PalettePrune
open Finset Erdos1083.PlanarST
open scoped InnerProductSpace
theorem pinned_twofold {X : Type*} [MetricSpace X] {P Q : Finset X}
    (hQP : Q ⊆ P) {a : X} (ha : a ∈ Q) (g : X → X)
    (htwo : ∀ x ∈ Q, ∀ y ∈ Q, dist y a = dist x a → y = x ∨ y = g x) :
    Q.card ≤ 2 * distinctDistances P + 1 := by
  classical
  let T := Q.erase a
  let d (x : X) := dist x a
  have him : T.image d ⊆ distanceSet P := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨hxa,hxQ⟩ := mem_erase.mp hx
    exact mem_image.mpr ⟨(x,a),mem_offDiag.mpr ⟨hQP hxQ,hQP ha,hxa⟩,rfl⟩
  have ht := card_le_mul_card_image (f:=d) T 2 (by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    refine (card_le_card (show T.filter (fun y => d y = d x) ⊆ {x, g x} from ?_)).trans card_le_two
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    simpa only [mem_insert,mem_singleton] using
      htwo x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 he)
  rw [← card_erase_add_one ha]; exact Nat.add_le_add_right (ht.trans (Nat.mul_le_mul_left 2 (card_le_card him))) 1
open scoped Classical in
theorem affineLine_cap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Finset E) {a b : E} (ha : a ∈ P) (hab : a ≠ b) :
    (P.filter (· ∈ affineSpan ℝ ({a,b} : Set E))).card ≤ 2 * distinctDistances P + 1 := by
  classical
  apply pinned_twofold (filter_subset ..) (a:=a) (mem_filter.mpr ⟨ha,left_mem_affineSpan_pair ..⟩)
    (fun x => (2:ℝ) • a - x)
  intro x hx y hy he
  obtain ⟨s,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp hx).2
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp hy).2
  simp only [dist_lineMap_left,Real.norm_eq_abs] at he
  rcases abs_eq_abs.mp (mul_right_cancel₀ (dist_ne_zero.mpr hab) he) with h | h
  · exact Or.inl (congrArg _ h)
  · right; rw [h]; simp only [AffineMap.lineMap_apply_module]; module
theorem affine_discarded_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hp : Partition2D) (P : Finset E) {t : ℕ} (ht : 2 ≤ t) :
    ((RichLinePrune.discarded P t).card : ℝ) ≤ 3000000 * (P.card : ℝ)^2/t + 4*P.card*(2*(distinctDistances P:ℝ)+1) := by
  classical
  have hm (l) (hl : l ∈ RichLinePrune.spanned P) : (P.filter (· ∈ l)).card ≤ 2*distinctDistances P+1 := by
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hl; obtain ⟨ha,_,hh⟩ := mem_offDiag.mp hab
    exact affineLine_cap P ha hh
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using RichLinePrune.discarded_bound hp P ht hm
open scoped Classical in
theorem greatCircle_cap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Finset E) (hP : ∀ x ∈ P, ‖x‖ = 1) {a b : E} (ha : a ∈ P) :
    (P.filter (· ∈ Submodule.span ℝ ({a,b} : Set E))).card ≤ 2 * distinctDistances P + 1 := by
  classical
  have a1 := hP a ha
  let p (x : E) := ⟪x,a⟫_ℝ
  let v := b - p b • a
  have hr {x} (hx : x ∈ Submodule.span ℝ ({a,b} : Set E)) : ∃ t : ℝ, x - p x • a = t • v := by
    obtain ⟨u,t,rfl⟩ := Submodule.mem_span_pair.mp hx
    refine ⟨t,?_⟩
    simp only [p,v,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,a1,one_pow,mul_one]
    module
  have h1 {x y : E} (hx : x∈P) (hy : y∈P) (he : dist y a = dist x a) : p y = p x := by
    have h := congrArg (fun r : ℝ => r ^ 2) he
    simp only [dist_eq_norm,norm_sub_sq_real,hP x hx,hP y hy] at h
    dsimp only [p]; linarith only [h]
  have ha' : a ∈ Submodule.span ℝ ({a,b} : Set E) := Submodule.subset_span (by simp)
  apply pinned_twofold (filter_subset ..) (a:=a) (mem_filter.mpr ⟨ha,ha'⟩)
    (fun x => (2*p x) • a - x)
  intro x hx y hy he
  obtain ⟨hx,hxs⟩ := mem_filter.mp hx; obtain ⟨hy,hys⟩ := mem_filter.mp hy
  have hp := h1 hx hy he
  obtain ⟨s,hs⟩ := hr hxs; obtain ⟨t,ht⟩ := hr hys
  rw [hp] at ht
  have hnorm : ‖y - p x • a‖ ^ 2 = ‖x - p x • a‖ ^ 2 := by
    simp only [norm_sub_sq_real,hP x hx,hP y hy,real_inner_smul_right]
    change _ - _ * (_ * p y) + _ = _ - _ * (_ * p x) + _
    rw [hp]
  rw [hs,ht] at hnorm
  by_cases hv : v = 0
  · rw [hv,smul_zero] at hs ht; left; exact (sub_eq_zero.mp ht).trans (sub_eq_zero.mp hs).symm
  · simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hnorm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hv)) hnorm) with h | h
    · left; exact sub_left_inj.mp (ht.trans ((congrArg (fun r : ℝ => r • v) h).trans hs.symm))
    · right
      have hh : y - p x • a = -(x - p x • a) := by rw [ht,hs,h,neg_smul]
      rw [sub_eq_iff_eq_add.mp hh]; module
theorem projective_discarded_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hp : Partition2D) (P : Finset E) (hP : ∀ x ∈ P, ‖x‖ = 1) (hanti : ∀ x ∈ P, -x ∉ P)
    {t : ℕ} (ht : 2 ≤ t) :
    ((ProjectivePrune.prDiscarded P t).card : ℝ) ≤ 3000000 * (P.card : ℝ)^2/t + 4*P.card*(2*(distinctDistances P:ℝ)+1) := by
  have h0 : 0 ∉ P := fun h => by simpa using hP 0 h
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
    ProjectivePrune.discarded_bound hp P h0 (ProjectivePrune.separated_of_unit_noAntipodes P hP hanti) ht
      (fun a ha b _ _ => greatCircle_cap (b:=b) P hP ha)
end Erdos1083.PalettePrune
end File_PalettePrune

section File_LowRankTest
/-  # From independent affine polynomial sections to low-multiplicity edges -/
namespace Erdos1083.LowLineEdges
theorem low_edges_bound_of_affine_rank {α : Type*} (L : Finset α) (base dir : α → Fin 3 → ℝ)
    {m D r K : ℕ} (hm : 0 < m)
    (hrank : ∀ E ⊆ L, ∃ f : Fin m × E → MvPolynomial (Fin 3) ℂ,
      (∀ j, (f j).totalDegree ≤ D) ∧ LinearIndependent ℂ (fun j => fun e : E =>
        MvPolynomial.aeval (fun i => Polynomial.C (base e.val i : ℂ) +
          Polynomial.X * Polynomial.C (dir e.val i : ℂ)) (f j)))
    (hK : (D + 1) * (D * r + 1) ≤ m * K) :
    (lowEdges L (fun z t => base z + t • dir z) r).card ≤ 2 * K * L.card := by
  classical
  let V := MvPolynomial.restrictTotalDegree (Fin 3) ℂ D
  let P (z : α) (i : Fin 3) : Polynomial ℂ :=
    Polynomial.C (base z i : ℂ) + Polynomial.X * Polynomial.C (dir z i : ℂ)
  let l (z : α) : V →ₗ[ℂ] Polynomial ℂ :=
    (MvPolynomial.aeval (R := ℂ) (P z)).toLinearMap.domRestrict V
  let value (x : Fin 3 → ℝ) (f : V) : ℂ := MvPolynomial.aeval (fun i => (x i : ℂ)) f.val
  refine low_edges_bound L _ l value hm ?_ ?_ ?_ hK
  · intro z _ f
    have hd := (MvPolynomial.mem_restrictTotalDegree (Fin 3) D f.val).mp f.property
    have hP (i : Fin 3) : (P z i).natDegree ≤ 1 := by
      dsimp only [P]
      rw [Polynomial.natDegree_C_add]
      exact (Polynomial.natDegree_mul_C_le ..).trans Polynomial.natDegree_X_le
    change (MvPolynomial.aeval (P z) f.val).natDegree ≤ D
    simpa only [mul_one] using MvPolynomial.aeval_natDegree_le f.val hd (P z) hP
  · intro z _ t f
    change Polynomial.aeval (t : ℂ) (MvPolynomial.aeval (P z) f.val) =
      MvPolynomial.aeval (fun i => ((base z + t • dir z) i : ℂ)) f.val
    rw [MvPolynomial.comp_aeval_apply]
    simp only [P, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Algebra.algebraMap_self, RingHom.id_apply]
  · intro E hE
    obtain ⟨f, hd, hli⟩ := hrank E hE
    let v (j : Fin m × E) : V :=
      ⟨f j, (MvPolynomial.mem_restrictTotalDegree (Fin 3) D _).mpr (hd j)⟩
    let J := RankForcing.joint l E
    have h : LinearIndependent ℂ (fun j => J.rangeRestrict (v j)) :=
      LinearIndependent.of_comp J.range.subtype hli
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using h.fintype_card_le_finrank
end Erdos1083.LowLineEdges
end File_LowRankTest

