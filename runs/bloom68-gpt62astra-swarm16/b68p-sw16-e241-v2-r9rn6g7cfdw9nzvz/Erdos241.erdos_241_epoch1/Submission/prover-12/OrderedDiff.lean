import Submission.Bose

/-! # Rows of the positive difference set of an integer `B₃` set

For an attained positive gap `y - x`, the row of the positive difference set at that
shift determines the number of labels strictly outside `[x,y]`. In particular the
numeric gaps of consecutive elements are recovered from the unlabelled difference set.
-/

open Finset
namespace Erdos241.OrderedDiff

/-- All positive differences, as a set, not a multiset. -/
def gaps (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter fun e ↦ e.1 < e.2).image fun e ↦ e.2 - e.1

@[simp] lemma mem_gaps {A : Finset ℕ} {d : ℕ} :
    d ∈ gaps A ↔ ∃ i ∈ A, ∃ j ∈ A, i < j ∧ j - i = d := by
  constructor
  · intro h
    unfold gaps at h
    obtain ⟨⟨i,j⟩, hem, rfl⟩ := mem_image.mp h
    simp only [mem_filter, mem_product] at hem
    exact ⟨i,hem.1.1,j,hem.1.2,hem.2,rfl⟩
  · rintro ⟨i,hi,j,hj,hij,rfl⟩
    exact mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hij⟩,rfl⟩

private theorem triple {A : Finset ℕ} (hu : UniqueSums A 3) {a b c d e f : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A)
    (h : a + b + c = d + e + f) : a ::ₘ b ::ₘ {c} = d ::ₘ e ::ₘ {f} := by
  apply hu <;> simp_all [add_assoc]

private theorem match_gaps {A : Finset ℕ} (hu : UniqueSums A 3) {x y i j k l : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) (hl : l ∈ A)
    (hxy : x < y) (hij : i < j) (hkl : k < l) (h : (j - i) + (y - x) = l - k) :
    (j = x ∧ i = k ∧ y = l) ∨ (i = y ∧ j = l ∧ k = x) := by
  have eq := triple hu hj hy hk hl hi hx (show j + y + k = l + i + x by omega)
  have memj : j ∈ l ::ₘ i ::ₘ ({x} : Multiset ℕ) := eq ▸ (by simp)
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at memj
  rcases memj with rfl | rfl | rfl
  · have eq' := (Multiset.cons_inj_right _).mp eq
    have memy : y ∈ i ::ₘ ({x} : Multiset ℕ) := eq' ▸ (by simp)
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at memy
    omega
  · omega
  ·
    have memy : y ∈ l ::ₘ i ::ₘ ({j} : Multiset ℕ) := eq ▸ (by simp)
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at memy
    omega

/-- The bases of the two-gap patterns with shift `d`. -/
def row (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (gaps A).filter fun t ↦ t + d ∈ gaps A

/-- A row belonging to a positive gap consists exactly of the gaps reaching past
its left endpoint or extending past its right endpoint. -/
theorem row_eq {A : Finset ℕ} (hu : UniqueSums A 3) {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x < y) :
    row A (y-x) = ((A.filter (· < x)).image fun i ↦ x-i) ∪
      ((A.filter (y < ·)).image fun j ↦ j-y) := by
  ext t
  simp only [row, mem_filter, mem_union, mem_image, mem_gaps]
  constructor
  · rintro ⟨⟨i,hi,j,hj,hij,hij'⟩,k,hk,l,hl,hkl,hkl'⟩
    rcases match_gaps hu hx hy hi hj hk hl hxy hij hkl (by omega) with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact Or.inl ⟨_,⟨hi,hij⟩,hij'⟩
    · exact Or.inr ⟨_,⟨hj,hij⟩,hij'⟩
  · rintro (⟨i,⟨hi,hix⟩,rfl⟩ | ⟨j,⟨hj,hyj⟩,rfl⟩)
    · exact ⟨⟨i,hi,x,hx,hix,rfl⟩,i,hi,y,hy,by omega,by omega⟩
    · exact ⟨⟨y,hy,j,hj,hyj,rfl⟩,x,hx,j,hj,by omega,by omega⟩

/-- The cardinal of a row counts all labels except for the closed interval of its endpoints. -/
theorem card_row_add_between {A : Finset ℕ} (hu : UniqueSums A 3) {x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) :
    (row A (y-x)).card + (A.filter fun i ↦ x ≤ i ∧ i ≤ y).card = A.card := by
  classical
  have sep : Disjoint ((A.filter (· < x)).image fun i ↦ x-i)
      ((A.filter (y < ·)).image fun j ↦ j-y) := by
    rw [disjoint_left]
    intro d hdl hdr
    obtain ⟨i,hi,hdi⟩ := mem_image.mp hdl
    obtain ⟨j,hj,hdj⟩ := mem_image.mp hdr
    simp only [mem_filter] at hi hj
    have e := triple hu hx hx hy hx hi.1 hj.1 (show x + x + y = x + i + j by omega)
    have e' := (Multiset.cons_inj_right _).mp e
    have hmem : x ∈ i ::ₘ ({j} : Multiset ℕ) := e' ▸ (by simp)
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem
    omega
  have hinjl : Set.InjOn (fun i ↦ x-i) ↑(A.filter (· < x)) := by
    intro i hi j hj e
    simp only [coe_filter, Set.mem_ofPred_eq] at hi hj
    dsimp at e
    omega
  have hinjr : Set.InjOn (fun j ↦ j-y) ↑(A.filter (y < ·)) := by
    intro i hi j hj e
    simp only [coe_filter, Set.mem_ofPred_eq] at hi hj
    dsimp at e
    omega
  rw [row_eq hu hx hy hxy,card_union_of_disjoint sep,card_image_of_injOn hinjl,card_image_of_injOn hinjr]
  have disj : Disjoint (A.filter (· < x)) (A.filter (y < ·)) := by
    simp only [disjoint_left, mem_filter]
    omega
  rw [← card_union_of_disjoint disj, ← filter_or]
  have eq : (A.filter fun i ↦ x ≤ i ∧ i ≤ y) = (A.filter fun i ↦ ¬ (i < x ∨ y < i)) := by
    ext i; simp only [mem_filter, not_or, not_lt]
  rw [eq]
  exact card_filter_add_card_filter_not _

/-- The positive gaps of consecutive labels are identified by a maximal row count. -/
theorem consecutive_iff {A : Finset ℕ} (hu : UniqueSums A 3) {x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) :
    (∀ z ∈ A, ¬ (x < z ∧ z < y)) ↔ (row A (y-x)).card + 2 = A.card := by
  classical
  have h := card_row_add_between hu hx hy hxy
  let I := A.filter fun i ↦ x ≤ i ∧ i ≤ y
  have hsub : {x,y} ⊆ I := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [I,hx,hy,hxy.le]
  have he : I.card = 2 ↔ I = {x,y} := by
    constructor
    · intro hI
      exact (eq_of_subset_of_card_le hsub (by simp [hI, card_pair hxy.ne])).symm
    · intro eq
      rw [eq,card_pair hxy.ne]
  have hh : I.card = 2 ↔ (row A (y-x)).card + 2 = A.card := by change (row A (y-x)).card + I.card = A.card at h; omega
  rw [← hh, he]
  constructor
  · intro hc
    apply Subset.antisymm _ hsub
    intro z hz
    simp only [I, mem_filter] at hz
    simp only [mem_insert,mem_singleton]
    have hz' := hc z hz.1
    omega
  · intro eq z hz hz'
    have hzI : z ∈ I := mem_filter.mpr ⟨hz,hz'.1.le,hz'.2.le⟩
    rw [eq] at hzI
    simp only [mem_insert,mem_singleton] at hzI
    omega

private def partners (A : Finset ℕ) (h t : ℕ) : Finset ℕ :=
  A.filter fun a ↦ ∃ b ∈ A, ∃ c ∈ A, h+t+c=a+b

private theorem card_partners_le {A : Finset ℕ} (hu : UniqueSums A 3) {h t : ℕ}
    (h₀ : h+t ∉ A) : (partners A h t).card ≤ 2 := by
  classical
  by_cases hh : (partners A h t).Nonempty
  · obtain ⟨a₀,ha₀⟩ := hh
    obtain ⟨ha,b₀,hb,c₀,hc,habc⟩ := mem_filter.mp ha₀
    have H : partners A h t ⊆ {a₀,b₀} := by
      intro a haa
      obtain ⟨ha',b,hb',c,hc',e⟩ := mem_filter.mp haa
      have e' := triple hu ha' hb' hc ha hb hc' (show a+b+c₀ = a₀+b₀+c by omega)
      have mem : a ∈ a₀ ::ₘ b₀ ::ₘ ({c} : Multiset ℕ) := e' ▸ (by simp)
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at mem
      simp only [mem_insert,mem_singleton]
      rcases mem with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · exact (h₀ ((show h+t=b by omega) ▸ hb')).elim
    calc (partners A h t).card ≤ ({a₀,b₀} : Finset ℕ).card := card_le_card H
      _ ≤ 2 := by by_cases e : a₀ = b₀ <;> simp [e]
  · simp [not_nonempty_iff_eq_empty.mp hh]

/-- All nonzero shift rows of the positive differences have at most `A.card` members. -/
theorem card_row_le {A : Finset ℕ} (hu : UniqueSums A 3) {t : ℕ} (ht : 0 < t) :
    (row A t).card ≤ A.card := by
  classical
  by_cases rt : t ∈ gaps A
  · obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_gaps.mp rt
    have h := card_row_add_between hu hx hy hxy
    omega
  let E := A.biUnion fun h ↦ (partners A h t).image (Prod.mk h)
  have Er : E.card ≤ A.card*2 := calc
    E.card ≤ ∑ h ∈ A, ((partners A h t).image (Prod.mk h)).card := card_biUnion_le
    _ ≤ ∑ _h ∈ A, 2 := sum_le_sum fun h hh ↦ card_image_le.trans <|
      card_partners_le hu fun hh' ↦ rt <| mem_gaps.mpr ⟨h,hh,h+t,hh',by omega,by omega⟩
    _ = A.card * 2 := by simp
  have ex (s) (hs : s ∈ row A t) : ∃ i ∈ A, ∃ j ∈ A, ∃ k ∈ A, ∃ l ∈ A,
      i<j ∧ k<l ∧ j-i=s ∧ l-k=s+t := by
    obtain ⟨h,h'⟩ := mem_filter.mp hs
    obtain ⟨i,hi,j,hj,hij,e⟩ := mem_gaps.mp h
    obtain ⟨k,hk,l,hl,hkl,e'⟩ := mem_gaps.mp h'
    exact ⟨i,hi,j,hj,k,hk,l,hl,hij,hkl,e,e'⟩
  choose! i hi j hj k hk l hl hij hkl e e' using ex
  let f : ℕ × Bool → ℕ × ℕ := fun (s, b) ↦ if b then (j s,i s) else (k s,l s)
  let U := row A t ×ˢ (univ : Finset Bool)
  have hf : Set.MapsTo f ↑U ↑E := by
    rintro ⟨s, b⟩ hu'
    have hs := (mem_product.mp hu').1
    have h₁ := hij s hs; have h₂ := hkl s hs
    have h₃ := e s hs; have h₄ := e' s hs
    cases b <;> simp only [f, Bool.false_eq_true, if_false, if_true, E, mem_coe, mem_biUnion]
    · refine ⟨_,hk s hs,mem_image.mpr ⟨_,?_,rfl⟩⟩
      exact mem_filter.mpr ⟨hl s hs, _,hi s hs,_,hj s hs, by omega⟩
    · refine ⟨_,hj s hs,mem_image.mpr ⟨_,?_,rfl⟩⟩
      exact mem_filter.mpr ⟨hi s hs, _,hl s hs,_,hk s hs, by omega⟩
  have hfi : Set.InjOn f ↑U := by
    rintro ⟨s,b⟩ hsb ⟨s',b'⟩ hsb' he
    have hs := (mem_product.mp hsb).1; have hs' := (mem_product.mp hsb').1
    have h₁ := hij s hs; have h₂ := hkl s hs
    have h₃ := e s hs; have h₄ := e' s hs
    have h₁' := hij s' hs'; have h₂' := hkl s' hs'
    have h₃' := e s' hs'; have h₄' := e' s' hs'
    cases b <;> cases b' <;> simp [f] at he ⊢ <;> omega
  have bound := (card_le_card_of_injOn f hf hfi).trans Er
  simp [U] at bound
  omega

/-- Each increasing pair supplies a different positive gap. -/
theorem card_gaps {A : Finset ℕ} (hu : UniqueSums A 3) : (gaps A).card = A.card.choose 2 := by
  unfold gaps
  rw [card_image_of_injOn, card_product_filter_lt]
  intro ⟨i,j⟩ h₁ ⟨k,l⟩ h₂ e
  simp only [mem_coe,mem_filter,mem_product] at h₁ h₂
  dsimp at e
  have h := triple hu h₁.1.1 h₁.1.2 h₂.1.1 h₁.1.1 h₂.1.2 h₁.1.1
    (show i+j+k=i+l+i by omega)
  have h' := (Multiset.cons_inj_right _).mp h
  have mem : j ∈ l ::ₘ ({i} : Multiset ℕ) := h' ▸ (by simp)
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at mem
  exact Prod.ext (by omega) (by omega)

open scoped Pointwise

/-- Test translates against the actual two-point rows, before replacing the row counts
by a uniform bound. The right side remains valid for any integer order/type of the labels. -/
theorem energy_le {A B : Finset ℕ} {G : ℕ}
    (cap : ∀ a ∈ B, ∀ b ∈ B, a < b → (row A (b - a)).card ≤ G) :
    (gaps A).addEnergy B ≤ B.card * (gaps A).card + B.card ^ 2 * G := by
  let D := gaps A
  let f (a b : ℕ) := ((D ×ˢ D).filter fun z ↦ z.1+a=z.2+b).card
  have body {a b : ℕ} (hab : a < b) : f a b ≤ (row A (b-a)).card := by
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro z hz
      obtain ⟨h,e⟩ := mem_filter.mp hz
      obtain ⟨h₁,h₂⟩ := mem_product.mp h
      exact mem_filter.mpr ⟨h₂,(show z.2 + (b-a)=z.1 by omega) ▸ h₁⟩
    · rintro ⟨i,j⟩ hz ⟨i',j'⟩ hz' e
      have h₁ := (mem_filter.mp hz).2; have h₂ := (mem_filter.mp hz').2
      dsimp at e h₁ h₂
      exact Prod.ext (by omega) e
  have fsymm (a b : ℕ) : f a b = f b a := by
    apply card_equiv (.prodComm ℕ ℕ)
    intro ⟨i,j⟩
    simp [mem_filter,mem_product,and_comm,eq_comm]
  have hdiag (a : ℕ) : f a a = D.card := by
    change #{x ∈ D ×ˢ D | x.1+a=x.2+a} = D.card
    simp only [Nat.add_right_cancel_iff, ← diag_eq_filter, diag_card]
  have per (p : ℕ × ℕ) (hp : p ∈ B ×ˢ B) : f p.1 p.2 ≤ (if p.1=p.2 then D.card else 0)+G := by
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    rcases lt_trichotomy p.1 p.2 with h|h|h
    · simpa [h.ne] using (body h).trans (cap _ ha _ hb h)
    · simp [h,hdiag]
    · simpa [fsymm p.1 p.2,h.ne'] using (body h).trans (cap _ hb _ ha h)
  have count : D.addEnergy B = ∑ p ∈ B ×ˢ B, f p.1 p.2 := by
    trans ∑ z ∈ (D ×ˢ D) ×ˢ B ×ˢ B, if z.1.1+z.2.1=z.1.2+z.2.2 then 1 else 0
    · simp [addEnergy,sum_boole]
    · rw [sum_product_right]
      apply sum_congr rfl
      intro p _
      dsimp [f]
      exact sum_boole _ _
  calc D.addEnergy B = ∑ p ∈ B ×ˢ B, f p.1 p.2 := count
    _ ≤ ∑ p ∈ B ×ˢ B, ((if p.1=p.2 then D.card else 0)+G) := sum_le_sum per
    _ = _ := by simp [sum_add_distrib, sum_product, sq, D]

/-- Finite smoothing estimate. For `G = A.card` its cube coefficient tends to 4;
smaller common row bounds on the test differences improve that coefficient. -/
theorem test_set_bound {N H G : ℕ} {A B : Finset ℕ} (hu : UniqueSums A 3)
    (hA : A ⊆ Icc 1 N) (hB : B ⊆ range H)
    (cap : ∀ a ∈ B, ∀ b ∈ B, a < b → (row A (b-a)).card ≤ G) :
    A.card.choose 2 ^ 2 * B.card ^ 2 ≤ (N+H) * (B.card * A.card.choose 2 + B.card ^ 2 * G) := by
  have hs : gaps A + B ⊆ range (N+H) := by
    intro s h
    obtain ⟨d,hd,b,hb,rfl⟩ := mem_add.mp h
    obtain ⟨i,hi,j,hj,hij,rfl⟩ := mem_gaps.mp hd
    have hj' := (mem_Icc.mp (hA hj)).2
    have hb' := mem_range.mp (hB hb)
    exact mem_range.mpr (by omega)
  have h := (le_card_add_mul_addEnergy (gaps A) B).trans (Nat.mul_le_mul (card_le_card hs) (energy_le cap))
  simpa [card_gaps hu] using h

/-- Unconditional finite positive-gap smoothing. -/
theorem interval_bound {N H : ℕ} {A : Finset ℕ} (hu : UniqueSums A 3) (hA : A ⊆ Icc 1 N) :
    A.card.choose 2 ^ 2 * H ^ 2 ≤ (N+H) * (H * A.card.choose 2 + H ^ 2 * A.card) := by
  simpa using test_set_bound hu hA (B := range H) Subset.rfl (fun _ _ _ _ h ↦ card_row_le hu (by omega))

/-- A denominator-free cubic estimate, obtained with shifts in `[0, k²)`. -/
theorem finite_cube_four {N : ℕ} {A : Finset ℕ} (hu : UniqueSums A 3) (hA : A ⊆ Icc 1 N) :
    A.card ^ 3 ≤ 4*N + 7*A.card^2 := by
  by_contra! bad
  have ht := interval_bound (H := A.card^2) hu hA
  let k : ℝ := A.card
  have hb : (4:ℝ)*N + 7*k^2 < k^3 := by dsimp [k]; exact_mod_cast bad
  have hk' : 1 ≤ A.card := by
    by_contra! e
    have emp : A.card=0 := by omega
    simp [emp] at bad
  have hk : (1:ℝ) ≤ k := by dsimp [k]; exact_mod_cast hk'
  have hg : (0:ℝ) ≤ k*(k-1)/2 := by positivity [sub_nonneg.mpr hk]
  have hr : k^2 * (k*(k-1)/2) + (k^2)^2 * k ≥ 0 := by positivity
  have hN : (N:ℝ)+k^2 ≤ k^2*(k-3)/4 := by linarith [show k^2*(k-3) = k^3-3*k^2 by ring]
  have ht' : ((A.card.choose 2 : ℕ):ℝ)^2*(k^2)^2 ≤
      (N+k^2)* (k^2*((A.card.choose 2 : ℕ):ℝ) + (k^2)^2*k) := by dsimp [k]; exact_mod_cast ht
  rw [Nat.cast_choose_two] at ht'
  change (k*(k-1)/2)^2*(k^2)^2 ≤ _ at ht'
  have bound := ht'.trans (mul_le_mul_of_nonneg_right hN hr)
  have hpos : 0 < k^5*(k^2+6*k-3) := mul_pos (by positivity) (by nlinarith [sq_nonneg k])
  nlinarith only [hpos,bound]

end Erdos241.OrderedDiff
