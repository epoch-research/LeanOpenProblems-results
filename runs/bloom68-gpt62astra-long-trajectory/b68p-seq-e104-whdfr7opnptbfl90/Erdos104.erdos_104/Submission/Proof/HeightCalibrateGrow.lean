import Submission.Proof.HeightCalibrateParent

/-! Bounded parallel growth after deleting physical pins and erasing measurements.
At the last cut only erasures *across that cut* are charged. -/
namespace HeightCalibrate.Slots
open Finset
noncomputable section
open scoped Classical
variable {I E : Type*} {T : Slots I E} {S : Finset E} {d t s : ℕ}
variable (P : T.Parent S d t s)

abbrev Parent.V (X : Finset I) := P.W \ X
abbrev Parent.C (X : Finset I) := T.clean P.A X

theorem Parent.inside {X : Finset I} {e : E} (he : e ∈ P.C X) :
    T.q e ∈ P.V X ∧ T.r e ∈ P.V X := by
  obtain ⟨ha,_,hq,hr⟩ := mem_filter.mp he; have h := P.internal e ha
  exact ⟨mem_sdiff.mpr ⟨h.1,hq⟩,mem_sdiff.mpr ⟨h.2,hr⟩⟩

theorem Parent.degreeC {X : Finset I} {v : I} (hv : v ∈ P.V X) :
    d ≤ (T.star (P.C X) v).card + 2*X.card := (P.degree v (mem_sdiff.mp hv).1).trans (T.clean_primary _ _ (mem_sdiff.mp hv).2)

theorem Parent.busyC {X : Finset I} {c : I} (hc : c ∈ (P.C X).image T.p) :
    s < (fib (P.C X) T.p c).card + 2*X.card := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hc; obtain ⟨ha,hc,_⟩ := mem_filter.mp he
  exact (P.busy _ (mem_image_of_mem _ ha)).trans_le (T.clean_owner _ _ hc)

theorem Parent.vcap (X : Finset I) : (P.V X).card ≤ T.pins.card :=
  card_le_card ((sdiff_subset.trans P.subW).trans subset_union_right)

theorem Parent.cutC (X : Finset I) (Z : Finset E) {K : Finset I} (hk : K ⊆ P.V X)
    (h1 : 2*t ≤ K.card) (h2 : 2*t ≤ (P.V X \ K).card) :
    d*t ≤ (T.cross (P.C X \ Z) K).card + T.hubs.card*s + 3*X.card*T.pins.card + Z.card := by
  have cut := P.cuts K (hk.trans sdiff_subset) h1 (h2.trans (card_le_card (sdiff_subset_sdiff_left K sdiff_subset)))
  have a := cover₂ (S := T.cross P.A K) (A := T.cross (P.C X) K) (B := P.A \ P.C X) (by
    intro e he; obtain ⟨ha,hx⟩ := mem_filter.mp he; by_cases h : e ∈ P.C X
    · exact Or.inl (mem_filter.mpr ⟨h,hx⟩)
    · exact Or.inr (mem_sdiff.mpr ⟨ha,h⟩))
  have b := cover₂ (S := T.cross (P.C X) K) (A := T.cross (P.C X \ Z) K) (B := Z) (by
    intro e he; obtain ⟨ha,hx⟩ := mem_filter.mp he; by_cases h : e ∈ Z
    · exact Or.inr h
    · exact Or.inl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,h⟩,hx⟩))
  have c := T.clean_loss P.A X; dsimp only [Parent.C] at *; omega

/-- Price of one round: the far endpoints not added next time have at most one
edge each. A newly read endpoint accounts for at most `n` different sites. -/
theorem growth_price {M : Finset E} {K K' V : Finset I} (hV : ∀ e ∈ M, T.q e ∈ V ∧ T.r e ∈ V)
    (hcap : V.card ≤ T.pins.card)
    (hnew : ∀ v ∈ V, 1 < (fib (T.cross M K) (T.far K) v).card → v ∈ K') :
    (T.cross M K).card ≤ (K' \ K).card*T.pins.card + T.pins.card := by
  let F := T.cross M K; let f := T.far K
  have vel {e : E} (he : e ∈ F) : f e ∈ V := by
    have h := hV e (mem_filter.mp he).1; dsimp [f,far]; split <;> tauto
  let A := F.filter (f · ∈ K'); let B := F.filter (f · ∉ K')
  have ab : F.card ≤ A.card+B.card := cover₂ (by intro e he; by_cases h : f e ∈ K' <;> simp [A,B,he,h])
  have a : A.card ≤ (K' \ K).card*T.pins.card := by
    apply charge (f := f) (fun e he => mem_sdiff.mpr ⟨(mem_filter.mp he).2,(T.ends_cross (mem_filter.mp he).1).1⟩)
    intro v _; exact (card_le_card ((filter_subset_filter _ (filter_subset ..)).trans (T.cross_sub_star M K v))).trans (T.degree_cap ..)
  have b : B.card ≤ V.card*1 := by
    apply charge (f := f) (fun e he => vel (mem_filter.mp he).1); intro v hv
    by_cases h : v ∈ K'
    · have : fib B f v = ∅ := by ext e; simp [B,fib]; rintro _ hn eq; exact hn (eq ▸ h)
      change (fib B f v).card ≤ 1; rw [this]; simp
    · exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (le_of_not_gt (fun gt => h (hnew v hv gt)))
  change F.card ≤ _; omega

theorem outside_star {A : Finset E} {v : I} {V K : Finset I} {e : E} (he : e ∈ T.star A v)
    (hv : v ∉ K) (hV : T.q e ∈ V ∧ T.r e ∈ V) : T.other v e ∈ V ∧
    (T.other v e ∈ K → (T.q e ∈ K ↔ T.r e ∉ K) ∧ T.far K e = v) := by
  rcases (mem_filter.mp he).2 with h|h
  · simp_all [other,far]
  · have ne : T.q e ≠ v := h ▸ T.qr_ne e
    simp_all [other,far]

theorem tail_price {C Z : Finset E} {V K : Finset I} {v : I} (hv : v ∉ K)
    (hV : ∀ e ∈ C, T.q e ∈ V ∧ T.r e ∈ V) :
    (T.star C v).card ≤ (V \ K).card + (fib (T.cross (C \ Z) K) (T.far K) v).card + (fib Z (T.far K) v).card := by
  let A := (T.star C v).filter (T.other v · ∈ V \ K)
  let B := fib (T.cross (C \ Z) K) (T.far K) v
  have a := filter_price (T.inj_other v C) (V \ K)
  have cover := cover₂ (S := T.star C v) (A := A ∪ B) (B := fib Z (T.far K) v) (by
    intro e he; have hc := (mem_filter.mp he).1; obtain ⟨ho,h⟩ := outside_star he hv (hV e hc)
    by_cases hk : T.other v e ∈ K
    · obtain ⟨hx,eq⟩ := h hk; by_cases hz : e ∈ Z
      · exact Or.inr (mem_filter.mpr ⟨hz,eq⟩)
      · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc,hz⟩,hx⟩,eq⟩))
    · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨he,mem_sdiff.mpr ⟨ho,hk⟩⟩)))
  have ab := card_union_le A B; change A.card ≤ _ at a; dsimp only [B] at ab cover; omega

/-- Round schedule for arbitrary monotone knowledge, later instantiated by actual
coordinate bounds. `R` is a density constant, not the size of the parent. -/
theorem Parent.grow (X : Finset I) (Z : Finset E) (g h l R : ℕ)
    (npos : 0 < T.pins.card)
    (room : g*T.pins.card + T.pins.card + T.hubs.card*s + 3*X.card*T.pins.card + Z.card ≤ d*t)
    (rounds : T.pins.card < R*g) (deg : 2*X.card + 2*t + 1 + h ≤ d) (tail : Z.card < h*(l+1))
    (ok : ℕ → I → Prop) (mono : ∀ i v, ok i v → ok (i+1) v)
    (seed : 2*t ≤ ((P.V X).filter (ok 0)).card)
    (step : ∀ i v, ∀ e ∈ T.star (P.C X \ Z) v, ∀ f ∈ T.star (P.C X \ Z) v,
      e ≠ f → ok i (T.other v e) → ok i (T.other v f) → ok (i+1) v) :
    ∃ K ⊆ P.V X, (P.V X \ K).card ≤ l ∧ ∀ v ∈ K, ok (R+1) v := by
  let V := P.V X; let M := P.C X \ Z; let n := T.pins.card
  let K (i : ℕ) := V.filter (ok i)
  have mon : Monotone K := monotone_nat_of_le_succ fun i => (fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,mono i v (mem_filter.mp hv).2⟩)
  have vcap := P.vcap X
  have hnew (i : ℕ) (v : I) (hv : v ∈ V) (gt : 1 < (fib (T.cross M (K i)) (T.far (K i)) v).card) : v ∈ K (i+1) := by
    obtain ⟨e,he,f,hf,ne⟩ := one_lt_card.mp gt
    have read {a : E} (ha : a ∈ fib (T.cross M (K i)) (T.far (K i)) v) : ok i (T.other v a) := by
      obtain ⟨hc,eq⟩ := mem_filter.mp ha; rw [← eq,(T.ends_cross hc).2.2.1]
      exact (mem_filter.mp (T.ends_cross hc).2.1).2
    exact mem_filter.mpr ⟨hv,step i v e (T.cross_sub_star M (K i) v he) f (T.cross_sub_star M (K i) v hf) ne (read he) (read hf)⟩
  have gain (i : ℕ) (big : 2*t ≤ (V \ K i).card) : g ≤ (K (i+1) \ K i).card := by
    have lo := P.cutC X Z (filter_subset .. : K i ⊆ V) (seed.trans (card_le_card (mon (Nat.zero_le i)))) big
    have hi := growth_price (T := T) (M := M) (K := K i) (fun e he => P.inside (mem_sdiff.mp he).1) vcap (hnew i)
    apply Nat.le_of_mul_le_mul_right (c := n) _ npos
    change _ ≤ (K (i+1) \ K i).card*n + n at hi
    dsimp only [K,M,n] at *; omega
  have small : (V \ K R).card < 2*t := by
    by_contra! big
    have bound (i : ℕ) (hi : i ≤ R) : i*g ≤ (K i).card := by
      induction i with
      | zero => simp
      | succ i ih =>
        have ge := gain i (big.trans (card_le_card (sdiff_subset_sdiff_right V (mon (by omega : i ≤ R)))))
        have eq := card_sdiff_add_card_eq_card (mon (Nat.le_succ i)); have b := ih (by omega); rw [Nat.succ_mul]; change (K (i+1) \ K i).card + (K i).card = (K (i+1)).card at eq; change _ ≤ (K (i+1)).card; omega
    have := (bound R le_rfl).trans ((card_le_card (filter_subset ..)).trans vcap); omega
  let U := V \ K (R+1)
  have per (v : I) (hv : v ∈ U) : h ≤ (fib Z (T.far (K R)) v).card := by
    have nv := (mem_sdiff.mp hv).2; have vv := (mem_sdiff.mp hv).1
    have low := P.degreeC vv
    have hi := tail_price (T := T) (C := P.C X) (Z := Z) (K := K R) (fun hk => nv (mon (Nat.le_succ R) hk)) (fun _ => P.inside)
    have le : (fib (T.cross M (K R)) (T.far (K R)) v).card ≤ 1 := le_of_not_gt (fun gt => nv (hnew R v vv gt))
    change _ ≤ (V \ K R).card + (fib (T.cross M (K R)) _ v).card + _ at hi; omega
  have bill := sum_le_sum per
  rw [sum_const,nsmul_eq_mul] at bill
  have hi := sum_card_fiberwise_eq_card_filter Z U (T.far (K R)); change ∑ v ∈ U, (fib Z _ v).card = _ at hi
  rw [hi] at bill; have bound := bill.trans (card_filter_le ..)
  refine ⟨K (R+1),filter_subset ..,?_,fun _ hv => (mem_filter.mp hv).2⟩
  change U.card ≤ l; by_contra! bad; have := Nat.mul_le_mul_left h bad; change U.card*h ≤ Z.card at bound; rw [mul_comm] at bound; exact tail.not_ge (this.trans bound)
end
end HeightCalibrate.Slots
