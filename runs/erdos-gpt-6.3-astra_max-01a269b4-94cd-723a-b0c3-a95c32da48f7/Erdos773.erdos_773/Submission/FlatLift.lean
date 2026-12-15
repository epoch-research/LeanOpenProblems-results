import Submission.GraphInterfaces

/-! # Extending a graph with small difference set

Work modulo the length of the horizontal interval. This keeps the original
points distinct and makes every additive defect lie over zero. -/

noncomputable section
open Filter Finset
open scoped Pointwise
namespace E773
namespace FlatLift

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The zero fiber times a graph injects into their sumset by addition. -/
private lemma zero_fiber (L : Finset (G × Tor)) {X : Finset (G × Tor)}
    (hi : Set.InjOn Prod.fst (X : Set (G × Tor))) :
    ∃ A : Finset Tor, A.card * X.card ≤ (L + X).card ∧
      ∀ p ∈ L, p.1 = 0 → p.2 ∈ A := by
  let V := L.filter fun p => p.1 = 0
  refine ⟨V.image Prod.snd, ?_, fun p hp h => mem_image_of_mem _ (mem_filter.mpr ⟨hp, h⟩)⟩
  apply (Nat.mul_le_mul_right X.card card_image_le).trans
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => p.1 + p.2)
  · intro p hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact Finset.add_mem_add (mem_filter.mp ha).1 hb
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    change a + b = c + d at he
    have e := congrArg Prod.fst he
    rw [Prod.fst_add, Prod.fst_add, (mem_filter.mp ha).2, (mem_filter.mp hc).2,
      zero_add, zero_add] at e
    obtain rfl : b = d := hi hb hd e
    exact Prod.ext (add_right_cancel he) rfl

private lemma defect_mem {C X : Finset G} {a b c : G}
    (ha : a ∈ C + (X - X)) (hb : b ∈ C + (X - X)) (hc : c ∈ C + (X - X)) :
    a - b - c ∈ (C - C - C) + (3 • X - 3 • X) := by
  obtain ⟨u,hu,p,hp,rfl⟩ := mem_add.mp ha
  obtain ⟨v,hv,q,hq,rfl⟩ := mem_add.mp hb
  obtain ⟨w,hw,r,hr,rfl⟩ := mem_add.mp hc
  rw [show u + p - (v + q) - (w + r) = (u - v - w) + (p - q - r) by abel]
  refine Finset.add_mem_add (sub_mem_sub (sub_mem_sub hu hv) hw) ?_
  obtain ⟨a,ha',b,hb',rfl⟩ := mem_sub.mp hp
  obtain ⟨c,hc',d,hd,rfl⟩ := mem_sub.mp hq
  obtain ⟨e,he,f,hf,rfl⟩ := mem_sub.mp hr
  rw [show a - b - (c - d) - (e - f) = a + (d + f) - (b + (c + e)) by abel, three_nsmul]
  exact sub_mem_sub (Finset.add_mem_add ha' (Finset.add_mem_add hd hf)) (Finset.add_mem_add hb' (Finset.add_mem_add hc' he))

/-- Bounding the fiber costs one additional copy of `X`, so we apply
Plünnecke-Ruzsa to `4X - 3X`. -/
private lemma defects {X C : Finset (G × Tor)} {K B : ℝ} (hX : X.Nonempty)
    (hi : Set.InjOn Prod.fst (X : Set (G × Tor))) (hs : ((X - X).card : ℝ) ≤ B * X.card)
    (hC : (C.card : ℝ) ≤ K) (f : G → Tor) (hf : ∀ x, (x, f x) ∈ C + (X - X)) :
    ∃ A : Finset Tor, (A.card : ℝ) ≤ K^3 * B^7 ∧ ∀ x y, f (x+y) - f x - f y ∈ A := by
  obtain ⟨A, hA, hm⟩ := zero_fiber ((C - C - C) + (3 • X - 3 • X)) hi
  refine ⟨A, ?_, fun x y => hm _ (defect_mem (hf (x+y)) (hf x) (hf y)) ?_⟩
  · rw [add_assoc, show (3 • X - 3 • X) + X = 4 • X - 3 • X by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm, succ_nsmul X 3]] at hA
    have hcount : A.card * X.card ≤ C.card ^ 3 * (4 • X - 3 • X).card := by
      rw [pow_succ, sq]
      exact hA.trans (card_add_le.trans (Nat.mul_le_mul_right _
        (card_sub_le.trans (Nat.mul_le_mul_right _ card_sub_le))))
    have hpr := (NNRat.cast_le (K := ℝ)).mpr
      (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hX X 4 3)
    push_cast at hpr
    have hx : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
    have hK : 0 ≤ K := (Nat.cast_nonneg _).trans hC
    have hratio := (div_le_iff₀ hx).mpr hs
    apply le_of_mul_le_mul_right _ hx
    calc
      _ ≤ (C.card : ℝ)^3 * (4 • X - 3 • X).card := by exact_mod_cast hcount
      _ ≤ K^3 * (((X - X).card / (X.card : ℝ))^7 * X.card) := by gcongr
      _ ≤ K^3 * (B^7 * X.card) := by gcongr
      _ = _ := by rw [mul_assoc]
  · change (x+y) - x - y = 0
    abel

/-- Lift a Ruzsa cover. One extra center from `X` allows every original graph
point to be selected exactly, even if the other centers have height zero. -/
private lemma lift [Fintype G] {X : Finset (G × Tor)} {K B : ℝ}
    (hX : X.Nonempty) (hi : Set.InjOn Prod.fst (X : Set (G × Tor)))
    (hd : (Fintype.card G : ℝ) ≤ K * X.card) (hs : ((X - X).card : ℝ) ≤ B * X.card) :
    ∃ (f : G → Tor) (A : Finset Tor), (∀ p ∈ X, f p.1 = p.2) ∧
      (A.card : ℝ) ≤ (K+1)^3 * B^7 ∧ ∀ x y, f (x+y) - f x - f y ∈ A := by
  have hc : ((univ + X.image Prod.fst).card : ℝ) ≤ K * (X.image Prod.fst).card := by
    rw [card_image_of_injOn hi]
    exact (Nat.cast_le.mpr (card_le_univ _)).trans hd
  obtain ⟨T, -, hT, hcover⟩ := ruzsa_covering_add (hX.image Prod.fst) hc
  obtain ⟨p, hp⟩ := hX
  let C := insert p (T.image fun x => (x, (0 : Tor)))
  have hC : (C.card : ℝ) ≤ K+1 := by
    have h : C.card ≤ T.card + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
    exact le_trans (by exact_mod_cast h : (C.card : ℝ) ≤ (T.card : ℝ) + 1) (by gcongr)
  have hex : ∀ x : G, ∃ t : Tor, (x,t) ∈ C + (X-X) ∧ ∀ q ∈ X, q.1 = x → t = q.2 := by
    intro x
    by_cases h : x ∈ X.image Prod.fst
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨q.2, ?_, fun r hr e => congrArg Prod.snd (hi hq hr e.symm)⟩
      exact mem_add.mpr ⟨p, mem_insert_self .., _, sub_mem_sub hq hp, add_sub_cancel _ _⟩
    · obtain ⟨b,hb,a,ha,rfl⟩ := mem_add.mp (hcover (mem_univ x))
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp ha
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
      refine ⟨0 + (q.2 - r.2), ?_, fun z hz e => (h (mem_image.mpr ⟨z,hz,e⟩)).elim⟩
      exact Finset.add_mem_add (show (b, (0 : Tor)) ∈ C from
        mem_insert_of_mem (mem_image_of_mem _ hb)) (sub_mem_sub hq hr)
  choose f hf hagree using hex
  obtain ⟨A, hA, ha⟩ := defects ⟨p,hp⟩ hi hs hC f hf
  exact ⟨f,A,fun q hq => hagree _ q hq rfl,hA,ha⟩

/-- Pass to a periodic graph. Reduction is injective on the interval, and
projection can only reduce the number of differences. -/
private lemma interval_lift {n : ℕ} (hn : 0 < n) {T : Finset ℤ} (ht : T ⊆ bs (2*n))
    {F : ℤ → Tor} {K B : ℝ} (hd : (n : ℝ) ≤ K * T.card)
    (hs : ((graphOf T F - graphOf T F).card : ℝ) ≤ B * T.card) :
    ∃ (f : ℤ → Tor) (A : Finset Tor), (∀ x ∈ T, f x = F x) ∧
      (A.card : ℝ) ≤ (5*K+1)^3 * B^7 ∧ ∀ x y, f (x+y) - f x - f y ∈ A := by
  let m := 4*n+1
  let g : ℤ → ZMod m × Tor := fun x => (x, F x)
  let X := T.image g
  have hj : Set.InjOn (Prod.fst ∘ g) ↑T := by
    intro x hx y hy he
    have hx' := mem_bs_bounds.mp (ht hx)
    have hy' := mem_bs_bounds.mp (ht hy)
    have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub x y m).mp he
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by unfold m; omega))).symm
  have hcard : X.card = T.card := card_image_of_injOn hj.of_comp
  have hi : Set.InjOn Prod.fst (X : Set (ZMod m × Tor)) := by
    rw [show X = T.image g from rfl, coe_image]
    exact hj.image_of_comp
  have hX : X.Nonempty := by
    rw [← card_pos, hcard]
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hd
    exact (Nat.cast_pos.mpr hn).not_ge hd
  have hsize : (Fintype.card (ZMod m) : ℝ) ≤ 5*K * X.card := by
    rw [ZMod.card, hcard, mul_assoc]
    calc
      _ ≤ (5 : ℝ) * n := by exact_mod_cast (show m ≤ 5*n by unfold m; omega)
      _ ≤ _ := by gcongr
  have hdiff : ((X - X).card : ℝ) ≤ B * X.card := by
    let π : ℤ × Tor → ZMod m × Tor := fun z => (z.1, z.2)
    have hsub : X - X ⊆ (graphOf T F - graphOf T F).image π := by
      intro z hz
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      refine mem_image.mpr ⟨_, sub_mem_sub (mem_image_of_mem _ hx) (mem_image_of_mem _ hy), ?_⟩
      exact Prod.ext (Int.cast_sub x y) rfl
    rw [hcard]
    exact (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)).trans hs
  obtain ⟨f,A,hf,hA,h⟩ := lift hX hi hsize hdiff
  refine ⟨fun x => f x, A, fun x hx => hf _ (mem_image_of_mem g hx), hA, ?_⟩
  intro x y
  simpa only [Int.cast_add] using h x y

private lemma extend [Scale] {T : Dom} {F : TF} (ht : ∀ᶠ i in U, T i ⊆ bN i)
    (hd : nH ≪ₛ sz T) (hs : sz (fun i => graphOf (T i) (F i) - graphOf (T i) (F i)) ≪ₛ nH) :
    ∃ f : TF, Flat f ∧ ∀ᶠ i in U, ∀ x ∈ T i, f i x = F i x := by
  obtain ⟨a,ha,hsize⟩ := hs.trans hd
  obtain ⟨k,hk,hden⟩ := hd
  rw [abs_of_pos nH_pos, abs_of_nonneg (sz_nonneg _)] at hden
  rw [abs_of_nonneg (sz_nonneg _), abs_of_nonneg (sz_nonneg _)] at hsize
  obtain ⟨B,rfl⟩ : ∃ B, val B = a := Quot.exists_rep _
  obtain ⟨K,rfl⟩ : ∃ K, val K = k := Quot.exists_rep _
  have pick : ∀ᶠ i in U, ∃ (f : ℤ → Tor) (A : Finset Tor), (∀ x ∈ T i, f x = F i x) ∧
      (A.card : ℝ) ≤ (5*K i+1)^3 * B i^7 ∧ ∀ x y, f (x+y) - f x - f y ∈ A := by
    filter_upwards [N_pos,ht,vle.mp hden,vle.mp hsize] with i hn hti hdi hsi
    exact interval_lift hn hti hdi hsi
  obtain ⟨f, hf⟩ := ev_ex.mp pick
  obtain ⟨A, hA⟩ := ev_ex.mp hf
  refine ⟨f, ⟨A, ?_, hA.mono fun _ hi => hi.2.2⟩, hA.mono fun _ hi => hi.1⟩
  apply (((((mild_num 5).mul hk).add mild_one).pow 3).mul (ha.pow 7)).mono (sz_nonneg _)
  exact vle.mpr (hA.mono fun _ hi => hi.2.1)

end FlatLift

/-- Extend the graph from `amb_piece` without changing any chosen frequency. -/
theorem amb_flat [Scale] : AmbFlat := by
  intro f hf S hd α K hk hp
  obtain ⟨T,F,b,hdT,hb,hpiece,hs⟩ := amb_piece hf hd hk hp
  have ht : ∀ᶠ i in U, T i ⊆ bN i := by
    filter_upwards [hpiece,hp] with i hi hpi x hx
    exact (hpi x (hi.1 hx)).1
  obtain ⟨G,hG,hfix⟩ := FlatLift.extend ht hdT hs
  refine ⟨T,G,b,hdT,hb,?_,hG⟩
  filter_upwards [hpiece,hfix] with i hi he
  refine ⟨hi.1, fun x hx => ?_⟩
  rw [he x hx]
  exact hi.2 x hx

end E773
