import Submission.P773Glue
import Submission.BSG773

/-!
# Selecting two endpoint roles on the same records

`select_two` applies BSG to the first endpoint, pulls the result back to the
records, and **then** applies BSG to the image of those surviving records
under the second endpoint. Density inequalities are cross-multiplied in `ℕ`.
The bounds in `GraphOK` are on ordinary finite subsets of `ℤ × ℝ`.

`addEnergy_image_le_of_sum_fibers` groups representation numbers by their
sum chart. `addEnergy_gridMod_le` and `addEnergy_gridBoth_le` use it to
bound modular energy by twice the ordinary real energy. `select_two_peaks`
combines the mixed chart with the unnormalized native peak inequality.
-/

namespace P773Select

open Finset
open scoped Pointwise

noncomputable section

abbrev Point := P773Glue.Point

/-- The raw fourth-moment inequality is available on *every* subset. -/
def EnergyOn {G : Type*} [Add G] [DecidableEq G] (P : Finset G) (M : ℕ) : Prop :=
  ∀ S ⊆ P, S.card ^ 4 ≤ M * Finset.addEnergy S S

/-- Definitionally the graph predicate of `P773Records`, without that import. -/
def GraphOK (X : Finset Point) (N J : ℕ) : Prop :=
  (∀ p ∈ X, |p.1| ≤ 2*(N:ℤ)) ∧ N ≤ J*(P773Glue.horizontals X).card ∧
    X.card ≤ J*N ∧ (X+X).card ≤ J*X.card

theorem GraphOK.mono {X : Finset Point} {N J J' : ℕ} (h : GraphOK X N J) (hle : J ≤ J') :
    GraphOK X N J' :=
  ⟨h.1, h.2.1.trans (Nat.mul_le_mul_right _ hle),
   h.2.2.1.trans (Nat.mul_le_mul_right _ hle), h.2.2.2.trans (Nat.mul_le_mul_right _ hle)⟩

/-- Separate record-to-point and point-to-horizontal multiplicities suffice. -/
structure Role {α : Type*} (R : Finset α) (p : α → Point) (N K : ℕ) : Prop where
  box : ∀ r ∈ R, |(p r).1| ≤ 2*(N:ℤ)
  pointCap : ∀ z, (R.filter fun r => p r = z).card ≤ K
  horizCap : ∀ h, (P773Glue.fiber (R.image p) h).card ≤ K
  energy : EnergyOn (R.image p) (K*N)

/-- One horizontal multiplicity cap on records implies both caps above. -/
theorem Role.of_horizontal {α : Type*} {R : Finset α} {p : α → Point} {N K : ℕ}
    (box : ∀ r ∈ R, |(p r).1| ≤ 2*(N:ℤ))
    (cap : ∀ h, (R.filter fun r => (p r).1 = h).card ≤ K)
    (energy : EnergyOn (R.image p) (K*N)) : Role R p N K := by
  refine ⟨box, fun z => (card_le_card ?_).trans (cap z.1), ?_, energy⟩
  · intro r hr
    exact mem_filter.mpr ⟨(mem_filter.mp hr).1, congrArg Prod.fst (mem_filter.mp hr).2⟩
  · intro h
    unfold P773Glue.fiber
    rw [filter_image]
    exact card_image_le.trans (cap h)

/-- Use the sharper linear size loss in the explicit f-78 BSG bound. -/
private theorem bsg {K e : ℕ} (S : Finset Point) (hK : 2 ≤ K)
    (he : S.card^3 ≤ K^e * addEnergy S S) :
    ∃ X ⊆ S, S.card ≤ K^(3+e)*X.card ∧ (X+X).card ≤ K^((30+12*e)*2)*X.card := by
  obtain ⟨X,hX,hs,hd⟩ := BSG773.balog_szemeredi_gowers_explicit S
    (pow_pos (by omega : 0 < K) e) he
  have h8 : 8 ≤ K^3 := (by decide : 8 ≤ 2^3).trans (Nat.pow_le_pow_left hK 3)
  refine ⟨X,hX,hs.trans (Nat.mul_le_mul_right _ ?_), ?_⟩
  · rw [pow_add]; exact Nat.mul_le_mul_right _ h8
  have hd' : (X-X).card ≤ K^(30+12*e)*X.card := by
    refine hd.trans (Nat.mul_le_mul_right _ ?_)
    rw [pow_add, Nat.mul_comm 12 e, pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK 30)
  obtain rfl | hx := X.eq_empty_or_nonempty
  · simp
  apply Nat.le_of_mul_le_mul_right (c := X.card) _ hx.card_pos
  calc
    (X+X).card*X.card ≤ (X-X).card*(X-X).card := ruzsa_triangle_inequality_add_sub_sub X X X
    _ ≤ (K^(30+12*e)*X.card)*(K^(30+12*e)*X.card) := Nat.mul_le_mul hd' hd'
    _ = _ := by rw [pow_mul, sq]; ac_rfl

/-- Select one role on `Q ⊆ R`. Its full preimage in `Q` retains density
`N ≤ K^(2*a+6) * #T`, ready to serve as the input for the next role. -/
theorem select_one {α : Type*} {R Q : Finset α} {p : α → Point} {N K a : ℕ}
    (hK : 2 ≤ K) (upper : R.card ≤ K*N) (role : Role R p N K) (hQR : Q ⊆ R)
    (dense : N ≤ K^a * Q.card) :
    ∃ X ⊆ Q.image p, ∃ T ⊆ Q, (∀ r ∈ T, p r ∈ X) ∧ N ≤ K^(2*a+6)*T.card ∧
      GraphOK X N (K^(60+24*(a+2))) := by
  let S := Q.image p
  have hS : S ⊆ R.image p := image_subset_image hQR
  have hQ : Q.card ≤ K*S.card := card_le_mul_card_image_of_maps_to
    (fun r hr => mem_image_of_mem p hr) K (fun z _ =>
      (card_le_card (filter_subset_filter _ hQR)).trans (role.pointCap z))
  have hNS : N ≤ K^(a+1)*S.card := calc
    _ ≤ K^a*(K*S.card) := dense.trans (Nat.mul_le_mul_left _ hQ)
    _ = _ := by rw [pow_succ]; ac_rfl
  have he : S.card^3 ≤ K^(a+2)*addEnergy S S := by
    by_cases hz : S.card = 0
    · simp [hz]
    apply Nat.le_of_mul_le_mul_right (c := S.card) _ (Nat.pos_of_ne_zero hz)
    calc
      S.card^3*S.card = S.card^4 := (pow_succ ..).symm
      _ ≤ K*N*addEnergy S S := role.energy S hS
      _ ≤ K*(K^(a+1)*S.card)*addEnergy S S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hNS)
      _ = _ := by rw [pow_succ K (a+1)]; ac_rfl
  obtain ⟨X,hXS,hsize,hadd⟩ := bsg S hK he
  have hXR := hXS.trans hS
  have hNX : N ≤ K^(2*a+6)*X.card := calc
    _ ≤ K^(a+1)*(K^(3+(a+2))*X.card) := hNS.trans (Nat.mul_le_mul_left _ hsize)
    _ = _ := by rw [← mul_assoc, ← pow_add, show a+1+(3+(a+2)) = 2*a+6 by omega]
  let T := Q.filter fun r => p r ∈ X
  have hXT : X ⊆ T.image p := by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := mem_image.mp (hXS hz)
    exact mem_image_of_mem p (mem_filter.mpr ⟨hr,hz⟩)
  refine ⟨X,hXS,T,filter_subset ..,fun r hr => (mem_filter.mp hr).2,
    hNX.trans (Nat.mul_le_mul_left _ ((card_le_card hXT).trans card_image_le)), ?_⟩
  have hπ : X.card ≤ K*(P773Glue.horizontals X).card := card_le_mul_card_image_of_maps_to
    (fun z hz => mem_image_of_mem Prod.fst hz) K (fun h _ =>
      (card_le_card (filter_subset_filter _ hXR)).trans (role.horizCap h))
  have hπ' : N ≤ K^(2*a+7)*(P773Glue.horizontals X).card := calc
    _ ≤ K^(2*a+6)*(K*(P773Glue.horizontals X).card) := hNX.trans (Nat.mul_le_mul_left _ hπ)
    _ = _ := by rw [pow_succ K (2*a+6)]; ac_rfl
  have hpow {b : ℕ} (hb : b ≤ 60+24*(a+2)) := Nat.pow_le_pow_right (by omega : 0<K) hb
  refine ⟨?_, hπ'.trans (Nat.mul_le_mul_right _ (hpow (by omega))), ?_, ?_⟩
  · intro z hz
    obtain ⟨r,hr,rfl⟩ := mem_image.mp (hXR hz)
    exact role.box r hr
  · have h1 : K ≤ K^(60+24*(a+2)) := by simpa only [pow_one] using hpow (b:=1) (by omega)
    exact (card_le_card hXR).trans (card_image_le.trans (upper.trans (Nat.mul_le_mul_right _ h1)))
  · exact hadd.trans (Nat.mul_le_mul_right _ (hpow (by omega)))

set_option exponentiation.threshold 512 in
/-- Two sequential BSG extractions on genuine joint records. In fact the
records lose only `K^22`, while `K^300` suffices in *all* graph bounds. -/
theorem select_two {α : Type*} {R : Finset α} {p₀ p₁ : α → Point} {N K : ℕ}
    (hK : 2 ≤ K) (dense : N ≤ K*R.card) (upper : R.card ≤ K*N)
    (role₀ : Role R p₀ N K) (role₁ : Role R p₁ N K) :
    ∃ T ⊆ R, ∃ X ⊆ R.image p₀, ∃ Y ⊆ R.image p₁,
      (∀ r ∈ T, p₀ r ∈ X ∧ p₁ r ∈ Y) ∧ N ≤ K^22*T.card ∧
      GraphOK X N (K^300) ∧ GraphOK Y N (K^300) := by
  obtain ⟨X,hX,Q,hQ,h₀,hNQ,hGX⟩ := select_one (a := 1) hK upper role₀ Subset.rfl
    (by simpa only [pow_one] using dense)
  obtain ⟨Y,hY,T,hT,h₁,hNT,hGY⟩ := select_one (a := 8) hK upper role₁ hQ hNQ
  exact ⟨T,hT.trans hQ,X,hX,Y,hY.trans (image_subset_image hQ),
    fun r hr => ⟨h₀ r (hT hr), h₁ r hr⟩, hNT,
    hGX.mono (Nat.pow_le_pow_right (n:=K) (i:=132) (j:=300) (lt_of_lt_of_le (by decide : 0<2) hK) (by decide)), hGY⟩

set_option exponentiation.threshold 512 in
/-- Direct all-horizontal-cap interface, with the *same* loss `K^300` in
both graphs and the joint record density. -/
theorem select_two_horizontal {α : Type*} {R : Finset α} {p₀ p₁ : α → Point} {N K : ℕ}
    (hK : 2 ≤ K) (dense : N ≤ K*R.card) (upper : R.card ≤ K*N)
    (box₀ : ∀ r ∈ R, |(p₀ r).1| ≤ 2*(N:ℤ)) (box₁ : ∀ r ∈ R, |(p₁ r).1| ≤ 2*(N:ℤ))
    (cap₀ : ∀ h, (R.filter fun r => (p₀ r).1 = h).card ≤ K)
    (cap₁ : ∀ h, (R.filter fun r => (p₁ r).1 = h).card ≤ K)
    (energy₀ : EnergyOn (R.image p₀) (K*N)) (energy₁ : EnergyOn (R.image p₁) (K*N)) :
    ∃ T ⊆ R, ∃ X ⊆ R.image p₀, ∃ Y ⊆ R.image p₁,
      (∀ r ∈ T, p₀ r ∈ X ∧ p₁ r ∈ Y) ∧ N ≤ K^300*T.card ∧
      GraphOK X N (K^300) ∧ GraphOK Y N (K^300) := by
  obtain ⟨T,hT,X,hX,Y,hY,hm,hd,hGX,hGY⟩ := select_two hK dense upper
    (Role.of_horizontal box₀ cap₀ energy₀) (Role.of_horizontal box₁ cap₁ energy₁)
  exact ⟨T,hT,X,hX,Y,hY,hm,hd.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (n:=K) (i:=22) (j:=300) (lt_of_lt_of_le (by decide : 0<2) hK) (by decide))),hGX,hGY⟩

set_option exponentiation.threshold 512 in
/-- Literal natural-division version. When `0 < N < K`, the floor density
alone would allow an empty `R`, which cannot satisfy the requested output.
Assuming `0 < N → R.Nonempty` excludes precisely this obstruction. -/
theorem select_two_natDiv {α : Type*} {R : Finset α} {p₀ p₁ : α → Point} {N K : ℕ}
    (hK : 2 ≤ K) (dense : N/K ≤ R.card) (nonempty : 0 < N → R.Nonempty) (upper : R.card ≤ K*N)
    (role₀ : Role R p₀ N K) (role₁ : Role R p₁ N K) :
    ∃ T ⊆ R, ∃ X ⊆ R.image p₀, ∃ Y ⊆ R.image p₁,
      (∀ r ∈ T, p₀ r ∈ X ∧ p₁ r ∈ Y) ∧ N ≤ K^26*T.card ∧
      GraphOK X N (K^348) ∧ GraphOK Y N (K^348) := by
  have hKp : 0 < K := by omega
  have hd : N ≤ K^2*R.card := by
    obtain rfl | hN := Nat.eq_zero_or_pos N
    · exact Nat.zero_le _
    have hm := (nonempty hN).card_pos
    have hrem : N%K ≤ K*R.card := (Nat.mod_lt N hKp).le.trans (by
      simpa only [mul_one] using Nat.mul_le_mul_left K (show 1 ≤ R.card from hm))
    calc
      N = N%K + K*(N/K) := (Nat.mod_add_div N K).symm
      _ ≤ K*R.card + K*R.card := Nat.add_le_add hrem (Nat.mul_le_mul_left _ dense)
      _ = (2*K)*R.card := by ring
      _ ≤ (K*K)*R.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
      _ = _ := by rw [sq]
  obtain ⟨X,hX,Q,hQ,h₀,hNQ,hGX⟩ := select_one hK upper role₀ Subset.rfl hd
  obtain ⟨Y,hY,T,hT,h₁,hNT,hGY⟩ := select_one (a := 10) hK upper role₁ hQ hNQ
  exact ⟨T,hT.trans hQ,X,hX,Y,hY.trans (image_subset_image hQ),
    fun r hr => ⟨h₀ r (hT hr),h₁ r hr⟩,hNT,
    hGX.mono (Nat.pow_le_pow_right hKp (by decide)),hGY⟩

/- Energy under maps with small sum fibers. -/

private def rep {G : Type*} [Add G] [DecidableEq G] (S : Finset G) (z : G) : ℕ :=
  ((S ×ˢ S).filter fun xy => xy.1 + xy.2 = z).card

/-- Suppose the endpoint chart `f` descends on pair sums to `g`. If each
fiber of `g` on `S+S` has at most `C` points, the image has energy at most
`C` times the original energy. No injectivity of `f` is needed for this
upper bound (it is needed separately when transferring *cardinalities*).
The ambient types need not be finite. -/
theorem addEnergy_image_le_of_sum_fibers {G H : Type*} [Add G] [Add H]
    [DecidableEq G] [DecidableEq H] (S : Finset G) (f g : G → H) {C : ℕ}
    (hadd : ∀ x ∈ S, ∀ y ∈ S, g (x+y) = f x + f y)
    (hfib : ∀ v ∈ S.image f + S.image f, ((S+S).filter fun z => g z = v).card ≤ C) :
    addEnergy (S.image f) (S.image f) ≤ C * addEnergy S S := by
  let A := S.image f
  let F (v : H) := (S+S).filter fun z => g z = v
  have hmap : ∀ z ∈ S+S, g z ∈ A+A := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    rw [hadd x hx y hy]
    exact add_mem_add (mem_image_of_mem f hx) (mem_image_of_mem f hy)
  have hrep (v : H) : rep A v ≤ ∑ z ∈ F v, rep S z := by
    unfold rep
    rw [sum_card_fiberwise_eq_card_filter]
    apply card_le_card_of_surjOn (fun e : G × G => (f e.1,f e.2))
    rintro ⟨u,w⟩ he
    obtain ⟨huw,he⟩ := mem_filter.mp he
    obtain ⟨hu,hw⟩ := mem_product.mp huw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,
      mem_filter.mpr ⟨add_mem_add hx hy,(hadd x hx y hy).trans he⟩⟩,rfl⟩
  calc
    addEnergy A A = ∑ v ∈ A+A, rep A v ^ 2 := addEnergy_eq_sum_sq' ..
    _ ≤ ∑ v ∈ A+A, C * ∑ z ∈ F v, rep S z ^ 2 := by
      refine sum_le_sum fun v hv => (Nat.pow_le_pow_left (hrep v) 2).trans ?_
      exact (sq_sum_le_card_mul_sum_sq (s := F v) (f := rep S)).trans
        (Nat.mul_le_mul_right _ (hfib v hv))
    _ = C * ∑ z ∈ S+S, rep S z ^ 2 := by
      rw [← mul_sum, sum_fiberwise_of_maps_to hmap]
    _ = C * addEnergy S S := congrArg (C * ·) (addEnergy_eq_sum_sq' S S).symm

/-- Pull an inherited energy inequality back through an injective endpoint
chart, using the energy comparison separately on every subset. -/
theorem EnergyOn.of_image {G H : Type*} [Add G] [Add H] [DecidableEq G] [DecidableEq H]
    {P : Finset G} {f : G → H} {C M : ℕ} (hinj : Set.InjOn f P)
    (hcmp : ∀ S ⊆ P, addEnergy (S.image f) (S.image f) ≤ C * addEnergy S S)
    (h : EnergyOn (P.image f) M) : EnergyOn P (C*M) := by
  intro S hS
  have hc : (S.image f).card = S.card := card_image_of_injOn (hinj.mono hS)
  calc
    S.card^4 = (S.image f).card^4 := by rw [hc]
    _ ≤ M*addEnergy (S.image f) (S.image f) := h _ (image_subset_image hS)
    _ ≤ M*(C*addEnergy S S) := Nat.mul_le_mul_left _ (hcmp S hS)
    _ = _ := by ac_rfl

/- Reciprocal grids and the single vertical carry. -/

/-- Every ordinate is given by a digit in the standard reciprocal grid. -/
def OnGrid (L : ℕ) (P : Finset Point) : Prop :=
  ∀ p ∈ P, ∃ j : ℕ, j < L ∧ p.2 = (j:ℝ)/L

theorem OnGrid.mono {L : ℕ} {S P : Finset Point} (h : OnGrid L P) (hs : S ⊆ P) :
    OnGrid L S := fun x hx => h x (hs hx)

/-- This index is used only at exact grid points and their pair sums. -/
def gridIndex (L : ℕ) (y : ℝ) : ℕ := ⌊y*L⌋₊

/-- Use `u` as the horizontal chart and the residue of the grid digit vertically. -/
def gridChart {H : Type*} (u : ℤ → H) (L : ℕ) (p : Point) : H × ZMod L :=
  (u p.1,(gridIndex L p.2 : ZMod L))

abbrev gridMod (L : ℕ) := gridChart id L
abbrev gridBoth (L : ℕ) := gridChart (fun h : ℤ => (h : ZMod L)) L

/-- Canonical real lift of a mixed integer/modular endpoint. -/
def gridLift (L : ℕ) (p : ℤ × ZMod L) : Point := (p.1,(p.2.val:ℝ)/L)

theorem gridIndex_digit {L : ℕ} (hL : 0 < L) (j : ℕ) : gridIndex L ((j:ℝ)/L) = j := by
  have h : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  simp only [gridIndex, div_mul_cancel₀ _ h, Nat.floor_natCast]

theorem gridMod_lift {L : ℕ} (hL : 0 < L) (z : ℤ × ZMod L) :
    gridMod L (gridLift L z) = z := by
  let : NeZero L := ⟨hL.ne'⟩
  refine Prod.ext rfl ?_
  change (gridIndex L ((z.2.val:ℝ)/L) : ZMod L) = z.2
  rw [gridIndex_digit hL, ZMod.natCast_zmod_val]

theorem onGrid_lift {L : ℕ} (hL : 0 < L) (A : Finset (ℤ × ZMod L)) :
    OnGrid L (A.image (gridLift L)) := by
  let : NeZero L := ⟨hL.ne'⟩
  intro p hp
  obtain ⟨z,_,rfl⟩ := mem_image.mp hp
  exact ⟨z.2.val, z.2.val_lt, rfl⟩

private theorem gridChart_injOn {H : Type*} {L : ℕ} (hL : 0 < L) {P : Finset Point}
    (hg : OnGrid L P) (u : ℤ → H)
    (hinj : ∀ x ∈ P, ∀ y ∈ P, u x.1 = u y.1 → x.1 = y.1) : Set.InjOn (gridChart u L) P := by
  intro x hx y hy he
  refine Prod.ext (hinj x hx y hy (congrArg Prod.fst he)) ?_
  obtain ⟨j,hj,ex⟩ := hg x hx
  obtain ⟨k,hk,ey⟩ := hg y hy
  have hev := congrArg (fun z : H × ZMod L => z.2.val) he
  change ((gridIndex L x.2 : ZMod L).val) = (gridIndex L y.2 : ZMod L).val at hev
  rw [ex,ey,gridIndex_digit hL,gridIndex_digit hL,ZMod.val_natCast_of_lt hj,
    ZMod.val_natCast_of_lt hk] at hev
  rw [ex,ey,hev]

private theorem grid_sum_digit {P : Finset Point} {L : ℕ} (hg : OnGrid L P) {z : Point}
    (hz : z ∈ P+P) : ∃ k : ℕ, k < 2*L ∧ z.2 = (k:ℝ)/L := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  obtain ⟨i,hi,ex⟩ := hg x hx
  obtain ⟨j,hj,ey⟩ := hg y hy
  exact ⟨i+j,by omega,by rw [Prod.snd_add,ex,ey,Nat.cast_add,add_div]⟩

/-- There are just two possible unwrapped digit sums, not `L` of them. -/
private theorem two_digits {L k : ℕ} {v : ZMod L} (hk : k < 2*L) (he : (k : ZMod L) = v) :
    k = v.val ∨ k = v.val+L := by
  have hmod : v.val = k%L := by rw [← he, ZMod.val_natCast]
  by_cases h : k < L
  · exact Or.inl (by rw [hmod,Nat.mod_eq_of_lt h])
  · right
    rw [hmod,Nat.mod_eq_sub_mod (Nat.le_of_not_gt h),Nat.mod_eq_of_lt (by omega : k-L<L)]
    omega

/-- If horizontal sums do not alias, grouping by the two possible vertical
lifts gives loss 2 in energy. `u` may be the identity or a residue map. -/
theorem addEnergy_gridChart_le {H : Type*} [Add H] [DecidableEq H] {L : ℕ} (hL : 0 < L)
    {P : Finset Point} (hg : OnGrid L P) (u : ℤ → H) (hu : ∀ a b, u (a+b) = u a + u b)
    (hinj : ∀ x ∈ P+P, ∀ y ∈ P+P, u x.1 = u y.1 → x.1 = y.1) :
    addEnergy (P.image (gridChart u L)) (P.image (gridChart u L)) ≤ 2*addEnergy P P := by
  apply addEnergy_image_le_of_sum_fibers P (gridChart u L) (gridChart u L)
  · intro x hx y hy
    obtain ⟨i,_,ex⟩ := hg x hx
    obtain ⟨j,_,ey⟩ := hg y hy
    apply Prod.ext (hu x.1 y.1)
    change (gridIndex L (x.2+y.2) : ZMod L) = (gridIndex L x.2 : ZMod L) + (gridIndex L y.2 : ZMod L)
    rw [ex,ey,← add_div,← Nat.cast_add,gridIndex_digit hL,gridIndex_digit hL,gridIndex_digit hL,
      Nat.cast_add]
  · intro v _
    let menu : Finset ℝ := {(v.2.val:ℝ)/L, ((v.2.val+L:ℕ):ℝ)/L}
    refine (card_le_card_of_injOn Prod.snd (t := menu) ?_ ?_).trans card_le_two
    · intro z hz
      obtain ⟨hP,he⟩ := mem_filter.mp hz
      obtain ⟨k,hk,ez⟩ := grid_sum_digit hg hP
      have hev : (gridIndex L z.2 : ZMod L) = v.2 := congrArg Prod.snd he
      rw [ez,gridIndex_digit hL] at hev
      rcases two_digits hk hev with h|h
      · exact mem_insert.mpr (Or.inl (by rw [ez,h]))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by rw [ez,h])))
    · intro x hx y hy hxy
      obtain ⟨hx,ex⟩ := mem_filter.mp hx
      obtain ⟨hy,ey⟩ := mem_filter.mp hy
      exact Prod.ext (hinj x hx y hy (congrArg Prod.fst (ex.trans ey.symm))) hxy

/-- No horizontal bound is needed if that coordinate stays in `ℤ`. -/
theorem addEnergy_gridMod_le {L : ℕ} (hL : 0 < L) {P : Finset Point} (hg : OnGrid L P) :
    addEnergy (P.image (gridMod L)) (P.image (gridMod L)) ≤ 2*addEnergy P P :=
  addEnergy_gridChart_le hL hg id (fun _ _ => rfl) (fun _ _ _ _ he => he)

private theorem cast_inj_box {L N : ℕ} (hL : 8*N < L) {a b : ℤ}
    (ha : |a| ≤ 4*(N:ℤ)) (hb : |b| ≤ 4*(N:ℤ)) (he : (a : ZMod L) = (b : ZMod L)) : a = b := by
  have hl : 8*(N:ℤ) < (L:ℤ) := by exact_mod_cast hL
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b L).mp he
  have h := Int.eq_zero_of_abs_lt_dvd hd (show |b-a| < (L:ℤ) by
    have := abs_le.mp ha; have := abs_le.mp hb; rw [abs_lt]; omega)
  omega

private theorem sum_box {P : Finset Point} {N : ℕ} (box : ∀ p ∈ P, |p.1| ≤ 2*(N:ℤ))
    {z : Point} (hz : z ∈ P+P) : |z.1| ≤ 4*(N:ℤ) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  exact (abs_add_le x.1 y.1).trans (by have := box x hx; have := box y hy; omega)

/-- Both coordinates can be cyclic: `8*N < L` precludes horizontal wrapping
between two sums of endpoints in `[-2N,2N]`. -/
theorem addEnergy_gridBoth_le {L N : ℕ} (hL : 8*N < L) {P : Finset Point}
    (box : ∀ p ∈ P, |p.1| ≤ 2*(N:ℤ)) (hg : OnGrid L P) :
    addEnergy (P.image (gridBoth L)) (P.image (gridBoth L)) ≤ 2*addEnergy P P :=
  addEnergy_gridChart_le (by omega) hg _ Int.cast_add
    (fun _ hx _ hy he => cast_inj_box hL (sum_box box hx) (sum_box box hy) he)

/-- Transfer the *all-subsets* raw energy inequality, in the mixed chart. -/
theorem energyOn_gridMod {L M : ℕ} (hL : 0 < L) {P : Finset Point} (hg : OnGrid L P)
    (he : EnergyOn (P.image (gridMod L)) M) : EnergyOn P (2*M) :=
  EnergyOn.of_image (gridChart_injOn hL hg id (fun _ _ _ _ h => h))
    (fun _ hs => addEnergy_gridMod_le hL (hg.mono hs)) he

/-- Transfer the *all-subsets* raw energy inequality, in the two-cyclic chart. -/
theorem energyOn_gridBoth {L M N : ℕ} (hL : 8*N < L) {P : Finset Point}
    (box : ∀ p ∈ P, |p.1| ≤ 2*(N:ℤ)) (hg : OnGrid L P)
    (he : EnergyOn (P.image (gridBoth L)) M) : EnergyOn P (2*M) := by
  have hbox (p) (hp : p ∈ P) : |p.1| ≤ 4*(N:ℤ) := (box p hp).trans (by omega)
  exact EnergyOn.of_image (gridChart_injOn (by omega) hg _
    (fun x hx y hy h => cast_inj_box hL (hbox x hx) (hbox y hy) h))
    (fun _ hs => addEnergy_gridBoth_le hL (fun p hp => box p (hs hp)) (hg.mono hs)) he

/-- Forward form, starting from a finite set of modular endpoints rather
than a set of lifted grid points. -/
theorem addEnergy_le_two_lift {L : ℕ} (hL : 0 < L) (A : Finset (ℤ × ZMod L)) :
    addEnergy A A ≤ 2*addEnergy (A.image (gridLift L)) (A.image (gridLift L)) := by
  have h := addEnergy_gridMod_le hL (onGrid_lift hL A)
  simpa only [image_image, Function.comp_def, gridMod_lift hL, image_id'] using h

/-- Starting with modular records, no inverse-chart or subimage reasoning is
required of the consumer. -/
theorem energyOn_lift {L M : ℕ} (hL : 0 < L) {A : Finset (ℤ × ZMod L)}
    (he : EnergyOn A M) : EnergyOn (A.image (gridLift L)) (2*M) := by
  apply energyOn_gridMod hL (onGrid_lift hL A)
  simpa only [image_image, Function.comp_def, gridMod_lift hL, image_id'] using he

/-- Consume any natural-coefficient energy bound on the original modular
role. For example the producer may return `M = 81*B^4*L`; one only has to
check `2*M ≤ J*N` at the chosen selection scale `J`. -/
theorem Role.of_gridEnergy {α : Type*} {R : Finset α} {N L J M : ℕ} {e : α → ℤ × ZMod L}
    (hL : 0 < L) (box : ∀ r ∈ R, |(e r).1| ≤ 2*(N:ℤ))
    (cap : ∀ h, (R.filter fun r => (e r).1 = h).card ≤ J) (coeff : 2*M ≤ J*N)
    (raw : EnergyOn (R.image e) M) : Role R (gridLift L ∘ e) N J := by
  refine Role.of_horizontal box cap ?_
  have h := energyOn_lift hL raw
  rw [image_image] at h
  exact fun S hS => (h S hS).trans (Nat.mul_le_mul_right _ coeff)

/-- The unnormalized real inequality at the `P773PeakEnergy.peak_energy`
interface. Its hypotheses (box, bounded function and derivative peaks) are
hereditary, so that theorem may be applied to each `S ⊆ A`. -/
def PeakBound (N L : ℕ) (b : ℝ) (A : Finset (ℤ × ZMod L)) : Prop :=
  ∀ S ⊆ A, (b*(N:ℝ))^4*(S.card:ℝ)^4 ≤ (L:ℝ)^5*(addEnergy S S:ℝ)

/-- The sharper Gabor/Moyal coefficient `L*(2*N+1)^4` implies the `L^5` form. -/
theorem PeakBound.of_moyal {N L : ℕ} {b : ℝ} {A : Finset (ℤ × ZMod L)} (hL : 2*N < L)
    (raw : ∀ S ⊆ A, (b*(N:ℝ))^4*(S.card:ℝ)^4 ≤ (L:ℝ)*(2*(N:ℝ)+1)^4*(addEnergy S S:ℝ)) :
    PeakBound N L b A := by
  have hl : 2*(N:ℝ)+1 ≤ (L:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hL)
  intro S hs
  calc
    _ ≤ (L:ℝ)*(2*(N:ℝ)+1)^4*(addEnergy S S:ℝ) := raw S hs
    _ ≤ (L:ℝ)*(L:ℝ)^4*(addEnergy S S:ℝ) := by gcongr
    _ = _ := by ring

/-- Normalize the raw bound with reciprocal threshold `B` and grid size
`L ≤ D*N`. Keeping `B,D` separate also handles constants in the grid size. -/
theorem energyOn_of_peak {N L B D : ℕ} {b : ℝ} {A : Finset (ℤ × ZMod L)}
    (hN : 0 < N) (hL : L ≤ D*N) (hb : 1 ≤ (B:ℝ)*b) (raw : PeakBound N L b A) :
    EnergyOn A (B^4*D^5*N) := by
  intro S hS
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hLr : (L:ℝ) ≤ (D:ℝ)*N := by exact_mod_cast hL
  have hBN : (N:ℝ) ≤ B*(b*N) := calc
    _ = 1*(N:ℝ) := (one_mul _).symm
    _ ≤ ((B:ℝ)*b)*N := mul_le_mul_of_nonneg_right hb hNr.le
    _ = _ := mul_assoc ..
  have h : (N:ℝ)^4*(S.card:ℝ)^4 ≤ (N:ℝ)^4*((B:ℝ)^4*D^5*N*(addEnergy S S:ℝ)) := calc
    _ ≤ ((B:ℝ)*(b*N))^4*(S.card:ℝ)^4 := by gcongr
    _ = (B:ℝ)^4*((b*N)^4*(S.card:ℝ)^4) := by ring
    _ ≤ (B:ℝ)^4*((L:ℝ)^5*(addEnergy S S:ℝ)) := mul_le_mul_of_nonneg_left (raw S hS) (by positivity)
    _ ≤ (B:ℝ)^4*(((D:ℝ)*N)^5*(addEnergy S S:ℝ)) := by gcongr
    _ = _ := by ring
  exact_mod_cast (le_of_mul_le_mul_left h (pow_pos hNr 4))

private theorem le_pow10 {K : ℕ} (hK : 2 ≤ K) : K ≤ K^10 := by
  simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < K) (by decide : 1 ≤ 10)

/-- A raw modular endpoint role gives an ordinary real role. The conversion
cost is `K^10` when `L ≤ K*N` and the peaks have threshold at least `1/K`. -/
theorem role_of_peak {α : Type*} {R : Finset α} {N L K : ℕ} {b : ℝ}
    {e : α → ℤ × ZMod L} (hK : 2 ≤ K) (hN : 0 < N) (hL : 0 < L) (fit : L ≤ K*N)
    (hb : 1 ≤ (K:ℝ)*b) (box : ∀ r ∈ R, |(e r).1| ≤ 2*(N:ℤ))
    (cap : ∀ h, (R.filter fun r => (e r).1 = h).card ≤ K)
    (raw : PeakBound N L b (R.image e)) : Role R (gridLift L ∘ e) N (K^10) := by
  apply Role.of_gridEnergy hL box (fun h => (cap h).trans (le_pow10 hK)) _ (energyOn_of_peak hN fit hb raw)
  calc
    2*(K^4*K^5*N) ≤ K*(K^4*K^5*N) := Nat.mul_le_mul_right _ hK
    _ = _ := by ring

set_option exponentiation.threshold 4096 in
/-- End-to-end mixed-grid interface: f-38 raw inequalities on the two
native endpoint images give small-doubling *real* graphs retaining the same
joint records. `e₀,e₁` are the actual modular endpoints, not energy witnesses. -/
theorem select_two_peaks {α : Type*} {R : Finset α} {N L K : ℕ} {b₀ b₁ : ℝ}
    {e₀ e₁ : α → ℤ × ZMod L} (hK : 2 ≤ K) (hN : 0 < N) (hL : 0 < L) (fit : L ≤ K*N)
    (dense : N ≤ K*R.card) (upper : R.card ≤ K*N) (hb₀ : 1 ≤ (K:ℝ)*b₀) (hb₁ : 1 ≤ (K:ℝ)*b₁)
    (box₀ : ∀ r ∈ R, |(e₀ r).1| ≤ 2*(N:ℤ)) (box₁ : ∀ r ∈ R, |(e₁ r).1| ≤ 2*(N:ℤ))
    (cap₀ : ∀ h, (R.filter fun r => (e₀ r).1 = h).card ≤ K)
    (cap₁ : ∀ h, (R.filter fun r => (e₁ r).1 = h).card ≤ K)
    (raw₀ : PeakBound N L b₀ (R.image e₀)) (raw₁ : PeakBound N L b₁ (R.image e₁)) :
    ∃ T ⊆ R, ∃ X ⊆ R.image (gridLift L ∘ e₀), ∃ Y ⊆ R.image (gridLift L ∘ e₁),
      (∀ r ∈ T, gridLift L (e₀ r) ∈ X ∧ gridLift L (e₁ r) ∈ Y) ∧ N ≤ K^220*T.card ∧
      GraphOK X N (K^3000) ∧ GraphOK Y N (K^3000) := by
  have hJ := le_pow10 hK
  obtain ⟨T,hT,X,hX,Y,hY,hm,hd,hGX,hGY⟩ := select_two (hK.trans hJ)
    (dense.trans (Nat.mul_le_mul_right _ hJ)) (upper.trans (Nat.mul_le_mul_right _ hJ))
    (role_of_peak hK hN hL fit hb₀ box₀ cap₀ raw₀) (role_of_peak hK hN hL fit hb₁ box₁ cap₁ raw₁)
  exact ⟨T,hT,X,hX,Y,hY,hm,by simpa only [← pow_mul] using hd,
    by simpa only [← pow_mul] using hGX, by simpa only [← pow_mul] using hGY⟩

end
end P773Select
