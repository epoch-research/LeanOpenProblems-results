import FormalConjecturesUtil

/-! # Finite stability under near multiplication of separated permutations. -/

open Finset Function
namespace Erdos713.MetricRounding

variable {G : Type*} [Group G]

/-- The data of a bi-invariant `ℕ`-valued pseudometric, as for permutations
with the Hamming distance. No ambient metric instances are chosen. -/
structure DistModel (G : Type*) [Group G] where
  d : G → G → ℕ
  self (x) : d x x = 0
  symm (x y) : d x y = d y x
  tri (x y z) : d x z ≤ d x y + d y z
  left (x y z) : d (x * y) (x * z) = d y z
  right (x y z) : d (x * z) (y * z) = d x y

variable (M : DistModel G)

theorem DistModel.dmul (x y u v : G) : M.d (x * u) (y * v) ≤ M.d x y + M.d u v := by
  exact (M.tri _ (y * u) _).trans_eq (congrArg₂ (· + ·) (M.right _ _ _) (M.left _ _ _))

private theorem dense_product [Fintype G] (S : Finset G) (h : Fintype.card G < 2 * S.card)
    (x : G) : ∃ a ∈ S, ∃ b ∈ S, x = a * b⁻¹ := by
  classical
  let T := S.map (Equiv.mulLeft x).toEmbedding
  have hc : ∃ a ∈ S, a ∈ T := by
    have ht : T.card = S.card := Finset.card_map _
    have := Finset.card_union_add_card_inter S T
    have := Finset.card_le_univ (S ∪ T)
    have hst : 0 < (S ∩ T).card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hst
    exact ⟨a, (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩
  obtain ⟨a, ha, hat⟩ := hc
  obtain ⟨b, hb, he⟩ := Finset.mem_map.mp hat
  change x * b = a at he
  exact ⟨a, ha, b, hb, by simp [← he]⟩

open scoped Classical in
/-- For a finite group, **more than three quarters** of the elements squaring to `1`
already forces *all* elements to square to `1`. -/
theorem exponent_two_of_many_self_inv [Fintype G]
    (h : 3 * Fintype.card G < 4 * (univ.filter fun x : G ↦ x⁻¹ = x).card) :
    ∀ x : G, x⁻¹ = x := by
  classical
  let S := univ.filter fun x : G ↦ x⁻¹ = x
  have hs : ∀ x : G, x ∈ S ↔ x⁻¹ = x := by simp [S]
  change 3 * Fintype.card G < 4 * S.card at h
  have hmaj : Fintype.card G < 2 * S.card := by omega
  have hcent (a : G) (ha : a ∈ S) : ∀ g : G, Commute a g := by
    let T := S.map (Equiv.mulLeft a).toEmbedding
    have ht : T.card = S.card := Finset.card_map _
    have hp : Fintype.card G < 2 * (S ∩ T).card := by
      have := Finset.card_union_add_card_inter S T
      have := Finset.card_le_univ (S ∪ T)
      omega
    have hall (x : G) (hx : x ∈ S ∩ T) : Commute a x := by
      obtain ⟨hxs,hxt⟩ := mem_inter.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hxt
      change Commute a (a * b)
      have hh : Commute a b := by
        have hab := (hs _).mp hxs
        change (a*b)⁻¹ = a*b at hab
        simpa [Commute, SemiconjBy, (hs _).mp hb, (hs _).mp ha] using hab.symm
      exact (Commute.refl a).mul_right hh
    intro g
    obtain ⟨p,hp,q,hq,rfl⟩ := dense_product _ hp g
    exact (hall _ hp).mul_right (hall _ hq).inv_right
  intro x
  obtain ⟨a,ha,b,hb,rfl⟩ := dense_product S hmaj x
  simp only [mul_inv_rev, (hs _).mp ha, (hs _).mp hb]
  exact (hcent a ha b).eq.symm

/-- Rounding approximate multiplication to a separated finite table produces a genuine group. -/
@[instance_reducible] def DistModel.roundedGroup {K : Type*} (ψ : K → G) {r : ℕ}
    (hsep : ∀ x y : K, x ≠ y → 4*r < M.d (ψ x) (ψ y))
    (μ : K → K → K) (e : K) (iv : K → K)
    (hm : ∀ x y, M.d (ψ (μ x y)) (ψ x * ψ y) ≤ r)
    (he : M.d (ψ e) 1 ≤ r)
    (hi : ∀ x, M.d (ψ (iv x)) (ψ x)⁻¹ ≤ r) : Group K := by
  let _ : Mul K := ⟨μ⟩
  let _ : One K := ⟨e⟩
  let _ : Inv K := ⟨iv⟩
  have close {x y : K} (h : M.d (ψ x) (ψ y) ≤ 4*r) : x=y :=
    by_contra fun hn ↦ (hsep x y hn).not_ge h
  apply Group.ofLeftAxioms
  · intro x y z
    change μ (μ x y) z = μ x (μ y z)
    apply close
    calc
      _ ≤ M.d (ψ (μ (μ x y) z)) (ψ (μ x y) * ψ z) + M.d (ψ (μ x y) * ψ z) (ψ (μ x (μ y z))) := M.tri _ _ _
      _ ≤ r + (M.d (ψ (μ x y) * ψ z) ((ψ x * ψ y) * ψ z) + M.d ((ψ x * ψ y) * ψ z) (ψ (μ x (μ y z)))) := Nat.add_le_add (hm _ _) (M.tri _ _ _)
      _ ≤ r + (r + (M.d (ψ x * (ψ y * ψ z)) (ψ x * ψ (μ y z)) + M.d (ψ x * ψ (μ y z)) (ψ (μ x (μ y z))))) := by
        rw [M.right, mul_assoc]; exact Nat.add_le_add_left (Nat.add_le_add (hm _ _) (M.tri _ _ _)) _
      _ ≤ r + (r + (r+r)) := by
        rw [M.left, M.symm (ψ y * ψ z), M.symm (ψ x * _)]
        exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (hm _ _) (hm _ _)) _) _
      _ = 4*r := by omega
  · intro x
    change μ e x = x
    apply close
    have h1 := hm e x
    have h2 := M.tri (ψ (μ e x)) (ψ e * ψ x) (ψ x)
    have h3 := M.right (ψ e) 1 (ψ x)
    simp only [one_mul] at h3
    omega
  · intro x
    change μ (iv x) x = e
    apply close
    have h1 := hm (iv x) x
    have h2 := M.tri (ψ (μ (iv x) x)) (ψ (iv x) * ψ x) (ψ e)
    have h3 := M.tri (ψ (iv x) * ψ x) 1 (ψ e)
    have h4 := M.right (ψ (iv x)) (ψ x)⁻¹ (ψ x)
    simp only [inv_mul_cancel] at h4
    have h5 := hi x
    rw [M.symm 1] at h3
    omega

section Transfer
open scoped Classical

variable {Q : Type*} [Fintype Q] (φ : Q → G)

/-- A matching witnessing that `g` nearly permutes the rows `φ`. -/
noncomputable def defect (g : G) (d : ℕ) (p : Equiv.Perm Q) : Finset Q :=
  univ.filter fun i ↦ d < M.d (g * φ i) (φ (p i))

@[simp] theorem mem_defect {g : G} {d} {p : Equiv.Perm Q} {i} :
    i ∈ defect M φ g d p ↔ d < M.d (g * φ i) (φ (p i)) := by simp [defect]

def Transfers (g : G) (m d : ℕ) : Prop :=
  ∃ p : Equiv.Perm Q, (defect M φ g d p).card ≤ m

private theorem defect_mul_subset (g h : G) (r s : ℕ) (p q : Equiv.Perm Q) :
    defect M φ (g*h) (r+s) (p*q) ⊆ defect M φ h s q ∪ (defect M φ g r p).map q.symm.toEmbedding := by
  intro i hi
  simp only [mem_defect, mem_union, mem_map_equiv, Equiv.symm_symm] at *
  by_contra! hn
  have ht := M.tri (g*(h*φ i)) (g*φ (q i)) (φ (p (q i)))
  rw [M.left] at ht
  change r+s < M.d ((g*h)*φ i) (φ (p (q i))) at hi
  rw [mul_assoc] at hi
  omega

variable {M φ}

theorem Transfers.mul {g h : G} {m n d e : ℕ}
    (hg : Transfers M φ g m d) (hh : Transfers M φ h n e) :
    Transfers M φ (g*h) (m+n) (d+e) := by
  obtain ⟨p,hp⟩ := hg
  obtain ⟨q,hq⟩ := hh
  refine ⟨p*q, ?_⟩
  have hh := (card_le_card (defect_mul_subset M φ g h d e p q)).trans (card_union_le _ _)
  simp only [card_map] at hh
  omega

theorem Transfers.inv {g : G} {m d : ℕ} (hg : Transfers M φ g m d) :
    Transfers M φ g⁻¹ m d := by
  obtain ⟨p,hp⟩ := hg
  refine ⟨p.symm, le_trans (Finset.card_le_card (t := (defect M φ g d p).map p.toEmbedding) ?_) ?_⟩
  · intro i hi
    simp only [mem_defect, mem_map_equiv] at *
    rw [p.apply_symm_apply]
    have h := M.left g (g⁻¹ * φ i) (φ (p.symm i))
    simp only [mul_inv_cancel_left] at h
    rwa [M.symm, h]
  · simpa only [card_map] using hp

variable (M φ)

private theorem exists_avoiding {l m d : ℕ} {g : G} {A : Finset Q}
    (h : Transfers M φ g l d) (hA : Fintype.card Q ≤ A.card + m)
    (hm : l + 2*m < Fintype.card Q) : ∃ a ∈ A, ∃ b ∈ A, M.d g (φ b * (φ a)⁻¹) ≤ d := by
  obtain ⟨p, hp⟩ := h
  let B := defect M φ g d p ∪ Aᶜ ∪ (Aᶜ.map p.symm.toEmbedding)
  have hB : B.card < Fintype.card Q := by
    have h1 := card_union_le (defect M φ g d p) Aᶜ
    have h2 := card_union_le (defect M φ g d p ∪ Aᶜ) (Aᶜ.map p.symm.toEmbedding)
    simp only [card_map, card_compl] at h1 h2
    dsimp only [B]
    omega
  obtain ⟨i,hi⟩ : Bᶜ.Nonempty := Finset.card_pos.mp (by rw [card_compl]; omega)
  simp only [B, mem_compl, mem_union, mem_map_equiv, Equiv.symm_symm, not_or, not_not] at hi
  refine ⟨i, hi.1.2, p i, hi.2, ?_⟩
  have h4 := not_lt.mp <| mt (mem_defect M φ).mpr hi.1.1
  rw [← M.right g (φ (p i) * (φ i)⁻¹) (φ i)]; simpa using h4

private theorem transfers_gap {r m d : ℕ} {g h : G} (hg : Transfers M φ g m d)
    (hh : Transfers M φ h m d) {A : Finset Q} {n : ℕ} (hA : Fintype.card Q ≤ A.card+n) (hcard : 2*m+2*n < Fintype.card Q)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → r+2*d < M.d (φ i) (φ j))
    (hd : M.d g h ≤ r) : M.d g h ≤ 2*d := by
  obtain ⟨p,hp⟩ := hg
  obtain ⟨q,hq⟩ := hh
  let B := (defect M φ g d p ∪ defect M φ h d q) ∪ ((Aᶜ.map p.symm.toEmbedding) ∪ (Aᶜ.map q.symm.toEmbedding))
  have hB : B.card < Fintype.card Q := by
    dsimp [B]
    have := Finset.card_union_le (defect M φ g d p) (defect M φ h d q)
    have := card_union_le (Aᶜ.map p.symm.toEmbedding) (Aᶜ.map q.symm.toEmbedding)
    have := card_union_le (defect M φ g d p ∪ defect M φ h d q) ((Aᶜ.map p.symm.toEmbedding) ∪ (Aᶜ.map q.symm.toEmbedding))
    simp only [card_map, card_compl] at *
    omega
  obtain ⟨i,hi⟩ : Bᶜ.Nonempty := Finset.card_pos.mp (by rw [card_compl]; omega)
  simp only [B, mem_compl, mem_union, mem_defect, mem_map_equiv, Equiv.symm_symm, not_or, not_lt, not_not] at hi
  rcases hi with ⟨hi,hiA⟩
  have he : p i = q i := by
    by_contra hne
    have hsep := sep (p i) hiA.1 (q i) hiA.2 hne
    have h1 := M.tri (φ (p i)) (g*φ i) (φ (q i))
    have h2 := M.tri (g*φ i) (h*φ i) (φ (q i))
    rw [M.symm (φ (p i)) (g*φ i)] at h1
    rw [M.right] at h2
    omega
  rw [← M.right g h (φ i)]
  have h3 := M.tri (g*φ i) (φ (p i)) (h*φ i)
  rw [he, M.symm (φ (q i)) (h*φ i)] at h3
  rw [he] at hi
  omega

private theorem transfers_card_upper {K : Type*} [Fintype K] (ψ : K → G) {m d : ℕ}
    (sep : ∀ i j, i ≠ j → 2*d < M.d (ψ i) (ψ j))
    (htrans : ∀ k, Transfers M φ (ψ k) m d) :
    Fintype.card K * (Fintype.card Q - m) ≤ Fintype.card Q ^ 2 := by
  choose τ hτ using htrans
  let P (k : K) (i : Q) := M.d (ψ k*φ i) (φ (τ k i)) ≤ d
  have rows (k : K) : Fintype.card Q - m ≤ (univ.filter (P k)).card := by
    have h := Finset.card_filter_add_card_filter_not (s := univ) (P k)
    simp only [card_univ, P, not_le] at h
    have hh := hτ k
    dsimp only [defect] at hh
    dsimp only [P]
    apply Nat.sub_le_of_le_add
    exact h ▸ Nat.add_le_add_left hh _
  have cols (i : Q) : (univ.filter fun k ↦ P k i).card ≤ Fintype.card Q := by
    refine le_trans (le_of_eq <| Eq.symm <| (card_image_iff (f := fun k ↦ τ k i)).mpr ?_) (card_le_univ _)
    intro k hk l hl he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.mem_univ, true_and, P] at hk hl
    by_contra hn
    have h1 := M.tri (ψ k*φ i) (φ (τ k i)) (ψ l*φ i)
    change τ k i = τ l i at he
    rw [M.right, M.symm (φ (τ k i))] at h1
    rw [← he] at hl
    exact (sep _ _ hn).not_ge (by omega)
  calc
    _ = ∑ _ : K, (Fintype.card Q - m) := by simp
    _ ≤ ∑ k : K, (univ.filter (P k)).card := Finset.sum_le_sum fun k _ ↦ rows k
    _ = ∑ i : Q, (univ.filter fun k ↦ P k i).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _ : Q, Fintype.card Q := Finset.sum_le_sum fun i _ ↦ cols i
    _ = _ := by simp [pow_two]

/-- Stability of the order of a separated almost-closed involutive translation table.
If `m=o(#Q)` then these explicit cardinality bounds give `#Q ~ 2^k`. -/
theorem approximate_two_order {m d : ℕ} (A : Finset Q)
    (hcard : 16*m < Fintype.card Q) (hdense : Fintype.card Q ≤ A.card + m)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 100*d < M.d (φ i) (φ j))
    (htrans : ∀ i ∈ A, Transfers M φ (φ i) m d)
    (hInv : ∀ i ∈ A, M.d (φ i * φ i) 1 ≤ d) :
    ∃ k : ℕ, A.card ≤ 2^k ∧ 2^k * (Fintype.card Q - 2*m) ≤ (Fintype.card Q)^2 := by
  classical
  let T : Finset G := (A ×ˢ A).image fun x : Q×Q ↦ φ x.1 * (φ x.2)⁻¹
  have memT (g : G) : g ∈ T ↔ ∃ a ∈ A, ∃ b ∈ A, φ b * (φ a)⁻¹ = g := by
    constructor
    · intro h
      obtain ⟨⟨b,a⟩,hi,he⟩ := Finset.mem_image.mp h
      exact ⟨a, (mem_product.mp hi).2, b, (mem_product.mp hi).1, he⟩
    · rintro ⟨a, ha, b, hb, he⟩
      exact Finset.mem_image.mpr ⟨⟨b,a⟩, mem_product.mpr ⟨hb, ha⟩, he⟩
  have hT (t : T) : Transfers M φ t.val (2*m) (2*d) := by
    obtain ⟨a,ha,b,hb,he⟩ := (memT _).mp t.property
    rw [← he, two_mul, two_mul]
    exact (htrans b hb).mul (htrans a ha).inv
  have gap (x y : T) : M.d x.val y.val ≤ 50*d → M.d x.val y.val ≤ 4*d := by
    intro hh
    have := transfers_gap M φ (hT x) (hT y) hdense (by omega) (r := 50*d)
      (fun i hi j hj h ↦ by have := sep i hi j hj h; omega) hh
    omega
  let s : Setoid (↥T) := ⟨fun x y ↦ M.d x.val y.val ≤ 4*d,
    fun x ↦ by rw [M.self]; omega,
    fun {x y} h ↦ by rwa [M.symm],
    fun {x y z} h1 h2 ↦ gap x z (by have := M.tri x.val y.val z.val; omega)⟩
  let K := Quotient s
  let _ : Fintype K := Fintype.ofFinite K
  let π : (↥T) → K := Quotient.mk s
  let ψ : K → G := fun x ↦ x.out.val
  have rep (x : T) : M.d (ψ (π x)) x.val ≤ 4*d := by
    exact (Quotient.exact <| Quotient.out_eq (π x) : s.r (π x).out x)
  have far (x y : K) (hne : x ≠ y) : 50*d < M.d (ψ x) (ψ y) := by
    apply lt_of_not_ge
    intro hxy
    exact hne <| calc
      x = π x.out := (Quotient.out_eq x).symm
      _ = π y.out := @Quotient.sound _ s _ _ (gap x.out y.out hxy)
      _ = y := Quotient.out_eq y
  have prod (x y : K) : ∃ z : K, M.d (ψ z) (ψ x * ψ y) ≤ 8*d := by
    have ht := (hT x.out).mul (hT y.out)
    obtain ⟨a,ha,b,hb,hab⟩ := exists_avoiding M φ ht hdense (by omega)
    let u : ↥T := ⟨φ b * (φ a)⁻¹, (memT _).mpr ⟨a,ha,b,hb,rfl⟩⟩
    refine ⟨π u, ?_⟩
    change M.d (ψ x * ψ y) u.val ≤ _ at hab
    have := M.tri (ψ (π u)) u.val (ψ x * ψ y)
    rw [M.symm u.val] at this
    have hr := rep u
    omega
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  let t₀ : ↥T := ⟨1, (memT _).mpr ⟨a₀, ha₀, a₀, ha₀, by simp⟩⟩
  have invs (x : K) : ∃ y : K, M.d (ψ y) (ψ x)⁻¹ ≤ 4*d := by
    obtain ⟨a,ha,b,hb,he⟩ := (memT _).mp x.out.property
    let v : ↥T := ⟨φ a * (φ b)⁻¹, (memT _).mpr ⟨b, hb, a, ha, rfl⟩⟩
    refine ⟨π v, ?_⟩
    change M.d (ψ (π v)) x.out.val⁻¹ ≤ 4*d
    simpa only [← he, mul_inv_rev, inv_inv] using rep v
  choose μ hμ using prod
  choose iv hiv using invs
  have hOne : M.d (ψ (π t₀)) 1 ≤ 4*d := rep t₀
  let _ : Group K := M.roundedGroup ψ (r := 8*d) (fun x y h ↦ by have := far x y h; omega)
    μ (π t₀) iv hμ (by omega) (fun x ↦ by have := hiv x; omega)
  have hψone : M.d (ψ 1) 1 ≤ 4*d := hOne
  have hψmul (x y : K) : M.d (ψ (x*y)) (ψ x * ψ y) ≤ 8*d := hμ x y
  have rows (i : A) : ∃ k : K, M.d (ψ k) (φ i) ≤ 5*d := by
    obtain ⟨a,ha,b,hb,hab⟩ := exists_avoiding M φ (htrans i.val i.property) hdense (by omega)
    let u : ↥T := ⟨φ b * (φ a)⁻¹, (memT _).mpr ⟨a,ha,b,hb,rfl⟩⟩
    refine ⟨π u, ?_⟩
    change M.d (φ i) u.val ≤ _ at hab
    have := M.tri (ψ (π u)) u.val (φ i)
    rw [M.symm u.val] at this
    have hr := rep u
    omega
  choose f hf using rows
  have inj : Injective f := by
    intro a b hab
    by_contra hn
    have hn' : a.val ≠ b.val := fun he ↦ hn (Subtype.ext he)
    have h1 := M.tri (φ a) (ψ (f a)) (φ b)
    rw [M.symm (φ a) (ψ (f a))] at h1
    have h2 := hf b
    rw [← hab] at h2
    have := sep a a.property b b.property hn'
    have := hf a
    omega
  have invol (i : A) : (f i)⁻¹ = f i := by
    apply inv_eq_of_mul_eq_one_right
    by_contra! hn
    have h1 := hψmul (f i) (f i)
    have h2 := M.dmul (ψ (f i)) (φ i) (ψ (f i)) (φ i)
    have h3 := M.tri (ψ (f i * f i)) (ψ (f i)*ψ (f i)) (ψ 1)
    have h4 := M.tri (ψ (f i)*ψ (f i)) (φ i*φ i) (ψ 1)
    have h5 := M.tri (φ i*φ i) 1 (ψ 1)
    rw [M.symm 1] at h5
    have := far (f i*f i) 1 hn
    have := hInv i i.property
    have := hf i
    omega
  have upper := transfers_card_upper M φ ψ (m := 2*m) (d := 2*d)
    (fun x y h ↦ by have := far x y h; omega) fun k ↦ hT k.out
  have Icard : A.card ≤ (univ.filter fun x : K ↦ x⁻¹=x).card := by
    rw [← Fintype.card_coe A]
    simpa only [← Fintype.card_subtype] using Fintype.card_le_of_injective
      (fun x : A ↦ (⟨f x, invol x⟩ : {k : K // k⁻¹ = k})) (fun a b h ↦ inj (congrArg Subtype.val h))
  have Icard' : A.card ≤ Fintype.card K := Icard.trans (Finset.card_le_univ _)
  have hmaj : 3*Fintype.card K < 4*A.card := by
    by_contra! hn
    have hm : 2*m ≤ Fintype.card Q := by omega
    have hplus := Nat.sub_add_cancel hm
    have hlow : 4*A.card*(Fintype.card Q-2*m) ≤ 3 * (Fintype.card Q)^2 :=
      (Nat.mul_le_mul_right _ hn).trans (by rw [Nat.mul_assoc]; gcongr)
    have hAp := Nat.mul_le_mul_right (Fintype.card Q-2*m) hdense
    have hQ := Nat.mul_le_mul_left (Fintype.card Q) (show 16*m+1 ≤ Fintype.card Q by omega)
    nlinarith only [hlow,hAp,hQ,hplus,hm, show 0 < Fintype.card Q by omega,
      congrArg (fun x : ℕ ↦ (Fintype.card Q)*x) hplus,
      congrArg (fun x : ℕ ↦ m*x) hplus, Nat.zero_le (m*m)]
  have h2 := exponent_two_of_many_self_inv (G := K) (hmaj.trans_le (Nat.mul_le_mul_left 4 (by convert! Icard using 1; congr 1; ext; simp)))
  have hp : IsPGroup 2 K := fun x ↦ ⟨1, by simpa [pow_two] using mul_eq_one_iff_inv_eq.mpr (h2 x)⟩
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hp
  rw [Nat.card_eq_fintype_card] at hk
  exact ⟨k,hk ▸ Icard',hk ▸ upper⟩

end Transfer
section Latin

variable (Q : Type*) [Fintype Q] [DecidableEq Q]

private def bit {V : Type*} [DecidableEq V] (a b : V) : ℕ := if a=b then 0 else 1

private theorem hamming_sum (g h : Equiv.Perm Q) :
    hammingDist (g : Q → Q) h = ∑ x, bit (g x) (h x) := by simp [hammingDist, Finset.card_filter, bit]

/-- Unnormalized Hamming distance on permutations is bi-invariant. -/
def hammingModel : DistModel (Equiv.Perm Q) where
  d g h := hammingDist (g : Q → Q) h
  self _ := hammingDist_self _
  symm _ _ := hammingDist_comm _ _
  tri _ _ _ := hammingDist_triangle _ _ _
  left g h k := hammingDist_comp (fun _ ↦ (g : Q → Q)) (fun _ ↦ g.injective)
  right g h k := by
    simp only [hamming_sum, Equiv.Perm.mul_apply]
    exact Equiv.sum_comp k fun i ↦ bit (g i) (h i)

variable {Q}

/-- A permutation system and its evaluation bijections (one in every column of
its Latin square). -/
structure LatinRows (Q : Type*) where
  perm : Q → Equiv.Perm Q
  ev : Q → Equiv.Perm Q

variable (L : LatinRows Q)

/-- Left multiplication on `Q` transferred using evaluation at `x`. -/
def transport (x i : Q) : Equiv.Perm Q := (L.ev x).trans ((L.perm i).trans (L.ev x).symm)

omit [Fintype Q] [DecidableEq Q] in
theorem transport_apply (x i j : Q) : L.ev x (transport L x i j) = L.perm i (L.ev x j) := by
  simp [transport]

private def evalErr (x i : Q) : ℕ := bit (L.ev x i) (L.perm i x)

def tableError := ∑ x, ∑ i, evalErr L x i

private def comErr (i l x : Q) : ℕ := bit (L.perm i (L.perm l x)) (L.perm l (L.perm i x))

omit [Fintype Q] in
private lemma point_error (x i j l : Q) :
    bit (L.perm i (L.perm j (L.ev x l))) (L.perm (transport L x i j) (L.ev x l)) ≤
      comErr L j l x + comErr L i l (L.perm j x) + comErr L (transport L x i j) l x +
      (evalErr L x l + evalErr L x j + evalErr L x (transport L x i j)) := by
  have hb (u v : Q) : bit u v ≤ 1 := by simp [bit]; split_ifs <;> decide
  have hh := hb (L.perm i (L.perm j (L.ev x l))) (L.perm (transport L x i j) (L.ev x l))
  by_cases h1 : L.ev x l = L.perm l x
  · by_cases h2 : L.ev x j = L.perm j x
    · by_cases h3 : L.ev x (transport L x i j) = L.perm (transport L x i j) x
      · have he := transport_apply L x i j
        rw [h3,h2] at he
        simp only [evalErr, comErr, h1,h2,h3,bit]
        split_ifs <;> first | decide | grind
      · have hbad : evalErr L x (transport L x i j) = 1 := by simp [evalErr,bit,h3]
        omega
    · have hbad : evalErr L x j = 1 := by simp [evalErr,bit,h2]
      omega
  · have hbad : evalErr L x l = 1 := by simp [evalErr,bit,h1]
    omega

def totalComErr : ℕ := ∑ i, ∑ j, (hammingModel Q).d (L.perm i * L.perm j) (L.perm j * L.perm i)

private lemma reindex_comErr : ∑ x, ∑ j, ∑ l, comErr L j l x = totalComErr L := by
  change _ = ∑ j, ∑ l, hammingDist (⇑(L.perm j * L.perm l)) (⇑(L.perm l * L.perm j))
  simp_rw [hamming_sum]
  change _ = ∑ j, ∑ l, ∑ x, comErr L j l x
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

/-- Some column gives row-multiplication matchings whose summed error is controlled by
three times the total commutation error. -/
theorem exists_good_transport [Nonempty Q] : ∃ x, ∑ i, ∑ j,
    (hammingModel Q).d (L.perm i * L.perm j) (L.perm (transport L x i j)) ≤ 3 * (totalComErr L + Fintype.card Q * tableError L) := by
  let E x i j l := bit (L.perm i (L.perm j (L.ev x l))) (L.perm (transport L x i j) (L.ev x l))
  have hE (x i j : Q) : (hammingModel Q).d (L.perm i*L.perm j) (L.perm (transport L x i j)) = ∑ l, E x i j l := by
    change hammingDist _ _ = _
    rw [hamming_sum Q]
    exact (Equiv.sum_comp (L.ev x) (fun y ↦ bit ((L.perm i * L.perm j) y) (L.perm (transport L x i j) y))).symm.trans <|
      Finset.sum_congr rfl fun l _ ↦ by simp [E]
  have h₁ : ∑ x, ∑ _i : Q, ∑ j, ∑ l, comErr L j l x = Fintype.card Q * totalComErr L := by
    rw [Finset.sum_comm]
    simp [reindex_comErr]
  have h₂ : ∑ x, ∑ i, ∑ j, ∑ l, comErr L i l (L.perm j x) = Fintype.card Q * totalComErr L := by
    rw [Finset.sum_comm]
    apply Eq.trans _ (by simp [totalComErr, Finset.mul_sum] : (∑ i, Fintype.card Q * ∑ j, (hammingModel Q).d (L.perm i*L.perm j) (L.perm j*L.perm i)) = _)
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp_rw [(show ∀ j : Q, (∑ x, ∑ l, comErr L i l (L.perm j x)) = ∑ x, ∑ l, comErr L i l x from fun j ↦ Equiv.sum_comp (L.perm j) (fun x ↦ ∑ l, comErr L i l x)), Finset.sum_const, card_univ, nsmul_eq_mul]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    exact (hamming_sum Q (L.perm i*L.perm l) (L.perm l*L.perm i)).symm
  have h₃ : ∑ x, ∑ i, ∑ j, ∑ l, comErr L (transport L x i j) l x = Fintype.card Q * totalComErr L := by
    simp_rw [(show ∀ x i, (∑ j, ∑ l, comErr L (transport L x i j) l x) = ∑ j, ∑ l, comErr L j l x from fun x i ↦ Equiv.sum_comp (transport L x i) (fun j ↦ ∑ l, comErr L j l x))]
    exact h₁
  have eval₁ : (∑ x, ∑ _i : Q, ∑ _j : Q, ∑ l, evalErr L x l) = Fintype.card Q ^ 2 * tableError L := by
    simp; simp_rw [← Finset.mul_sum, tableError]; ring
  have eval₂ : (∑ x, ∑ _i : Q, ∑ j, ∑ _l : Q, evalErr L x j) = Fintype.card Q ^ 2 * tableError L := by
    simp; simp_rw [← Finset.mul_sum, tableError]; ring
  have eval₃ : (∑ x, ∑ i, ∑ j, ∑ _l : Q, evalErr L x (transport L x i j)) = Fintype.card Q ^ 2 * tableError L := by
    simp_rw [Finset.sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
    simp_rw [(show ∀ x i : Q, (∑ j, Fintype.card Q * evalErr L x (transport L x i j)) = ∑ j, Fintype.card Q * evalErr L x j from fun x i ↦ Equiv.sum_comp (transport L x i) (fun j ↦ Fintype.card Q * evalErr L x j))]
    simp; simp_rw [← Finset.mul_sum, tableError]; ring
  have hsum : (∑ x, ∑ i, ∑ j, (hammingModel Q).d (L.perm i*L.perm j) (L.perm (transport L x i j))) ≤ ∑ _ : Q, 3 * (totalComErr L + Fintype.card Q * tableError L) := by
    simp_rw [hE]
    refine le_trans (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun l _ ↦ point_error L x i j l) ?_
    simp only [Finset.sum_add_distrib, h₁, h₂, h₃, eval₁, eval₂, eval₃]
    simp; ring_nf; exact le_rfl
  obtain ⟨x,-,hx⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨x, hx⟩

omit [DecidableEq Q] in
private theorem markov_lower (f : Q → ℕ) (k : ℕ) :
    (k+1) * (univ.filter fun i ↦ k < f i).card ≤ ∑ i, f i := by
  simp only [card_filter, mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp_all

/-- A Latin permutation table with small mean-square commutation defect and near
involutions has order near a power of two. The term `d` sets the tolerated number
of bad entries in an individual row product, and can be a small fixed fraction
of the order. -/
theorem latin_two_order {m d : ℕ} (hcard : 48*m < Fintype.card Q) (hs : 102*d < Fintype.card Q)
    (hcom : 3 * (totalComErr L + Fintype.card Q * tableError L) ≤ (d+1) * m^2)
    (hinv : ∑ i, (hammingModel Q).d (L.perm i * L.perm i) 1 ≤ (d+1)*m) :
    ∃ k : ℕ, Fintype.card Q ≤ 2^k + 3*m ∧
      2^k * (Fintype.card Q - 6*m) ≤ (Fintype.card Q)^2 := by
  classical
  have _ : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x,hx⟩ := exists_good_transport L
  let err (i j : Q) := (hammingModel Q).d (L.perm i * L.perm j) (L.perm (transport L x i j))
  let cnt (i : Q) := (univ.filter fun j ↦ d < err i j).card
  have htotal := calc
    (d+1) * ∑ i, cnt i = ∑ i, (d+1) * cnt i := Finset.mul_sum _ _ _
    _ ≤ ∑ i, ∑ j, err i j := Finset.sum_le_sum fun i _ ↦ markov_lower (err i) d
    _ ≤ (d+1) * m^2 := hx.trans hcom
  have hc : ∑ i, cnt i ≤ m^2 := Nat.le_of_mul_le_mul_left htotal (by omega)
  let B := univ.filter fun i ↦ m < cnt i
  have hB : B.card ≤ m := by
    have h0 := (markov_lower cnt m).trans hc
    change (m+1)*B.card ≤ m^2 at h0
    by_contra! hn
    nlinarith only [h0, Nat.mul_le_mul_left (m+1) (show m+1 ≤ B.card by omega)]
  let C := univ.filter fun i ↦ d < (hammingModel Q).d (L.perm i * L.perm i) 1
  have hC : C.card ≤ m := Nat.le_of_mul_le_mul_left ((markov_lower _ d).trans hinv) (by omega)
  let bad (i : Q) := univ.filter fun x ↦ L.ev x i ≠ L.perm i x
  let D := univ.filter fun i ↦ d < (bad i).card
  have hW : ∑ i, (bad i).card ≤ (d+1)*m := by
    have heq : ∑ i, (bad i).card = tableError L := by
      simp [tableError,bad,evalErr,bit,Finset.card_filter]; rw [Finset.sum_comm]
    rw [heq]
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card Q) _ (by omega)
    have hp : Fintype.card Q * tableError L ≤ (d+1)*m^2 := by omega
    have hmq : m ≤ Fintype.card Q := by omega
    have := Nat.mul_le_mul_left ((d+1)*m) hmq
    nlinarith only [hp,this]
  have hD : D.card ≤ m := Nat.le_of_mul_le_mul_left ((markov_lower _ d).trans hW) (by omega)
  let A := ((B∪C)∪D)ᶜ
  have hA : Fintype.card Q ≤ A.card + 3*m := by
    dsimp [A]; rw [card_compl]; have := card_union_le B C; have := card_union_le (B∪C) D; omega
  have sep (i : Q) (hi : i ∈ A) (j : Q) (hj : j ∈ A) (hne : i ≠ j) :
      100*d < (hammingModel Q).d (L.perm i) (L.perm j) := by
    have hi' : (bad i).card ≤ d := by
      simp only [A,mem_compl,mem_union,not_or] at hi
      simpa [D] using hi.2
    have hj' : (bad j).card ≤ d := by
      simp only [A,mem_compl,mem_union,not_or] at hj
      simpa [D] using hj.2
    have hsub : (bad i ∪ bad j)ᶜ ⊆ univ.filter fun z ↦ L.perm i z ≠ L.perm j z := by
      intro z hz
      simp only [bad,mem_compl,mem_union,mem_filter,mem_univ,true_and,not_or,not_not] at hz
      simp only [mem_filter,mem_univ,true_and, ← hz.1, ← hz.2]
      exact (L.ev z).injective.ne hne
    change 100*d < #({z | L.perm i z ≠ L.perm j z})
    have hh := card_le_card hsub
    rw [card_compl] at hh
    have := card_union_le (bad i) (bad j)
    omega
  have rows (i) (hi : i ∈ A) : Transfers (hammingModel Q) L.perm (L.perm i) (3*m) d := by
    simp only [A,B,C,mem_compl,mem_union,mem_filter,mem_univ,true_and,not_or,not_lt] at hi
    refine ⟨transport L x i, ?_⟩
    change cnt i ≤ 3*m
    omega
  have sq (i) (hi : i ∈ A) : (hammingModel Q).d (L.perm i * L.perm i) 1 ≤ d := by
    simp only [A,B,C,mem_compl,mem_union,mem_filter,mem_univ,true_and,not_or,not_lt] at hi
    exact hi.1.2
  obtain ⟨k,hk,hk'⟩ := approximate_two_order (hammingModel Q) L.perm A (m := 3*m) (by omega) hA sep rows sq
  refine ⟨k, by omega, ?_⟩
  simpa only [← Nat.mul_assoc] using hk'

/-- Order stability starting from the nearly involutive relative-row permutations
of the Fano parallelogram law. -/
theorem latin_relative_two_order {m d : ℕ} (hcard : 48*m < Fintype.card Q) (hs : 102*d < Fintype.card Q)
    (hrel : 9 * (∑ i, ∑ j, (hammingModel Q).d
      ((L.perm i * (L.perm j)⁻¹)*(L.perm i * (L.perm j)⁻¹)) 1) + 3 * Fintype.card Q * tableError L ≤ (d+1)*m^2) :
    ∃ k : ℕ, Fintype.card Q ≤ 2^k + 3*m ∧
      2^k * (Fintype.card Q - 6*m) ≤ (Fintype.card Q)^2 := by
  classical
  let M := hammingModel Q
  let e (i j : Q) := M.d ((L.perm i*(L.perm j)⁻¹)*(L.perm i*(L.perm j)⁻¹)) 1
  let E := ∑ i, ∑ j, e i j
  let q := Fintype.card Q
  have qpos : 0 < q := by dsimp [q]; omega
  have _ : Nonempty Q := Fintype.card_pos_iff.mp qpos
  change 9*E + 3*q*tableError L ≤ (d+1)*m^2 at hrel
  obtain ⟨a,-,ha⟩ := Finset.exists_le_of_sum_le (f := fun a ↦ q * ∑ i, e i a) (g := fun _ ↦ E) (s := univ)
    univ_nonempty (by rw [← Finset.mul_sum, Finset.sum_comm]; simp [q,E])
  let L' : LatinRows Q := {
    perm := fun i ↦ L.perm i * (L.perm a)⁻¹
    ev := fun x ↦ L.ev ((L.perm a)⁻¹ x) }
  have hnorm (i j : Q) : M.d (L'.perm i*(L'.perm j)) (L'.perm j * L'.perm i) ≤ e i a + e j a + e i j := by
    let u := L'.perm i
    let v := L'.perm j
    change M.d (u*v) (v*u) ≤ _
    have h1 := M.tri (u*v) (u*v⁻¹) (v*u)
    have h2 := M.tri (u*v⁻¹) (v*u⁻¹) (v*u)
    rw [M.left] at h1
    rw [M.left, M.symm (u⁻¹) u] at h2
    have sqdist (g : Equiv.Perm Q) : M.d g g⁻¹ = M.d (g*g) 1 := by
      rw [← M.right g g⁻¹ g, inv_mul_cancel]
    rw [sqdist] at h1 h2
    have heuv : e i j = M.d (u*v⁻¹) (v*u⁻¹) := by
      change M.d _ 1 = _
      rw [show v*u⁻¹=(u*v⁻¹)⁻¹ by simp, sqdist]
      have hv : u*v⁻¹ = L.perm i * (L.perm j)⁻¹ := by dsimp [u,v,L']; group
      rw [hv]
    change M.d (u*v) (v*u) ≤ e j a + _ at h1
    change M.d (u*v⁻¹) (v*u) ≤ _ + e i a at h2
    omega
  have hcom : totalComErr L' ≤ 3*E := by
    have hh := Finset.sum_le_sum fun i (_ : i ∈ univ) ↦ Finset.sum_le_sum fun j (_ : j ∈ univ) ↦ hnorm i j
    change totalComErr L' ≤ _ at hh
    simp only [Finset.sum_add_distrib, Finset.sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at hh
    have hh1 : (∑ i, q * e i a) = q * ∑ i, e i a := (Finset.mul_sum _ _ _).symm
    change totalComErr L' ≤ (∑ i, q * e i a) + q*(∑ j, e j a) + E at hh
    rw [hh1] at hh; omega
  have heq : tableError L' = tableError L := Equiv.sum_comp ((L.perm a)⁻¹) (fun x ↦ ∑ i, evalErr L x i)
  apply latin_two_order L' hcard hs
  · rw [heq]; change 3*(totalComErr L' + q*tableError L) ≤ _
    nlinarith only [hcom,hrel]
  change ∑ i, e i a ≤ (d+1)*m
  apply Nat.le_of_mul_le_mul_left (c := q) _ qpos
  have hm : m ≤ q := by change m ≤ Fintype.card Q; omega
  have := Nat.mul_le_mul_left ((d+1)*m) hm
  calc
    q * ∑ i, e i a ≤ E := ha
    _ ≤ 9*E := by omega
    _ ≤ (d+1)*m^2 := by omega
    _ ≤ q*((d+1)*m) := by nlinarith only [this]

end Latin
end Erdos713.MetricRounding
