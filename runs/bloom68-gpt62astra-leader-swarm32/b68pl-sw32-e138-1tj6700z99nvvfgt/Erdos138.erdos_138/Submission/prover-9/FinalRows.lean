import Submission.QuadraticSamples

/-! # Local long-cell repair via biased Bernoulli row tables -/

namespace Erdos138.Quantized
open scoped BigOperators

/-- Word of scalar row addresses traced by a genuine rational quadratic. -/
def IsQuadWord {J R : ℕ} (x : Fin J → Fin R) : Prop :=
  ∃ A B C : ℚ, C ≠ 0 ∧ ∀ i, ((x i).val : ℚ) = A + B * i.val + C * (i.val : ℚ)^2

open scoped Classical in
noncomputable def quadWords (J R : ℕ) : Finset (Fin J → Fin R) :=
  Finset.univ.filter IsQuadWord

@[simp] theorem mem_quadWords {J R : ℕ} (x : Fin J → Fin R) : x ∈ quadWords J R ↔ IsQuadWord x := by
  classical simp [quadWords]

/-- Three values suffice to distinguish all possible integer-address
quadratic words, regardless of the height of their rational coefficients. -/
theorem quadWords_card_le {J R : ℕ} (hJ : 3 ≤ J) : (quadWords J R).card ≤ R^3 := by
  classical
  let π (x : Fin J → Fin R) : Fin 3 → Fin R := fun i ↦ x (Fin.castLE hJ i)
  have hi : Set.InjOn π (quadWords J R) := by
    intro x hx y hy he
    obtain ⟨A, B, C, _, h₁⟩ := (mem_quadWords x).mp hx
    obtain ⟨A', B', C', _, h₂⟩ := (mem_quadWords y).mp hy
    have hcoeff (i : Fin 3) : A + B*i.val + C*(i.val : ℚ)^2 = A' + B'*i.val + C'*(i.val : ℚ)^2 := by
      have ht : x (Fin.castLE hJ i) = y (Fin.castLE hJ i) := congrFun he i
      exact (h₁ _).symm.trans ((congrArg (fun z : Fin R ↦ (z.val : ℚ)) ht).trans (h₂ _))
    have h0 := hcoeff 0; have h1 := hcoeff 1; have h2 := hcoeff 2
    norm_num at h0 h1 h2
    have hb : B = B' := by linarith
    have hc : C = C' := by linarith
    funext i
    apply Fin.ext
    have ht : ((x i).val : ℚ) = (y i).val := by rw [h₁, h₂, h0, hb, hc]
    exact_mod_cast ht
  exact (Finset.card_le_card_of_injOn (t := Finset.univ) π (fun _ _ ↦ Finset.mem_univ _) hi).trans_eq (by simp)

theorem quadWord_distinct {J R : ℕ} (x : Fin J → Fin R) (hx : IsQuadWord x) :
    J/2 ≤ (Finset.univ.image x).card := by
  classical
  obtain ⟨A,B,C,hC,hx⟩ := hx
  have hle := Finset.card_le_mul_card_image (f := x) Finset.univ 2 (by
    intro z _
    let u : Fin J → ℚ := fun i ↦ (i.val : ℚ)
    have hu : Function.Injective u := by
      intro i j he
      change (i.val : ℚ) = j.val at he
      exact Fin.ext (by exact_mod_cast he : i.val = j.val)
    refine (Finset.card_le_card ?_).trans (quad_fiber_card_le_two Finset.univ hu.injOn A B C hC (z.val : ℚ))
    intro i hi
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr ⟨hm, ?_⟩
    change A + B*(i.val : ℚ) + C*(i.val : ℚ)^2 = (z.val : ℚ)
    rw [← hx i, he])
  simp at hle
  omega

/-- Applying a rare flip, represented by value zero of a table entry. -/
def repairBit {H : ℕ} (b : Bool) (z : Fin H) : Bool := b ^^ decide (z.val = 0)

open scoped Classical in
noncomputable def goodIntRows {R H : ℕ} (J : ℕ) (b : Fin R → Bool) : Finset (Fin R → Fin H) :=
  Finset.univ.filter (fun e ↦ ∀ x, IsQuadWord (J := J) x → ∀ c, ¬∀ i, repairBit (b (x i)) (e (x i)) = c)

@[simp] theorem mem_goodIntRows {J R H : ℕ} (b : Fin R → Bool) (e : Fin R → Fin H) :
    e ∈ goodIntRows J b ↔ ∀ x, IsQuadWord (J := J) x → ∀ c, ¬∀ i, repairBit (b (x i)) (e (x i)) = c := by
  classical simp [goodIntRows]

private theorem single_row_bound {J R H : ℕ} (hH : 2 ≤ H) (b : Fin R → Bool) (c : Bool)
    (x : Fin J → Fin R) (hx : IsQuadWord x) :
    (Finset.univ.filter fun (e : Fin R → Fin H) ↦ ∀ i, repairBit (b (x i)) (e (x i)) = c).card ≤
      (H-1)^(J/2) * H^(R-J/2) := by
  classical
  obtain ⟨s, hs, hn⟩ := Finset.exists_subset_card_eq (quadWord_distinct x hx)
  let banned (u : Fin R) : Fin H := if b u = c then ⟨0,by omega⟩ else ⟨1,by omega⟩
  have hban (u : Fin R) : repairBit (b u) (banned u) ≠ c := by
    cases hbu : b u <;> cases c <;> simp [repairBit, banned, hbu]
  let T (u : Fin R) : Finset (Fin H) := if u ∈ s then Finset.univ.erase (banned u) else Finset.univ
  apply (Finset.card_le_card (t := Fintype.piFinset T) ?_).trans_eq
  · rw [Fintype.card_piFinset, ← Finset.prod_mul_prod_compl s]
    have ht (u : Fin R) (h : u ∈ s) : (T u).card = H-1 := by simp [T, h]
    have ht' (u : Fin R) (h : u ∈ sᶜ) : (T u).card = H := by simp [T, Finset.mem_compl.mp h]
    rw [Finset.prod_congr rfl ht, Finset.prod_congr rfl ht']
    simp [hn, Finset.card_compl]
  · intro e he
    have he' := (Finset.mem_filter.mp he).2
    apply Fintype.mem_piFinset.mpr
    intro u
    by_cases h : u ∈ s
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hs h)
      have hh := he' i
      rw [hi] at hh
      exact (by simpa [T, h] using (fun hz : e u = banned u ↦ hban u (hz ▸ hh)))
    · simp [T,h]

/-- No factor depending on the number of primary row labels occurs here: the
sampling is local to one row. This form is division-free to facilitate use
with purely natural parameter inequalities. -/
theorem goodIntRows_card {J R H : ℕ} (hJ : 3 ≤ J) (hH : 2 ≤ H) (b : Fin R → Bool)
    (hnum : 4 * R^3 * (H-1)^(J/2) ≤ H^(J/2)) :
    H^R ≤ 2 * (goodIntRows (H := H) J b).card := by
  classical
  let G := goodIntRows (H := H) J b
  let T := (quadWords J R).product (Finset.univ : Finset Bool)
  let Bad (z : (Fin J → Fin R) × Bool) : Finset (Fin R → Fin H) :=
    Finset.univ.filter (fun e ↦ ∀ i, repairBit (b (z.1 i)) (e (z.1 i)) = z.2)
  have hsplit : G.card + Gᶜ.card = H^R := by
    have hle : G.card ≤ H^R := by simpa using G.card_le_univ
    rw [Finset.card_compl]
    simp
    omega
  have hcov : Gᶜ ⊆ T.biUnion Bad := by
    intro e he
    have hne := Finset.mem_compl.mp he
    change e ∉ goodIntRows J b at hne
    rw [mem_goodIntRows] at hne
    push Not at hne
    obtain ⟨x,hx,c,hc⟩ := hne
    exact Finset.mem_biUnion.mpr ⟨(x,c),Finset.mem_product.mpr ⟨(mem_quadWords x).mpr hx,Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  have ht : T.card ≤ R^3 * 2 := by
    change ((quadWords J R).product Finset.univ).card ≤ _
    simpa [Finset.card_product] using Nat.mul_le_mul_right 2 (quadWords_card_le (R := R) hJ)
  rcases (quadWords J R).eq_empty_or_nonempty with h0 | ⟨x,hx⟩
  · have hempty : T = ∅ := by simp [T,h0]
    rw [hempty] at hcov
    have : Gᶜ = ∅ := Finset.subset_empty.mp (by simpa using hcov)
    rw [this, Finset.card_empty, Nat.add_zero] at hsplit
    change H^R ≤ 2 * G.card
    omega
  have hJR : J/2 ≤ R := (quadWord_distinct x ((mem_quadWords x).mp hx)).trans (by simpa using (Finset.univ.image x).card_le_univ)
  have bound : Gᶜ.card ≤ R^3 * 2 * ((H-1)^(J/2) * H^(R-J/2)) := calc
    _ ≤ ∑ z ∈ T, (Bad z).card := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ T, ((H-1)^(J/2) * H^(R-J/2)) := Finset.sum_le_sum (by
      intro z hz
      exact single_row_bound hH b z.2 z.1 ((mem_quadWords z.1).mp (Finset.mem_product.mp hz).1))
    _ ≤ _ := by simpa using Nat.mul_le_mul_right ((H-1)^(J/2) * H^(R-J/2)) ht
  have hpow := Nat.mul_le_mul_right (H^(R-J/2)) hnum
  rw [← pow_add, Nat.add_sub_of_le hJR] at hpow
  have hsmall : 2 * Gᶜ.card ≤ H^R := (Nat.mul_le_mul_left 2 bound).trans (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,show 4=2*2 by decide] using hpow)
  change H^R ≤ 2 * G.card
  omega

end Erdos138.Quantized
