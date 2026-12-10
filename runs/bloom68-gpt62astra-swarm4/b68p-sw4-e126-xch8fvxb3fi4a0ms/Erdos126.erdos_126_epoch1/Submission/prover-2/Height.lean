import FormalConjecturesUtil

/-! # Reduced heights of pairs and a cardinality bound using their diameter -/

namespace Erdos126

/-- The sum of the reduced numerator and denominator of the ratio of two positive integers. -/
def ht (a b : ℕ) : ℕ := (a+b)/(a.gcd b)

theorem ht_comm (a b : ℕ) : ht a b = ht b a := by simp [ht, Nat.gcd_comm, Nat.add_comm]

theorem ht_mul_gcd (a b : ℕ) : ht a b * a.gcd b = a+b := by
  exact Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))

theorem ht_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) : ht a c ≤ ht a b * ht b c := by
  let L := (a.gcd b) * (b.gcd c)
  have h : L ∣ (b*a).gcd (b*c) := by
    apply Nat.dvd_gcd
    · rw [Nat.mul_comm b a]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)
  rw [Nat.gcd_mul_left] at h
  have hL := Nat.le_of_dvd (Nat.mul_pos hb (Nat.gcd_pos_of_pos_left _ ha)) h
  apply Nat.le_of_mul_le_mul_right (c := L) _ (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha) (Nat.gcd_pos_of_pos_left _ hb))
  calc ht a c * L ≤ ht a c * (b * a.gcd c) := Nat.mul_le_mul_left _ hL
       _ = b * (ht a c * a.gcd c) := by ring
       _ = b * (a+c) := by rw [ht_mul_gcd]
       _ ≤ (a+b) * (b+c) := by nlinarith
       _ = (ht a b * a.gcd b) * (ht b c * b.gcd c) := by rw [ht_mul_gcd,ht_mul_gcd]
       _ = ht a b * ht b c * L := by dsimp [L]; ring

/-- All the ratios to a fixed positive integer are distinct, so bounding their reduced heights
bounds the number of ratios. -/
theorem card_le_of_ht_le {A : Finset ℕ} {x D : ℕ} (hx : 0 < x)
    (hD : ∀ y ∈ A, ht x y ≤ D) : A.card ≤ (D+1)^2 := by
  let g := fun y : ℕ => x.gcd y
  let f := fun y : ℕ => (x / g y, y / g y)
  have h := Finset.card_le_card_of_injOn (s := A)
    (t := (Finset.range (D+1)) ×ˢ (Finset.range (D+1))) f (hf := ?_) (f_inj := ?_)
  · simpa [pow_two] using h
  · intro y hy
    have hh := hD y hy
    rw [ht, Nat.add_div_of_dvd_right (Nat.gcd_dvd_left x y)] at hh
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans hh)),
           Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans hh))⟩
  · intro y hy z hz heq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (show (x/g y, y/g y) = (x/g z, z/g z) from heq)
    have hpos : 0 < x / g z := Nat.div_pos (Nat.gcd_le_left _ hx) (Nat.gcd_pos_of_pos_left _ hx)
    have hgy : x / g y * g y = x := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
    have hgz : x / g z * g z = x := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
    rw [h₁] at hgy
    have he := Nat.eq_of_mul_eq_mul_left hpos (hgy.trans hgz.symm)
    calc y = y / g y * g y := (Nat.div_mul_cancel (Nat.gcd_dvd_right ..)).symm
         _ = z / g z * g z := by rw [h₂,he]
         _ = z := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)

/-- It suffices to bound the number of points far from each possible endpoint of a diameter. -/
theorem card_le_of_far (A : Finset ℕ) (hpos : ∀ x ∈ A, 0 < x) (K : ℕ)
    (hf : ∀ D : ℕ, (∀ x ∈ A, ∀ y ∈ A, ht x y ≤ D) → 16 < D → ∀ x ∈ A,
      (A.filter (fun y => D ≤ ht x y * ht x y)).card ≤ K) : A.card ≤ 289 + 2*K := by
  classical
  by_cases hA : A.Nonempty
  · obtain ⟨u,hu⟩ := hA
    obtain ⟨⟨a,b⟩, hab, hmx⟩ := (A ×ˢ A).exists_max_image (fun q => ht q.1 q.2)
      ⟨(u,u), Finset.mem_product.mpr ⟨hu, hu⟩⟩
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    let D := ht a b
    have hbdd : ∀ x ∈ A, ∀ y ∈ A, ht x y ≤ D := fun x hx y hy =>
      hmx (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
    by_cases hD : 16 < D
    · let far := fun x => A.filter (fun y => D ≤ ht x y * ht x y)
      have sub : A ⊆ far a ∪ far b := by
        intro y hy
        have htri := ht_triangle (a := a) (b := y) (c := b) (hpos _ ha) (hpos _ hy)
        rw [ht_comm y b] at htri
        apply Finset.mem_union.mpr
        rcases le_total (ht a y) (ht b y) with hle | hle
        · exact Or.inr (Finset.mem_filter.mpr ⟨hy, htri.trans (Nat.mul_le_mul_right _ hle)⟩)
        · exact Or.inl (Finset.mem_filter.mpr ⟨hy, htri.trans (Nat.mul_le_mul_left _ hle)⟩)
      have hfa : (far a).card ≤ K := hf D hbdd hD a ha
      have hfb : (far b).card ≤ K := hf D hbdd hD b hb
      have hc := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      omega
    · have h := card_le_of_ht_le (x := u) (D := 16) (hpos _ hu) (fun y hy => by
        have := hbdd u hu y hy; omega)
      omega
  · simp_all

end Erdos126
