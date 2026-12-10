import FormalConjecturesUtil

/-!
# Primitive-height gcd transfer

The prime-power components larger than the bound for the offsets of a coprime
arithmetic progression are private to individual offsets.  A finite pigeonhole
argument then bounds the step of a progression with small prime support.

Applied separately to a witness for each prime dividing the gcd of a retained
subset, this gives a uniform bound for the original primitive height.
-/

namespace Erdos126Aux

open scoped BigOperators

/-- Bound a positive integer by bounding each of its full prime-power components. -/
private theorem transfer_factorization_bound {n K : ℕ} {T : Finset ℕ}
    (hn : n ≠ 0) (hK : 0 < K) (hsupport : n.primeFactors ⊆ T)
    (hpart : ∀ q ∈ n.primeFactors, q ^ n.factorization q ≤ K) :
    n ≤ K ^ T.card := by
  calc
    n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
      Nat.prod_primeFactors_pow_factorization hn
    _ ≤ K ^ n.primeFactors.card :=
      Finset.prod_le_pow_card _ _ _ hpart
    _ ≤ K ^ T.card := Nat.pow_le_pow_right hK (Finset.card_le_card hsupport)

/-- A common divisor coprime to the step must divide the difference of offsets. -/
private theorem transfer_offsets_eq {c M x y k H : ℕ}
    (hx : x ≤ H) (hy : y ≤ H) (hk : H < k) (hcop : Nat.Coprime k M)
    (hdx : k ∣ c + M * x) (hdy : k ∣ c + M * y) : x = y := by
  have hxy : k ∣ x - y := hcop.dvd_of_dvd_mul_left (by
    simpa only [Nat.add_sub_add_left, ← Nat.mul_sub] using Nat.dvd_sub hdx hdy)
  have hyx : k ∣ y - x := hcop.dvd_of_dvd_mul_left (by
    simpa only [Nat.add_sub_add_left, ← Nat.mul_sub] using Nat.dvd_sub hdy hdx)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hyx
    have hsub := Nat.sub_le y x
    omega
  · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hxy
    have hsub := Nat.sub_le x y
    omega

/-- A prime-power component exceeding the offset bound occurs at at most one offset. -/
private theorem transfer_large_part_unique {c M x y q H : ℕ}
    (hcop : Nat.Coprime c M) (hx : x ≤ H) (hy : y ≤ H)
    (hqx : H < q ^ (c + M * x).factorization q)
    (hqy : H < q ^ (c + M * y).factorization q) : x = y := by
  let e := min ((c + M * x).factorization q) ((c + M * y).factorization q)
  have hdx : q ^ e ∣ c + M * x :=
    (pow_dvd_pow q (min_le_left _ _)).trans (Nat.ordProj_dvd _ _)
  have hdy : q ^ e ∣ c + M * y :=
    (pow_dvd_pow q (min_le_right _ _)).trans (Nat.ordProj_dvd _ _)
  have hlarge : H < q ^ e := by
    rcases le_total ((c + M * x).factorization q)
        ((c + M * y).factorization q) with h | h
    · simpa only [e, min_eq_left h] using hqx
    · simpa only [e, min_eq_right h] using hqy
  have hcopx : Nat.Coprime (c + M * x) M := by
    simpa only [Nat.coprime_add_mul_left_left] using hcop
  exact transfer_offsets_eq hx hy hlarge (Nat.Coprime.of_dvd_left hdx hcopx) hdx hdy

/-- In a coprime progression with more offsets than support primes, some value
has every full prime-power component bounded by the offset bound.  The support
set need not itself consist only of primes. -/
theorem exists_bounded_prime_power_in_progression {X T : Finset ℕ} {c M H : ℕ}
    (hcop : Nat.Coprime c M) (hbound : ∀ x ∈ X, x ≤ H)
    (hcard : T.card < X.card) :
    ∃ x ∈ X, ∀ q ∈ T, q ^ (c + M * x).factorization q ≤ H := by
  classical
  by_contra! hbad
  have hbad' : ∀ x : X, ∃ q ∈ T, H < q ^ (c + M * (x : ℕ)).factorization q :=
    fun x => hbad x x.property
  choose f hfT hfbig using hbad'
  have hinj : Function.Injective (fun x : X => (⟨f x, hfT x⟩ : T)) := by
    intro x y hxy
    apply Subtype.ext
    have heq : f x = f y := congrArg Subtype.val hxy
    apply transfer_large_part_unique hcop (hbound x x.property) (hbound y y.property)
      (hfbig x)
    simpa only [heq] using hfbig y
  exact (not_le_of_gt hcard) (Finset.card_le_card_of_injective hinj)

/-- A positive coprime progression with more positive offsets than support
primes has step strictly less than the offset bound to the support cardinality.
No upper bound on the sizes of the primes is used. -/
theorem supported_progression_step_lt {X T : Finset ℕ} {c M H : ℕ}
    (hc : 0 < c) (hcop : Nat.Coprime c M)
    (hpositive : ∀ x ∈ X, 0 < x) (hbound : ∀ x ∈ X, x ≤ H)
    (hsupport : ∀ x ∈ X, (c + M * x).primeFactors ⊆ T)
    (hcard : T.card < X.card) : M < H ^ T.card := by
  obtain ⟨x, hx, hparts⟩ :=
    exists_bounded_prime_power_in_progression hcop hbound hcard
  have hH : 0 < H := lt_of_lt_of_le (hpositive x hx) (hbound x hx)
  have hu : c + M * x ≠ 0 := by omega
  have hle : c + M * x ≤ H ^ T.card :=
    transfer_factorization_bound hu hH (hsupport x hx)
      (fun q hq => hparts q (hsupport x hx hq))
  have hMx : M ≤ M * x := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left M (hpositive x hx)
  omega

/-- Uniform primitive-height transfer, with the sharper exponent
`|S| * (|S| - 1) + 1`.  The maximum is specified by membership and an upper-bound
hypothesis, so no choice of a proof of nonemptiness is needed.  Extra elements
of `S` need not be prime. -/
theorem primitive_height_gcd_transfer_sharp {A B S : Finset ℕ} {H : ℕ}
    (hpositive : ∀ a ∈ A, 0 < a)
    (hsupport : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S)
    (hprimitive : A.gcd id = 1)
    (hB : B ⊆ A) (hH : H ∈ B) (hmax : ∀ a ∈ A, a ≤ H)
    (hcardS : 2 ≤ S.card) (hcardB : S.card ≤ B.card) :
    H ≤ (H / B.gcd id) ^ (S.card * (S.card - 1) + 1) := by
  classical
  let G := B.gcd id
  let h := H / G
  have hHpos : 0 < H := hpositive H (hB hH)
  have hGdvd : ∀ b ∈ B, G ∣ b := fun b hb => Finset.gcd_dvd hb
  have hGpos : 0 < G := Nat.pos_of_dvd_of_pos (hGdvd H hH) hHpos
  have hhpos : 0 < h := Nat.div_pos (Nat.le_of_dvd hHpos (hGdvd H hH)) hGpos
  have hGsupport : G.primeFactors ⊆ S := by
    obtain ⟨b, hb, b', hb', hne⟩ := Finset.one_lt_card.mp (show 1 < B.card by omega)
    have hdiv : G ∣ b + b' := dvd_add (hGdvd b hb) (hGdvd b' hb')
    have hsum : b + b' ≠ 0 := by have := hpositive b (hB hb); omega
    exact (Nat.primeFactors_mono hdiv hsum).trans
      (hsupport b (hB hb) b' (hB hb') hne)
  have hpart : ∀ p ∈ G.primeFactors, p ^ G.factorization p ≤ h ^ (S.card - 1) := by
    intro p hpG
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpG
    have hpd : p ∣ G := Nat.dvd_of_mem_primeFactors hpG
    have hpS : p ∈ S := hGsupport hpG
    have hwitness : ∃ a ∈ A, ¬p ∣ a := by
      by_contra! hall
      have hd : p ∣ A.gcd id := Finset.dvd_gcd hall
      rw [hprimitive] at hd
      exact hp.not_dvd_one hd
    obtain ⟨a, ha, hpa⟩ := hwitness
    have haB : a ∉ B := fun haB => hpa (hpd.trans (hGdvd a haB))
    let g := Nat.gcd a G
    let c := a / g
    let M := G / g
    let X := B.image (fun b => b / G)
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left G (hpositive a ha)
    have hgda : g ∣ a := Nat.gcd_dvd_left a G
    have hgdG : g ∣ G := Nat.gcd_dvd_right a G
    have hcpos : 0 < c := Nat.div_pos (Nat.le_of_dvd (hpositive a ha) hgda) hgpos
    have hMpos : 0 < M := Nat.div_pos (Nat.le_of_dvd hGpos hgdG) hgpos
    have hcop : Nat.Coprime c M := Nat.coprime_div_gcd_div_gcd hgpos
    have hgc : g * c = a := Nat.mul_div_cancel' hgda
    have hgM : g * M = G := Nat.mul_div_cancel' hgdG
    have hpg : ¬p ∣ g := fun hd => hpa (hd.trans hgda)
    have hcopg : Nat.Coprime p g := hp.coprime_iff_not_dvd.mpr hpg
    have hpM : p ∣ M := hcopg.dvd_of_dvd_mul_left (hgM.symm ▸ hpd)
    have hpartM : p ^ G.factorization p ∣ M :=
      (hcopg.pow_left _).dvd_of_dvd_mul_left (hgM.symm ▸ Nat.ordProj_dvd G p)
    have hXcard : X.card = B.card := by
      apply Finset.card_image_of_injOn
      intro b hb b' hb' heq
      calc
        b = G * (b / G) := (Nat.mul_div_cancel' (hGdvd b hb)).symm
        _ = G * (b' / G) := congrArg (fun x => G * x) heq
        _ = b' := Nat.mul_div_cancel' (hGdvd b' hb')
    have hXpos : ∀ x ∈ X, 0 < x := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      exact Nat.div_pos (Nat.le_of_dvd (hpositive b (hB hb)) (hGdvd b hb)) hGpos
    have hXbound : ∀ x ∈ X, x ≤ h := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      exact Nat.div_le_div_right (hmax b (hB hb))
    have hXsupport : ∀ x ∈ X, (c + M * x).primeFactors ⊆ S.erase p := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      have hab : a ≠ b := by rintro rfl; exact haB hb
      have hsum : g * (c + M * (b / G)) = a + b := by
        calc
          g * (c + M * (b / G)) = g * c + (g * M) * (b / G) := by ring
          _ = a + G * (b / G) := by rw [hgc, hgM]
          _ = a + b := by rw [Nat.mul_div_cancel' (hGdvd b hb)]
      have hdiv : c + M * (b / G) ∣ a + b := by
        rw [← hsum]
        exact dvd_mul_left _ _
      have hsumpos : a + b ≠ 0 := by have := hpositive a ha; omega
      have hs : (c + M * (b / G)).primeFactors ⊆ S :=
        (Nat.primeFactors_mono hdiv hsumpos).trans (hsupport a ha b (hB hb) hab)
      intro q hq
      apply Finset.mem_erase.mpr
      refine ⟨?_, hs hq⟩
      intro hqp
      subst q
      have hpu : p ∣ c + M * (b / G) := Nat.dvd_of_mem_primeFactors hq
      have hpc : p ∣ c :=
        (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpM (b / G))).mpr hpu
      have hpgcd : p ∣ Nat.gcd c M := Nat.dvd_gcd hpc hpM
      rw [hcop.gcd_eq_one] at hpgcd
      exact hp.not_dvd_one hpgcd
    have hcard : (S.erase p).card < X.card := by
      rw [Finset.card_erase_of_mem hpS, hXcard]
      omega
    have hstep : M ≤ h ^ (S.card - 1) := by
      have hlt := supported_progression_step_lt hcpos hcop hXpos hXbound hXsupport hcard
      simpa only [Finset.card_erase_of_mem hpS] using hlt.le
    exact (Nat.le_of_dvd hMpos hpartM).trans hstep
  have hGbound : G ≤ (h ^ (S.card - 1)) ^ S.card :=
    transfer_factorization_bound hGpos.ne' (pow_pos hhpos _) hGsupport hpart
  change H ≤ h ^ (S.card * (S.card - 1) + 1)
  calc
    H = G * h := (Nat.mul_div_cancel' (hGdvd H hH)).symm
    _ ≤ (h ^ (S.card - 1)) ^ S.card * h := Nat.mul_le_mul_right h hGbound
    _ = h ^ (S.card * (S.card - 1) + 1) := by
      rw [← pow_mul, Nat.mul_comm (S.card - 1) S.card, pow_succ]

/-- Uniform primitive-height gcd transfer with the square exponent `|S|²`.
In particular this applies when every member of `S` is prime. -/
theorem primitive_height_gcd_transfer {A B S : Finset ℕ} {H : ℕ}
    (hpositive : ∀ a ∈ A, 0 < a)
    (hsupport : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S)
    (hprimitive : A.gcd id = 1)
    (hB : B ⊆ A) (hH : H ∈ B) (hmax : ∀ a ∈ A, a ≤ H)
    (hcardS : 2 ≤ S.card) (hcardB : S.card ≤ B.card) :
    H ≤ (H / B.gcd id) ^ (S.card ^ 2) := by
  have hsharp := primitive_height_gcd_transfer_sharp hpositive hsupport hprimitive
    hB hH hmax hcardS hcardB
  have hHpos : 0 < H := hpositive H (hB hH)
  have hd : B.gcd id ∣ H := Finset.gcd_dvd hH
  have hhpos : 0 < H / B.gcd id :=
    Nat.div_pos (Nat.le_of_dvd hHpos hd) (Nat.pos_of_dvd_of_pos hd hHpos)
  have hexp : S.card * (S.card - 1) + 1 ≤ S.card ^ 2 := by
    have hsub : S.card - 1 + 1 = S.card := Nat.sub_add_cancel (by omega)
    nlinarith
  exact hsharp.trans (Nat.pow_le_pow_right hhpos hexp)

end Erdos126Aux
