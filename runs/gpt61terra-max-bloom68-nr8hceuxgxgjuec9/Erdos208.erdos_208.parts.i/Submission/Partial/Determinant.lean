import FormalConjecturesUtil

/-! Elementary three-point machinery for square divisors in short intervals.

No assertion in this file depends on either theorem of `Submission.Spec`.
-/

namespace Independent208Determinant

/-- An exact, denominator-free three-point determinant identity. -/
theorem three_point_identity {R : Type*} [CommSemiring R]
    (a u v X r₁ r₂ r₃ k₁ k₂ k₃ : R)
    (ha : a^2*k₁ = X+r₁)
    (hb : (a+u)^2*k₂ = X+r₂)
    (hc : (a+u+v)^2*k₃ = X+r₃) :
    let b := a+u
    let c := a+u+v
    let P := a^2*b^2*c^2
    P*(v*k₁+u*k₃)+(u+v)*r₂*a^2*c^2 =
      P*((u+v)*k₂)+X*u*v*(u+v)*(a*b+a*c+b*c)
        + v*r₁*b^2*c^2 + u*r₃*a^2*b^2 := by
  dsimp only
  calc
    _ = v*(a^2*k₁)*(a+u)^2*(a+u+v)^2
        + u*((a+u+v)^2*k₃)*a^2*(a+u)^2
        + (u+v)*r₂*a^2*(a+u+v)^2 := by ring
    _ = v*(X+r₁)*(a+u)^2*(a+u+v)^2
        + u*(X+r₃)*a^2*(a+u)^2
        + (u+v)*r₂*a^2*(a+u+v)^2 := by rw [ha, hc]
    _ = (u+v)*(X+r₂)*a^2*(a+u+v)^2
        + X*u*v*(u+v)*(a*(a+u)+a*(a+u+v)+(a+u)*(a+u+v))
        + v*r₁*(a+u)^2*(a+u+v)^2 + u*r₃*a^2*(a+u)^2 := by ring
    _ = _ := by rw [← hb]; ring

/-- When the three points are collinear, the positive curvature term is paid
for entirely by the middle residual. -/
theorem collinear_error_identity {a u v X r₁ r₂ r₃ k₁ k₂ k₃ : ℕ}
    (ha : a^2*k₁ = X+r₁)
    (hb : (a+u)^2*k₂ = X+r₂)
    (hc : (a+u+v)^2*k₃ = X+r₃)
    (hcol : v*k₁+u*k₃ = (u+v)*k₂) :
    X*u*v*(u+v)*(a*(a+u)+a*(a+u+v)+(a+u)*(a+u+v))
       + v*r₁*(a+u)^2*(a+u+v)^2 + u*r₃*a^2*(a+u)^2 =
      (u+v)*r₂*a^2*(a+u+v)^2 := by
  have h := three_point_identity a u v X r₁ r₂ r₃ k₁ k₂ k₃ ha hb hc
  dsimp only at h
  rw [hcol] at h
  omega

/-- Three collinear square-divisor witnesses in a dyadic range have bounded
successive spacing. The cofactors need not be prime or squarefree. -/
theorem collinear_spacing {D X H a u v k₁ k₂ k₃ : ℕ}
    (hD : 0 < D) (hu : 0 < u) (hv : 0 < v)
    (hDa : D ≤ a) (hcupper : a+u+v ≤ 8*D)
    (ha : X ≤ a^2*k₁)
    (hb : X ≤ (a+u)^2*k₂ ∧ (a+u)^2*k₂ ≤ X+H)
    (hc : X ≤ (a+u+v)^2*k₃)
    (hcol : v*k₁+u*k₃ = (u+v)*k₂) :
    3*X*u*v ≤ 4096*H*D^2 := by
  let b := a+u
  let c := a+u+v
  let r₁ := a^2*k₁-X
  let r₂ := b^2*k₂-X
  let r₃ := c^2*k₃-X
  have ha' : a^2*k₁ = X+r₁ := (Nat.add_sub_of_le ha).symm
  have hb' : (a+u)^2*k₂ = X+r₂ := (Nat.add_sub_of_le hb.1).symm
  have hc' : (a+u+v)^2*k₃ = X+r₃ := (Nat.add_sub_of_le hc).symm
  have hr₂ : r₂ ≤ H := by dsimp [r₂, b]; omega
  have heq := collinear_error_identity ha' hb' hc' hcol
  change X*u*v*(u+v)*(a*b+a*c+b*c) + v*r₁*b^2*c^2 + u*r₃*a^2*b^2 =
      (u+v)*r₂*a^2*c^2 at heq
  have hcurv : X*u*v*(u+v)*(a*b+a*c+b*c) ≤ (u+v)*H*a^2*c^2 := by
    calc
      _ ≤ (u+v)*r₂*a^2*c^2 := by omega
      _ ≤ (u+v)*H*a^2*c^2 := by gcongr
  have hcancel : X*u*v*(a*b+a*c+b*c) ≤ H*a^2*c^2 := by
    apply Nat.le_of_mul_le_mul_left (c := u+v) _ (by omega)
    calc
      _ = X*u*v*(u+v)*(a*b+a*c+b*c) := by ring
      _ ≤ (u+v)*H*a^2*c^2 := hcurv
      _ = (u+v)*(H*a^2*c^2) := by ring
  have hDb : D ≤ b := by dsimp [b]; omega
  have hDc : D ≤ c := by dsimp [c]; omega
  have haUpper : a ≤ 8*D := by omega
  have hcUpper : c ≤ 8*D := hcupper
  have hab := Nat.mul_le_mul hDa hDb
  have hac := Nat.mul_le_mul hDa hDc
  have hbc := Nat.mul_le_mul hDb hDc
  have hpair : 3*D^2 ≤ a*b+a*c+b*c := by nlinarith only [hab, hac, hbc]
  have ha2 : a^2 ≤ (8*D)^2 := Nat.pow_le_pow_left haUpper 2
  have hc2 : c^2 ≤ (8*D)^2 := Nat.pow_le_pow_left hcUpper 2
  have hupp : a^2*c^2 ≤ 4096*D^4 := by
    calc
      _ ≤ (8*D)^2*(8*D)^2 := Nat.mul_le_mul ha2 hc2
      _ = 4096*D^4 := by ring
  have hchain : (3*X*u*v)*D^2 ≤ (4096*H*D^2)*D^2 := by
    calc
      _ = (3*D^2)*(X*u*v) := by ring
      _ ≤ (a*b+a*c+b*c)*(X*u*v) := Nat.mul_le_mul_right _ hpair
      _ = X*u*v*(a*b+a*c+b*c) := by ring
      _ ≤ H*a^2*c^2 := hcancel
      _ ≤ H*(4096*D^4) := by simpa only [mul_assoc] using Nat.mul_le_mul_left H hupp
      _ = (4096*H*D^2)*D^2 := by ring
  exact Nat.le_of_mul_le_mul_right hchain (pow_pos hD 2)

/-- If a short cell is narrow enough that the three-point determinant is
strictly smaller than one, every three witnesses in that cell are collinear. -/
theorem collinear_of_small_determinant {D X H L a u v k₁ k₂ k₃ : ℕ}
    (hD : 0 < D) (hu : 0 < u) (hv : 0 < v)
    (hDa : D ≤ a) (hcupper : a+u+v ≤ 8*D) (hspan : u+v ≤ L)
    (ha : X ≤ a^2*k₁ ∧ a^2*k₁ ≤ X+H)
    (hb : X ≤ (a+u)^2*k₂ ∧ (a+u)^2*k₂ ≤ X+H)
    (hc : X ≤ (a+u+v)^2*k₃ ∧ (a+u+v)^2*k₃ ≤ X+H)
    (hsmall : 192*X*L^3 + 4096*H*L*D^2 < D^4) :
    v*k₁+u*k₃ = (u+v)*k₂ := by
  let b := a+u
  let c := a+u+v
  let r₁ := a^2*k₁-X
  let r₂ := b^2*k₂-X
  let r₃ := c^2*k₃-X
  let P := a^2*b^2*c^2
  have ha' : a^2*k₁ = X+r₁ := (Nat.add_sub_of_le ha.1).symm
  have hb' : (a+u)^2*k₂ = X+r₂ := (Nat.add_sub_of_le hb.1).symm
  have hc' : (a+u+v)^2*k₃ = X+r₃ := (Nat.add_sub_of_le hc.1).symm
  have hr₁ : r₁ ≤ H := by dsimp [r₁]; omega
  have hr₂ : r₂ ≤ H := by dsimp [r₂, b]; omega
  have hr₃ : r₃ ≤ H := by dsimp [r₃, c]; omega
  have hDb : D ≤ b := by dsimp [b]; omega
  have hDc : D ≤ c := by dsimp [c]; omega
  have hA : a ≤ 8*D := by omega
  have hB : b ≤ 8*D := by dsimp [b]; omega
  have hC : c ≤ 8*D := hcupper
  have hpair : a*b+a*c+b*c ≤ 192*D^2 := by
    have h₁ := Nat.mul_le_mul hA hB
    have h₂ := Nat.mul_le_mul hA hC
    have h₃ := Nat.mul_le_mul hB hC
    nlinarith only [h₁, h₂, h₃]
  have ha2 : a^2 ≤ (8*D)^2 := Nat.pow_le_pow_left hA 2
  have hb2 : b^2 ≤ (8*D)^2 := Nat.pow_le_pow_left hB 2
  have hc2 : c^2 ≤ (8*D)^2 := Nat.pow_le_pow_left hC 2
  have hac : a^2*c^2 ≤ 4096*D^4 := by
    calc
      _ ≤ (8*D)^2*(8*D)^2 := Nat.mul_le_mul ha2 hc2
      _ = 4096*D^4 := by ring
  have hbc : b^2*c^2 ≤ 4096*D^4 := by
    calc
      _ ≤ (8*D)^2*(8*D)^2 := Nat.mul_le_mul hb2 hc2
      _ = 4096*D^4 := by ring
  have hab : a^2*b^2 ≤ 4096*D^4 := by
    calc
      _ ≤ (8*D)^2*(8*D)^2 := Nat.mul_le_mul ha2 hb2
      _ = 4096*D^4 := by ring
  have hP : D^6 ≤ P := by
    dsimp [P]
    calc
      D^6 = D^2*D^2*D^2 := by ring
      _ ≤ a^2*b^2*c^2 := by gcongr
  have huL : u ≤ L := by omega
  have hvL : v ≤ L := by omega
  have huv : u*v*(u+v) ≤ L^3 := by
    calc
      _ ≤ L*L*L := Nat.mul_le_mul (Nat.mul_le_mul huL hvL) hspan
      _ = L^3 := by ring
  have hcurv : X*u*v*(u+v)*(a*b+a*c+b*c) ≤ 192*X*L^3*D^2 := by
    calc
      _ = X*(u*v*(u+v))*(a*b+a*c+b*c) := by ring
      _ ≤ X*L^3*(192*D^2) := by gcongr
      _ = 192*X*L^3*D^2 := by ring
  have herr : v*r₁*b^2*c^2 + u*r₃*a^2*b^2 ≤ 4096*H*L*D^4 := by
    have h₁ : v*r₁*b^2*c^2 ≤ v*H*(4096*D^4) := by
      calc
        _ = v*r₁*(b^2*c^2) := by ring
        _ ≤ v*H*(4096*D^4) := by gcongr
    have h₂ : u*r₃*a^2*b^2 ≤ u*H*(4096*D^4) := by
      calc
        _ = u*r₃*(a^2*b^2) := by ring
        _ ≤ u*H*(4096*D^4) := by gcongr
    calc
      _ ≤ v*H*(4096*D^4)+u*H*(4096*D^4) := Nat.add_le_add h₁ h₂
      _ = (u+v)*H*(4096*D^4) := by ring
      _ ≤ L*H*(4096*D^4) := by gcongr
      _ = 4096*H*L*D^4 := by ring
  have hDpos : 0 < D^2 := pow_pos hD 2
  have hmajor : (192*X*L^3+4096*H*L*D^2)*D^2 < D^6 := by
    calc
      _ < D^4*D^2 := Nat.mul_lt_mul_of_pos_right hsmall hDpos
      _ = D^6 := by ring
  have hminor : 4096*H*L*D^4 < P := by
    calc
      _ ≤ (192*X*L^3+4096*H*L*D^2)*D^2 := by
        have : 4096*H*L*D^2 ≤ 192*X*L^3+4096*H*L*D^2 := by omega
        calc
          _ = (4096*H*L*D^2)*D^2 := by ring
          _ ≤ _ := Nat.mul_le_mul_right (D^2) this
      _ < D^6 := hmajor
      _ ≤ P := hP
  have hmid : (u+v)*r₂*a^2*c^2 < P := by
    calc
      _ = (u+v)*r₂*(a^2*c^2) := by ring
      _ ≤ L*H*(4096*D^4) := by gcongr
      _ = 4096*H*L*D^4 := by ring
      _ < P := hminor
  have hout : X*u*v*(u+v)*(a*b+a*c+b*c) +
      v*r₁*b^2*c^2 + u*r₃*a^2*b^2 < P := by
    calc
      _ ≤ 192*X*L^3*D^2 + 4096*H*L*D^4 := by omega
      _ = (192*X*L^3+4096*H*L*D^2)*D^2 := by ring
      _ < D^6 := hmajor
      _ ≤ P := hP
  have hid := three_point_identity a u v X r₁ r₂ r₃ k₁ k₂ k₃ ha' hb' hc'
  change P*(v*k₁+u*k₃)+(u+v)*r₂*a^2*c^2 =
    P*((u+v)*k₂)+X*u*v*(u+v)*(a*b+a*c+b*c)
       + v*r₁*b^2*c^2 + u*r₃*a^2*b^2 at hid
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hlt
  · have hm := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hlt)
    have he : P*(v*k₁+u*k₃+1) = P*(v*k₁+u*k₃)+P := by ring
    rw [he] at hm
    omega
  · have hm := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hlt)
    have he : P*((u+v)*k₂+1) = P*((u+v)*k₂)+P := by ring
    rw [he] at hm
    omega

/-- A strictly increasing finite enumeration increases at least one at each
step. -/
lemma orderEmb_gap {n : ℕ} (f : Fin n ↪o ℕ) (i k : ℕ) (hik : i+k < n) :
    f ⟨i, by omega⟩ + k ≤ f ⟨i+k, hik⟩ := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hk : i+k < n := by omega
    have hprev := ih i hk
    have hnext : f ⟨i+k, hk⟩ < f ⟨i+(k+1), hik⟩ := by
      apply f.strictMono
      simp
    omega

/-- A sufficiently large finite set of natural numbers contains three
points with two prescribed separations. -/
lemma three_separated (S : Finset ℕ) (r : ℕ) (hcard : 2*r+1 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a+r ≤ b ∧ b+r ≤ c := by
  let f := S.orderEmbOfCardLe hcard
  have h₀ : 0 < 2*r+1 := by omega
  have h₁ : r < 2*r+1 := by omega
  have h₂ : r+r < 2*r+1 := by omega
  let a := f ⟨0, h₀⟩
  let b := f ⟨r, h₁⟩
  let c := f ⟨r+r, h₂⟩
  have ha : a ∈ S := S.orderEmbOfCardLe_mem hcard _
  have hb : b ∈ S := S.orderEmbOfCardLe_mem hcard _
  have hc : c ∈ S := S.orderEmbOfCardLe_mem hcard _
  have hab := orderEmb_gap f 0 r (by omega)
  have hbc := orderEmb_gap f r r (by omega)
  exact ⟨a, ha, b, hb, c, hc, by simpa [a, b] using hab, by simpa [b, c] using hbc⟩

/-- A determinant cell contains only boundedly many square-divisor roots,
uniformly in the length of the cell. -/
theorem card_witness_cell_le (S : Finset ℕ) {D X H L T : ℕ}
    (hD : 0 < D) (hX : 0 < X) (hT : 0 < T)
    (hscale : H*D^2 ≤ T^2*X)
    (hsmall : 192*X*L^3 + 4096*H*L*D^2 < D^4)
    (hroot : ∀ d ∈ S, D ≤ d ∧ d ≤ 8*D ∧
      ∃ k : ℕ, X ≤ d^2*k ∧ d^2*k ≤ X+H)
    (hspan : ∀ a ∈ S, ∀ c ∈ S, a ≤ c → c-a ≤ L) :
    S.card ≤ 128*T := by
  by_contra hn
  have hcard : 2*(64*T)+1 ≤ S.card := by omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc⟩ := three_separated S (64*T) hcard
  obtain ⟨hDa, haD, k₁, hk₁⟩ := hroot a ha
  obtain ⟨hDb, hbD, k₂, hk₂⟩ := hroot b hb
  obtain ⟨hDc, hcD, k₃, hk₃⟩ := hroot c hc
  let u := b-a
  let v := c-b
  have hsep : 0 < 64*T := by positivity
  have hu : 0 < u := by dsimp [u]; omega
  have hv : 0 < v := by dsimp [v]; omega
  have heqb : a+u = b := by dsimp [u]; omega
  have heqc : a+u+v = c := by dsimp [v]; omega
  have hspan' : u+v ≤ L := by
    have hh := hspan a ha c hc (by omega)
    dsimp [u, v]
    omega
  have hcol : v*k₁+u*k₃ = (u+v)*k₂ := by
    apply collinear_of_small_determinant hD hu hv hDa
      (by simpa only [heqc] using hcD) hspan' hk₁
      (by simpa only [heqb] using hk₂) (by simpa only [heqc] using hk₃) hsmall
  have hsp := collinear_spacing hD hu hv hDa (by simpa only [heqc] using hcD)
    hk₁.1 (by simpa only [heqb] using hk₂) (by simpa only [heqc] using hk₃.1) hcol
  have hu' : 64*T ≤ u := by dsimp [u]; omega
  have hv' : 64*T ≤ v := by dsimp [v]; omega
  have huv : 4096*T^2 ≤ u*v := by
    calc
      _ = (64*T)*(64*T) := by ring
      _ ≤ u*v := Nat.mul_le_mul hu' hv'
  have hlow : 3*X*(4096*T^2) ≤ 3*X*u*v := by
    simpa only [mul_assoc] using Nat.mul_le_mul_left (3*X) huv
  have hupp : 4096*H*D^2 ≤ 4096*T^2*X := by
    have hh := Nat.mul_le_mul_left 4096 hscale
    nlinarith only [hh]
  have hpos : 0 < 4096*T^2*X := by positivity
  nlinarith only [hlow, hsp, hupp, hpos]

/-- Roots in a multiplicative block which witness a square-divisible integer
in the given interval. No primality is assumed. -/
noncomputable def witnessRoots (X H D : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc D (8*D)).filter
    (fun d => ∃ k : ℕ, X ≤ d^2*k ∧ d^2*k ≤ X+H)

/-- Cover a multiplicative block by small determinant cells. -/
theorem card_witnessRoots_le {D X H L T : ℕ}
    (hD : 0 < D) (hX : 0 < X) (hT : 0 < T) (hL : 0 < L) (hLD : L ≤ D)
    (hscale : H*D^2 ≤ T^2*X)
    (hsmall : 192*X*L^3 + 4096*H*L*D^2 < D^4) :
    L*(witnessRoots X H D).card ≤ 1152*T*D := by
  classical
  let S := witnessRoots X H D
  let cell (q : ℕ) := S.filter (fun d => d/L = q)
  have hcover : S ⊆ (Finset.range (8*D/L+1)).biUnion cell := by
    intro d hd
    have hd' : d ∈ (Finset.Ioc D (8*D)).filter
        (fun d => ∃ k : ℕ, X ≤ d^2*k ∧ d^2*k ≤ X+H) := by
      simpa only [S, witnessRoots] using hd
    have hdb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd').1).2
    have hq : d/L ≤ (8*D)/L := Nat.div_le_div_right hdb
    apply Finset.mem_biUnion.mpr
    exact ⟨d/L, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hd, rfl⟩⟩
  have hcell (q : ℕ) : (cell q).card ≤ 128*T := by
    apply card_witness_cell_le (cell q) hD hX hT hscale hsmall
    · intro d hd
      have hdS : d ∈ S := (Finset.mem_filter.mp hd).1
      have hd' : d ∈ (Finset.Ioc D (8*D)).filter
          (fun d => ∃ k : ℕ, X ≤ d^2*k ∧ d^2*k ≤ X+H) := by
        simpa only [S, witnessRoots] using hdS
      obtain ⟨hdI, hdk⟩ := Finset.mem_filter.mp hd'
      obtain ⟨hdlo, hdhi⟩ := Finset.mem_Ioc.mp hdI
      exact ⟨hdlo.le, hdhi, hdk⟩
    · intro a ha c hc hac
      have hqa : a/L = q := (Finset.mem_filter.mp ha).2
      have hqc : c/L = q := (Finset.mem_filter.mp hc).2
      have hmoda : a % L < L := Nat.mod_lt a hL
      have hmodc : c % L < L := Nat.mod_lt c hL
      have heqa : a % L + L*(a/L) = a := Nat.mod_add_div a L
      have heqc : c % L + L*(c/L) = c := Nat.mod_add_div c L
      rw [hqa] at heqa
      rw [hqc] at heqc
      omega
  have hc : S.card ≤ (8*D/L+1)*(128*T) := by
    calc
      _ ≤ ∑ q ∈ Finset.range (8*D/L+1), (cell q).card :=
        (Finset.card_le_card hcover).trans (Finset.card_biUnion_le)
      _ ≤ ∑ _q ∈ Finset.range (8*D/L+1), 128*T :=
        Finset.sum_le_sum (fun q _ => hcell q)
      _ = _ := by simp
  have hdiv : (8*D/L)*L ≤ 8*D := Nat.div_mul_le_self _ _
  have hgrid : (8*D/L+1)*L ≤ 9*D := by nlinarith only [hdiv, hLD]
  calc
    L*S.card ≤ L*((8*D/L+1)*(128*T)) := Nat.mul_le_mul_left L hc
    _ = (128*T)*((8*D/L+1)*L) := by ring
    _ ≤ (128*T)*(9*D) := Nat.mul_le_mul_left _ hgrid
    _ = 1152*T*D := by ring





end Independent208Determinant
