import Submission.GeomData16
/-! Exact checks of exposures, neighbors, and congruences of edge coefficient vectors. -/
namespace E97Cert.G16
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Integer conditions for one of the 168 sites. A,B,T,W is twice a symmetry
of the quadratic form `x²+3y²` on a chosen edge. -/
structure SiteOK (i : S) : Prop where
  normX : isum (fun j => |Xz i j|) 56 ≤ 4
  normY : isum (fun j => |Yz i j|) 56 ≤ 4
  sumX : isum (fun j => Xz i j * Cz j) 56 = CX i
  sumY : isum (fun j => Yz i j * Cz j) 56 = CY i
  gap : ∀ j : S, i ≠ j → 8*2^26*(|NX i|+|NY i|) < NX i*(CX i-CX j)+NY i*(CY i-CY j)
  inj : ∀ k k' : K, E i k = E i k' → k = k'
  sym : ∀ k : K, (A i k)^2+3*(T i k)^2=4 ∧ (B i k)^2+3*(W i k)^2=12 ∧ A i k*B i k+3*T i k*W i k=0
  coeff : ∀ k : K, ∀ j : n,
    2*(X i j-X (E i k) j) = A i k*H (RI i k) j + B i k*L (RI i k) j ∧
    2*(Y i j-Y (E i k) j) = T i k*H (RI i k) j + W i k*L (RI i k) j

def checks (i : S) : Prop :=
  (isum (fun j => |Xz i j|) 56 ≤ 4) ∧
  (isum (fun j => |Yz i j|) 56 ≤ 4) ∧
  (isum (fun j => Xz i j * Cz j) 56 = CX i) ∧
  (isum (fun j => Yz i j * Cz j) 56 = CY i) ∧
  (∀ j : S, i ≠ j → 8*2^26*(|NX i|+|NY i|) < NX i*(CX i-CX j)+NY i*(CY i-CY j)) ∧
  (∀ k k' : K, E i k = E i k' → k = k') ∧
  (∀ k : K, (A i k)^2+3*(T i k)^2=4 ∧ (B i k)^2+3*(W i k)^2=12 ∧ A i k*B i k+3*T i k*W i k=0) ∧
  (∀ k : K, ∀ j : n,
    2*(X i j-X (E i k) j) = A i k*H (RI i k) j + B i k*L (RI i k) j ∧
    2*(Y i j-Y (E i k) j) = T i k*H (RI i k) j + W i k*L (RI i k) j)
instance (i : S) : Decidable (checks i) := by unfold checks; infer_instance

private theorem c0 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 0)) := by decide +kernel
private theorem c1 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 4)) := by decide +kernel
private theorem c2 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 8)) := by decide +kernel
private theorem c3 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 12)) := by decide +kernel
private theorem c4 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 16)) := by decide +kernel
private theorem c5 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 20)) := by decide +kernel
private theorem c6 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 24)) := by decide +kernel
private theorem c7 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 28)) := by decide +kernel
private theorem c8 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 32)) := by decide +kernel
private theorem c9 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 36)) := by decide +kernel
private theorem c10 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 40)) := by decide +kernel
private theorem c11 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 44)) := by decide +kernel
private theorem c12 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 48)) := by decide +kernel
private theorem c13 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 52)) := by decide +kernel
private theorem c14 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 56)) := by decide +kernel
private theorem c15 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 60)) := by decide +kernel
private theorem c16 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 64)) := by decide +kernel
private theorem c17 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 68)) := by decide +kernel
private theorem c18 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 72)) := by decide +kernel
private theorem c19 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 76)) := by decide +kernel
private theorem c20 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 80)) := by decide +kernel
private theorem c21 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 84)) := by decide +kernel
private theorem c22 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 88)) := by decide +kernel
private theorem c23 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 92)) := by decide +kernel
private theorem c24 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 96)) := by decide +kernel
private theorem c25 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 100)) := by decide +kernel
private theorem c26 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 104)) := by decide +kernel
private theorem c27 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 108)) := by decide +kernel
private theorem c28 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 112)) := by decide +kernel
private theorem c29 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 116)) := by decide +kernel
private theorem c30 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 120)) := by decide +kernel
private theorem c31 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 124)) := by decide +kernel
private theorem c32 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 128)) := by decide +kernel
private theorem c33 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 132)) := by decide +kernel
private theorem c34 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 136)) := by decide +kernel
private theorem c35 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 140)) := by decide +kernel
private theorem c36 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 144)) := by decide +kernel
private theorem c37 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 148)) := by decide +kernel
private theorem c38 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 152)) := by decide +kernel
private theorem c39 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 156)) := by decide +kernel
private theorem c40 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 160)) := by decide +kernel
private theorem c41 : ∀ k : Fin 4, checks (Fin.ofNat 168 (k.val + 164)) := by decide +kernel

theorem checked (i : S) : SiteOK i := by
  have hi := i.isLt
  let j : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  have hc : checks i := by
    by_cases h0 : i.val / 4 = 0
    · have he : Fin.ofNat 168 (j.val+0) = i := by apply Fin.ext; change (i.val % 4+0) % 168 = i.val; omega
      exact he ▸ c0 j
    by_cases h1 : i.val / 4 = 1
    · have he : Fin.ofNat 168 (j.val+4) = i := by apply Fin.ext; change (i.val % 4+4) % 168 = i.val; omega
      exact he ▸ c1 j
    by_cases h2 : i.val / 4 = 2
    · have he : Fin.ofNat 168 (j.val+8) = i := by apply Fin.ext; change (i.val % 4+8) % 168 = i.val; omega
      exact he ▸ c2 j
    by_cases h3 : i.val / 4 = 3
    · have he : Fin.ofNat 168 (j.val+12) = i := by apply Fin.ext; change (i.val % 4+12) % 168 = i.val; omega
      exact he ▸ c3 j
    by_cases h4 : i.val / 4 = 4
    · have he : Fin.ofNat 168 (j.val+16) = i := by apply Fin.ext; change (i.val % 4+16) % 168 = i.val; omega
      exact he ▸ c4 j
    by_cases h5 : i.val / 4 = 5
    · have he : Fin.ofNat 168 (j.val+20) = i := by apply Fin.ext; change (i.val % 4+20) % 168 = i.val; omega
      exact he ▸ c5 j
    by_cases h6 : i.val / 4 = 6
    · have he : Fin.ofNat 168 (j.val+24) = i := by apply Fin.ext; change (i.val % 4+24) % 168 = i.val; omega
      exact he ▸ c6 j
    by_cases h7 : i.val / 4 = 7
    · have he : Fin.ofNat 168 (j.val+28) = i := by apply Fin.ext; change (i.val % 4+28) % 168 = i.val; omega
      exact he ▸ c7 j
    by_cases h8 : i.val / 4 = 8
    · have he : Fin.ofNat 168 (j.val+32) = i := by apply Fin.ext; change (i.val % 4+32) % 168 = i.val; omega
      exact he ▸ c8 j
    by_cases h9 : i.val / 4 = 9
    · have he : Fin.ofNat 168 (j.val+36) = i := by apply Fin.ext; change (i.val % 4+36) % 168 = i.val; omega
      exact he ▸ c9 j
    by_cases h10 : i.val / 4 = 10
    · have he : Fin.ofNat 168 (j.val+40) = i := by apply Fin.ext; change (i.val % 4+40) % 168 = i.val; omega
      exact he ▸ c10 j
    by_cases h11 : i.val / 4 = 11
    · have he : Fin.ofNat 168 (j.val+44) = i := by apply Fin.ext; change (i.val % 4+44) % 168 = i.val; omega
      exact he ▸ c11 j
    by_cases h12 : i.val / 4 = 12
    · have he : Fin.ofNat 168 (j.val+48) = i := by apply Fin.ext; change (i.val % 4+48) % 168 = i.val; omega
      exact he ▸ c12 j
    by_cases h13 : i.val / 4 = 13
    · have he : Fin.ofNat 168 (j.val+52) = i := by apply Fin.ext; change (i.val % 4+52) % 168 = i.val; omega
      exact he ▸ c13 j
    by_cases h14 : i.val / 4 = 14
    · have he : Fin.ofNat 168 (j.val+56) = i := by apply Fin.ext; change (i.val % 4+56) % 168 = i.val; omega
      exact he ▸ c14 j
    by_cases h15 : i.val / 4 = 15
    · have he : Fin.ofNat 168 (j.val+60) = i := by apply Fin.ext; change (i.val % 4+60) % 168 = i.val; omega
      exact he ▸ c15 j
    by_cases h16 : i.val / 4 = 16
    · have he : Fin.ofNat 168 (j.val+64) = i := by apply Fin.ext; change (i.val % 4+64) % 168 = i.val; omega
      exact he ▸ c16 j
    by_cases h17 : i.val / 4 = 17
    · have he : Fin.ofNat 168 (j.val+68) = i := by apply Fin.ext; change (i.val % 4+68) % 168 = i.val; omega
      exact he ▸ c17 j
    by_cases h18 : i.val / 4 = 18
    · have he : Fin.ofNat 168 (j.val+72) = i := by apply Fin.ext; change (i.val % 4+72) % 168 = i.val; omega
      exact he ▸ c18 j
    by_cases h19 : i.val / 4 = 19
    · have he : Fin.ofNat 168 (j.val+76) = i := by apply Fin.ext; change (i.val % 4+76) % 168 = i.val; omega
      exact he ▸ c19 j
    by_cases h20 : i.val / 4 = 20
    · have he : Fin.ofNat 168 (j.val+80) = i := by apply Fin.ext; change (i.val % 4+80) % 168 = i.val; omega
      exact he ▸ c20 j
    by_cases h21 : i.val / 4 = 21
    · have he : Fin.ofNat 168 (j.val+84) = i := by apply Fin.ext; change (i.val % 4+84) % 168 = i.val; omega
      exact he ▸ c21 j
    by_cases h22 : i.val / 4 = 22
    · have he : Fin.ofNat 168 (j.val+88) = i := by apply Fin.ext; change (i.val % 4+88) % 168 = i.val; omega
      exact he ▸ c22 j
    by_cases h23 : i.val / 4 = 23
    · have he : Fin.ofNat 168 (j.val+92) = i := by apply Fin.ext; change (i.val % 4+92) % 168 = i.val; omega
      exact he ▸ c23 j
    by_cases h24 : i.val / 4 = 24
    · have he : Fin.ofNat 168 (j.val+96) = i := by apply Fin.ext; change (i.val % 4+96) % 168 = i.val; omega
      exact he ▸ c24 j
    by_cases h25 : i.val / 4 = 25
    · have he : Fin.ofNat 168 (j.val+100) = i := by apply Fin.ext; change (i.val % 4+100) % 168 = i.val; omega
      exact he ▸ c25 j
    by_cases h26 : i.val / 4 = 26
    · have he : Fin.ofNat 168 (j.val+104) = i := by apply Fin.ext; change (i.val % 4+104) % 168 = i.val; omega
      exact he ▸ c26 j
    by_cases h27 : i.val / 4 = 27
    · have he : Fin.ofNat 168 (j.val+108) = i := by apply Fin.ext; change (i.val % 4+108) % 168 = i.val; omega
      exact he ▸ c27 j
    by_cases h28 : i.val / 4 = 28
    · have he : Fin.ofNat 168 (j.val+112) = i := by apply Fin.ext; change (i.val % 4+112) % 168 = i.val; omega
      exact he ▸ c28 j
    by_cases h29 : i.val / 4 = 29
    · have he : Fin.ofNat 168 (j.val+116) = i := by apply Fin.ext; change (i.val % 4+116) % 168 = i.val; omega
      exact he ▸ c29 j
    by_cases h30 : i.val / 4 = 30
    · have he : Fin.ofNat 168 (j.val+120) = i := by apply Fin.ext; change (i.val % 4+120) % 168 = i.val; omega
      exact he ▸ c30 j
    by_cases h31 : i.val / 4 = 31
    · have he : Fin.ofNat 168 (j.val+124) = i := by apply Fin.ext; change (i.val % 4+124) % 168 = i.val; omega
      exact he ▸ c31 j
    by_cases h32 : i.val / 4 = 32
    · have he : Fin.ofNat 168 (j.val+128) = i := by apply Fin.ext; change (i.val % 4+128) % 168 = i.val; omega
      exact he ▸ c32 j
    by_cases h33 : i.val / 4 = 33
    · have he : Fin.ofNat 168 (j.val+132) = i := by apply Fin.ext; change (i.val % 4+132) % 168 = i.val; omega
      exact he ▸ c33 j
    by_cases h34 : i.val / 4 = 34
    · have he : Fin.ofNat 168 (j.val+136) = i := by apply Fin.ext; change (i.val % 4+136) % 168 = i.val; omega
      exact he ▸ c34 j
    by_cases h35 : i.val / 4 = 35
    · have he : Fin.ofNat 168 (j.val+140) = i := by apply Fin.ext; change (i.val % 4+140) % 168 = i.val; omega
      exact he ▸ c35 j
    by_cases h36 : i.val / 4 = 36
    · have he : Fin.ofNat 168 (j.val+144) = i := by apply Fin.ext; change (i.val % 4+144) % 168 = i.val; omega
      exact he ▸ c36 j
    by_cases h37 : i.val / 4 = 37
    · have he : Fin.ofNat 168 (j.val+148) = i := by apply Fin.ext; change (i.val % 4+148) % 168 = i.val; omega
      exact he ▸ c37 j
    by_cases h38 : i.val / 4 = 38
    · have he : Fin.ofNat 168 (j.val+152) = i := by apply Fin.ext; change (i.val % 4+152) % 168 = i.val; omega
      exact he ▸ c38 j
    by_cases h39 : i.val / 4 = 39
    · have he : Fin.ofNat 168 (j.val+156) = i := by apply Fin.ext; change (i.val % 4+156) % 168 = i.val; omega
      exact he ▸ c39 j
    by_cases h40 : i.val / 4 = 40
    · have he : Fin.ofNat 168 (j.val+160) = i := by apply Fin.ext; change (i.val % 4+160) % 168 = i.val; omega
      exact he ▸ c40 j
    by_cases h41 : i.val / 4 = 41
    · have he : Fin.ofNat 168 (j.val+164) = i := by apply Fin.ext; change (i.val % 4+164) % 168 = i.val; omega
      exact he ▸ c41 j
    omega
  rcases hc with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
end E97Cert.G16
