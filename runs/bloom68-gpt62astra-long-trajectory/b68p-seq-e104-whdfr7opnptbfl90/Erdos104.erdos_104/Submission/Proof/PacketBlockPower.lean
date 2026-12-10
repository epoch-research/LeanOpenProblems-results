import Submission.Proof.PacketBlockSeven

/-! # The physical conditional power, in an integer-power formulation
`PacketCap` is the sole unproved incidence input in the power theorem. For a
`1/k` saving for seven slots, the surviving single marks save `14/(434*k+28)`.
The coefficient is polynomial in the wall degree for fixed `k`.
-/
namespace PacketBlock.Seven
noncomputable section
open Audit104.VelocityReflect Finset MvPolynomial
open scoped Classical

def formatBudget (D : ℕ) := (2*D^2+12*D+10)*max 2 (2*D)
def captured (M : Table) (F G : Input) := M.sites.filter fun z =>
    eval ![M.left z,M.pinVel (M.left z)] F=0 ∧ eval ![M.right z,M.pinVel (M.right z)] G=0

theorem first_jet_bill {r L m D N : ℕ} (M : Table) (packet : PacketCap M N) (F G : Input)
    (hF : F ≠ 0) (hG : G ≠ 0) (df : F.totalDegree ≤ D) (dg : G.totalDegree ≤ D)
    (hr : 0 < r) (hL : 0 < L) (hn : M.pins.card ≤ L*(r^2)^m) :
    ∃ E ⊆ M.sites, ∃ d : ℕ, d^2 ≤ 3*M.pins.card^3 ∧ E.card ≤ d+2*D*(1+(D+1)*(M.pins.card*2)) ∧
      (captured M F G \ E).card ≤ 28*M.pins.card*visits 12 (formatBudget D) r m + 4*L^15*N := by
  obtain ⟨l,g,hl,hg,h⟩ := Velocity.first_jet_blocks M.pins hL hr hn
  obtain ⟨E,hE,d,hd,hE',H⟩ := h F G hF hG df dg M rfl
  let S := captured M F G \ E
  have hs {z} (hz : z ∈ S) := mem_filter.mp (mem_sdiff.mp hz).1
  refine ⟨E,hE,d,hd,hE',amplify M hL packet l g hl hg S (fun _ hz => (hs hz).1) ?_⟩
  intro c; apply H
  · intro z hz; obtain ⟨hz,_⟩ := mem_filter.mp hz; exact mem_sdiff.mpr ⟨(hs hz).1,(mem_sdiff.mp hz).2⟩
  · intro z hz; obtain ⟨hz,hc⟩ := mem_filter.mp hz; exact ⟨hc,(hs hz).2⟩

def depth (k : ℕ) := 217*k
def scalePower (k : ℕ) := 2*depth k+28

def coefficient (B k C : ℕ) :=
  (28*(price 12 B*17^14*(8192*price 12 B)^depth k) + 4*(C+1))*2^(scalePower k)

/-- The result is `S ≤ coefficient * n^(2-14/scalePower)` for positive `n`,
with no real-exponent constants implicit in Lean. `C` prices the packet input
in powered form: `N^k ≤ C*n^(2k-1)`. -/
theorem first_jet_power {k D N C : ℕ} (hk : 0 < k) (M : Table) (hn : 0 < M.pins.card)
    (packet : PacketCap M N) (rate : N^k ≤ C*M.pins.card^(2*k-1)) (F G : Input)
    (hF : F ≠ 0) (hG : G ≠ 0) (df : F.totalDegree ≤ D) (dg : G.totalDegree ≤ D) :
    ∃ E ⊆ M.sites, ∃ d : ℕ, d^2 ≤ 3*M.pins.card^3 ∧ E.card ≤ d+2*D*(1+(D+1)*(M.pins.card*2)) ∧
      (captured M F G \ E).card^(scalePower k) ≤ (coefficient (formatBudget D) k C)^(scalePower k)*
        M.pins.card^(2*scalePower k-14) := by
  let n := M.pins.card
  let H := scalePower k
  have hH : 0 < H := by dsimp [H,scalePower]; omega
  obtain ⟨r,hr,h₁,h₂⟩ := dyadic_root hn hH
  change n ≤ r^H at h₁; change r^H ≤ 2^H*n at h₂
  have eqH : r^H = r^28*(r^2)^depth k := by dsimp [H,scalePower]; rw [pow_add,pow_mul,mul_comm]
  obtain ⟨E,hE,d,hd,he,hm⟩ := first_jet_bill M packet F G hF hG df dg hr (Nat.pow_pos hr) (h₁.trans_eq eqH)
  refine ⟨E,hE,d,hd,he,?_⟩
  let B := formatBudget D
  let S := (captured M F G \ E).card
  let A := price 12 B*17^14*(8192*price 12 B)^depth k
  have ht := visits_le 12 B r (depth k) hr
  change visits 12 B r (depth k) ≤ A*r^(2*depth k+14) at ht
  have hlight : r^14*visits 12 B r (depth k) ≤ A*(2^H*n) := calc
    _ ≤ r^14*(A*r^(2*depth k+14)) := Nat.mul_le_mul_left _ ht
    _ = A*r^H := by rw [mul_left_comm,← pow_add]; congr 2; dsimp [H,scalePower]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
  have hc : C ≤ (C+1)^k := (Nat.le_succ _).trans (le_self_pow₀ (by omega) hk.ne')
  have hheavy : r^434*N ≤ ((C+1)*2^H)*n^2 := by
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    rw [mul_pow,← pow_mul]
    calc
      _ ≤ r^H*(C*n^(2*k-1)) := Nat.mul_le_mul (Nat.pow_le_pow_right hr (by dsimp [H,scalePower,depth]; omega)) rate
      _ ≤ (2^H*n)*((C+1)^k*n^(2*k-1)) := Nat.mul_le_mul h₂ (Nat.mul_le_mul_right _ hc)
      _ = 2^H*(C+1)^k*n^(2*k) := by
        have eq : n^(2*k)=n^(2*k-1)*n := (congrArg (n^·) (show 2*k= (2*k-1)+1 by omega)).trans (pow_succ ..)
        rw [eq]; ring
      _ ≤ (2^H)^k*(C+1)^k*n^(2*k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_self_pow₀ (Nat.pow_pos (by decide : 0<2)) hk.ne'))
      _ = _ := by rw [mul_pow,mul_pow,← pow_mul]; ring
  have hbill : r^14*S ≤ coefficient B k C * n^2 := calc
    _ ≤ r^14*(28*n*visits 12 B r (depth k)+4*(r^28)^15*N) := Nat.mul_le_mul_left _ hm
    _ = (28*n)*(r^14*visits 12 B r (depth k))+4*(r^434*N) := by ring
    _ ≤ (28*n)*(A*(2^H*n))+4*(((C+1)*2^H)*n^2) := Nat.add_le_add (Nat.mul_le_mul_left _ hlight) (Nat.mul_le_mul_left _ hheavy)
    _ = _ := by dsimp only [coefficient,H,A]; ring
  have z := Nat.pow_le_pow_left hbill H
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm 14 H,pow_mul] at z
  have v := (Nat.mul_le_mul_right (S^H) (Nat.pow_le_pow_left h₁ 14)).trans z
  apply Nat.le_of_mul_le_mul_right (c := n^14) _ (Nat.pow_pos hn)
  calc
    _ = n^14*S^H := Nat.mul_comm ..
    _ ≤ (coefficient B k C)^H*n^(2*H) := v
    _ = _ := by rw [mul_assoc,← pow_add]; congr 2

end
end PacketBlock.Seven
