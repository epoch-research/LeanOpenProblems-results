import Submission.Proof.MateGateStatic
import Submission.Proof.MateGateRow

/-! Block both plane alphabets BEFORE looking at the independently chosen
pivot tests, then amplify. Integer powers avoid asymptotic rounding. -/
namespace MateGate
noncomputable section
open Finset MesoPack PacketBlock PacketBlock.Velocity
open PacketBlock.Seven (scalePower coefficient depth)
open scoped Classical
variable {T : Table} {N k C B : ℕ}

theorem static_bill (M : Layout T) (packet : PacketCap T N) {L r m : ℕ} (hr : 0 < r)
    (hL : 0 < L) (hn : T.pins.card ≤ L*(r^2)^m) (R : ℂ → Plane → Plane → Prop)
    (rep : ∀ c, Presentation (Fin 6 × Bool) (R c)) (cost : ∀ c, TestCost (rep c).atoms ≤ B)
    (fin : ∀ c, BothFinite (R c)) (S : Finset ℂ) (hs : S ⊆ T.sites)
    (ok : ∀ z ∈ S, R (M.pivot z) (pt (M.left z)) (pt (M.right z))) :
    S.card ≤ 28*T.pins.card*visits 12 B r m + 4*L^15*N := by
  let P := T.pins.image pt
  obtain ⟨l,g,_,hl,hg,vis⟩ := blocking (v := Fin 6 × Bool) P P hL hr m (card_image_le.trans hn) (card_image_le.trans hn)
  have cap (f : Plane → Addr r m) (h : ∀ j, (P.filter (fun x => f x=j)).card ≤ L) (j) :
      (T.pins.filter (fun x => f (pt x)=j)).card ≤ L := by
    apply le_trans _ (h j); apply card_le_card_of_injOn pt
    · intro x hx; exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    · exact (Function.LeftInverse.injective cx_pt).injOn
  apply amplify M hL packet (l ∘ pt) (g ∘ pt) (cap l hl) (cap g hg) S hs
  intro c; apply le_trans _ ((vis _ (rep c) (fin c)).trans ?_)
  · apply card_le_card; intro a ha; obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨hz,hc⟩ := mem_filter.mp hz; have hp := (M.labels _ (hs hz)).2
    exact mem_image.mpr ⟨(pt (M.left z),pt (M.right z)),mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hp.1,mem_image_of_mem _ hp.2⟩,hc ▸ ok _ hz⟩,rfl⟩
  · simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; unfold visits price; gcongr; all_goals exact cost _

/-- The dyadic arithmetic of `PacketBlock.Seven.first_jet_power`, factored
from its first-jet exclusions. Here the bill has NO exclusion set. -/
theorem bill_power {n S : ℕ} (hk : 0<k) (hn : 0<n) (rate : N^k ≤ C*n^(2*k-1))
    (bill : ∀ r > 0, n ≤ r^28*(r^2)^depth k → S ≤ 28*n*visits 12 B r (depth k)+4*(r^28)^15*N) :
    S^(scalePower k) ≤ (coefficient B k C)^(scalePower k)*n^(2*scalePower k-14) := by
  let H := scalePower k
  have hH : 0 < H := by dsimp [H,scalePower]; omega
  obtain ⟨r,hr,h₁,h₂⟩ := dyadic_root hn hH
  change n ≤ r^H at h₁; change r^H ≤ 2^H*n at h₂
  have eqH : r^H = r^28*(r^2)^depth k := by dsimp [H,scalePower]; rw [pow_add,pow_mul,mul_comm]
  have hm := bill r hr (h₁.trans_eq eqH)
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

theorem clean_power (M : Layout T) (hk : 0<k) (hn : 0<T.pins.card) (packet : PacketCap T N)
    (rate : N^k ≤ C*T.pins.card^(2*k-1)) (u : ℂ → ℂ) (S : Finset ℂ) (hs : S ⊆ T.sites)
    (ok : ∀ z ∈ S, RowRel (M.pivot z) (u (M.pivot z)) (M.left z) (M.right z)) :
    S.card^(scalePower k) ≤ (coefficient 24 k C)^(scalePower k)*T.pins.card^(2*scalePower k-14) := by
  choose f hf hd he using fun c => row_format c (u c)
  apply bill_power hk hn rate; intro r hr cap
  exact static_bill M packet hr (Nat.pow_pos hr) cap _ (fun c => present _ (f c) (he c))
    (fun c => (tests_bound _).trans (Nat.mul_le_mul (hf c) (hd c)))
    (fun c => both (row_both c (u c))) S hs ok

/-- A uniform epsilon threshold from a nonzero integer-power saving. -/
theorem small_of_power {H A : ℕ} (hH : 0 < H) (ε : ℝ) (he : 0 < ε) : ∃ t : ℕ, ∀ n s : ℕ,
    t ≤ n → s^H ≤ A^H*n^(2*H-1) → (s:ℝ) ≤ ε*(n:ℝ)^2 := by
  obtain ⟨t,ht⟩ := exists_nat_gt (((A:ℝ)/ε)^H)
  refine ⟨t,fun n s hn hs => ?_⟩
  have h : (A:ℝ)^H ≤ ε^H*n := by
    have h' : ((A:ℝ)/ε)^H ≤ n := ht.le.trans (Nat.cast_le.mpr hn)
    rw [div_pow] at h'; simpa [mul_comm] using (div_le_iff₀ (pow_pos he H)).mp h'
  have hs' : (s:ℝ)^H ≤ (A:ℝ)^H*(n:ℝ)^(2*H-1) := by exact_mod_cast hs
  have hh := hs'.trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [mul_assoc,← pow_succ',show 2*H-1+1=2*H by omega,pow_mul,← mul_pow] at hh
  exact le_of_not_gt fun lt => (not_lt_of_ge hh) (pow_lt_pow_left₀ lt (by positivity) hH.ne')
end
end MateGate
