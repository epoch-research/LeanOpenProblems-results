import Submission.FFEnd9

/-! PreContact19. -/


namespace Erdos101.FFEnd9

open TauCeti TauCeti.AlgebraicGeometry Erdos101.HeightFork9 Finset

def preK (B T C G R K L : ℕ) : ℕ :=
  R * L * (G * C * (B * T) + 1) + (R * K + 1) * (B * T)

variable {k F A E J : Type*} [Field k] [Field F] [Algebra k F]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype E] [DecidableEq E] [DecidableEq J] {d : ℕ}

theorem precontact (hF : IsFunctionField k F) (p₀ : Place k F) (S : Arrows F A E J d)
    {W : Type*} [Fintype W] {I : W → Type*} [∀ w, Fintype (I w)] {B T C H R K L : ℕ}
    (loops : Loops (k := k) S W I B T) (ld : Loads S C) (redraw : Redraw hF S H R K L)
    (M : A → Divisor k F) :
    cap A * (H + 1) ≤ preK B T C (genus k F + p₀.degree) R K L *
      ∑ e, err hF M (S.src e) (S.tgt e) (S.g e) := by
  classical
  let D (e : E) := err hF M (S.src e) (S.tgt e) (S.g e)
  let Z := ∑ e, D e
  let G := genus k F + p₀.degree
  have hw := witnesses hF M S.src S.tgt S.g loops.edge loops.rot loops.closed loops.trans T loops.used
  change 2 * Fintype.card W ≤ T * Z at hw
  have hn : cap A ≤ (B * T) * Z := calc
    cap A ≤ B * Fintype.card W := loops.many
    _ ≤ B * (T * Z) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (Nat.mul_assoc ..).symm
  have he : Fintype.card E ≤ C * cap A := by
    simpa [cap, pow_two] using bounded_uses univ (fun e => (S.src e, S.tag e)) C ld.first (fun _ => 1)
  obtain ⟨u, au⟩ := RRAnyPlace16.switch hF p₀ M
  have ea (e : E) : switched hF S u e ≤ G + D e := by
    have h := au (S.src e) (S.tgt e) (S.g e)
    rw [RRSwitch16.mass] at h
    change (Divisor.degree (Divisor.poles hF _)).toNat ≤ _
    dsimp only [G, D, err]
    omega
  have tot : ∑ e, switched hF S u e ≤ (G * C) * cap A + 1 * Z := calc
    _ ≤ ∑ e, (G + D e) := sum_le_sum fun e _ => ea e
    _ = G * Fintype.card E + Z := by simp [Z, sum_add_distrib, mul_comm]
    _ ≤ G * (C * cap A) + Z := Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _
    _ = _ := by rw [one_mul, Nat.mul_assoc]
  exact relative_cost_lower S.host (switched hF S u) (cap A) Z H (B * T) (G * C) 1 R L K
    (pow_pos Fintype.card_pos _) hn tot (redraw u)

theorem precontact_forbidden (hF : IsFunctionField k F) (p₀ : Place k F) (S : Arrows F A E J d)
    {W : Type*} [Fintype W] {I : W → Type*} [∀ w, Fintype (I w)] {B T C H R K L : ℕ}
    (loops : Loops (k := k) S W I B T) (ld : Loads S C) (redraw : Redraw hF S H R K L)
    (M : A → Divisor k F) {U : ℕ}
    (upper : U * (∑ e, err hF M (S.src e) (S.tgt e) (S.g e)) ≤ H * cap A)
    (hU : preK B T C (genus k F + p₀.degree) R K L < U) : False := by
  have h := (precontact hF p₀ S loops ld redraw M).trans ((Nat.mul_le_mul_right _ hU.le).trans upper)
  have hp : 0 < cap A := pow_pos Fintype.card_pos _
  rw [Nat.mul_add, mul_one, mul_comm (cap A) H] at h
  omega

end Erdos101.FFEnd9
