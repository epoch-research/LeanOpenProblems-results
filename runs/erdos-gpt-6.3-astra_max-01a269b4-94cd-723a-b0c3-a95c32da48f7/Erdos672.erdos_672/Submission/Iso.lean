import Submission.Nine

/-! Surjectivity of the first map in the tripling formula, and inversion
of the second map on the kernel of the cubic character. -/

namespace Erdos672.Cubic.Nine

variable {t z x y : ℚ} {M N D : ℤ}

private theorem strip_three (h : N^2 + 243*D^6 = M^3) (hc : IsCoprime M D) : ¬3 ∣ M := by
  intro hd
  have ht : ¬3 ∣ D := fun hd' => (by decide : ¬(3:ℤ) ∣ 1) (hc.isUnit_of_dvd' hd hd').dvd
  obtain ⟨m, rfl⟩ := hd
  obtain ⟨n, rfl⟩ := three_prime.dvd_of_dvd_pow (n := 2) (a := N)
    ⟨9*m^3-81*D^6, by linarith⟩
  have h1 : n^2 + 27*D^6 = 3*m^3 := by linarith
  obtain ⟨a, rfl⟩ := three_prime.dvd_of_dvd_pow (n := 2) (a := n)
    ⟨m^3-9*D^6, by linarith⟩
  obtain ⟨b, rfl⟩ := three_prime.dvd_of_dvd_pow (n := 3) (a := m)
    ⟨a^2+3*D^6, by linarith⟩
  obtain ⟨c, rfl⟩ := three_prime.dvd_of_dvd_pow (n := 2) (a := a)
    ⟨3*b^3-D^6, by linarith⟩
  exact ht (three_prime.dvd_of_dvd_pow (n := 6) ⟨b^3-c^2, by linarith⟩)

private theorem odd_sq (h : ¬2 ∣ N) : N^2 % 8 = 1 := by
  rw [sq, Int.mul_emod]
  have : N%8 = 1 ∨ N%8 = 3 ∨ N%8 = 5 ∨ N%8 = 7 := by omega
  rcases this with he | he | he | he <;> rw [he] <;> decide

private theorem strip_two (h : N^2 + 243*D^6 = M^3) (hc : IsCoprime M D) : ¬2 ∣ M := by
  intro hd
  have ht : ¬2 ∣ D := fun hd' => (by decide : ¬(2:ℤ) ∣ 1) (hc.isUnit_of_dvd' hd hd').dvd
  have hn : ¬2 ∣ N := by
    intro hn
    have h1 : 2 ∣ 243*D^6 := by
      rw [show 243*D^6 = M^3-N^2 by linarith]
      exact dvd_sub (dvd_pow hd (by decide)) (dvd_pow hn (by decide))
    exact ht (two_prime.dvd_of_dvd_pow ((two_prime.dvd_mul.mp h1).resolve_left (by decide)))
  have hD := odd_sq (N := D^3) (fun hd => ht (two_prime.dvd_of_dvd_pow hd))
  have hN := odd_sq hn
  rw [← pow_mul] at hD
  change D^6 % 8 = 1 at hD
  have hM : 8 ∣ M^3 := pow_dvd_pow_of_dvd hd 3
  omega

private theorem cover (h : z^2 = t^3 - 243) :
    ∃ x y : ℚ, y^2 = x^3+9 ∧ x ≠ 0 ∧ y ≠ 0 ∧ φ x = t := by
  obtain ⟨M,N,D,hp⟩ := rep_exists (x := t) (y := z) (-243) (by push_cast; linarith)
  have hD := hp.pos
  have hM : N^2+243*D^6 = M^3 := by linarith [hp.eqn]
  have h3 := strip_three hM hp.cx
  have h2 := strip_two hM hp.cx
  have hm : 0 < M := by
    by_contra! hn
    have ht : M^3 ≤ 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg M) hn]
    nlinarith [show 0 < D^6 by positivity, sq_nonneg N]
  have hn : N ≠ 0 := by
    intro hn
    exact h3 (three_prime.dvd_of_dvd_pow (n := 3) ⟨81*D^6, by rw [hn] at hM; linarith⟩)
  have hb : IsCoprime (9*D^3) M :=
    ((co_three h3).pow_left (m := 2)).mul_left hp.cx.symm.pow_left
  obtain ⟨a,b,ha,hb',hc⟩ := cube_norm (A := N) hm h2 h3 hb (dvd_mul_of_dvd_left (by decide) _)
    (.inl rfl) (by linarith)
  let r := (a:ℚ)/D
  let v := (b:ℚ)/D
  have hDQ : (D:ℚ) ≠ 0 := by positivity
  have h1 : v * (r^2-v^2) = 3 := by
    have hq : 9*(D:ℚ)^3 = 1*(3*(a:ℚ)^2*b-3*(b:ℚ)^3) := by exact_mod_cast hc
    unfold r v; field_simp; linarith
  have h2 : t = r^2+3*v^2 := by
    rw [hp.fx, ha]; unfold r v; push_cast; field_simp
  have hv : v ≠ 0 := by intro hv; rw [hv] at h1; norm_num at h1
  have hr : r ≠ 0 := by
    have ha' : a ≠ 0 := by intro he; rw [he] at hb'; apply hn; simpa using hb'
    unfold r; exact div_ne_zero (by exact_mod_cast ha') hDQ
  refine ⟨3/v, 3*r/v, ?_, by positivity, by positivity, ?_⟩
  · field_simp; linear_combination 9*h1
  · rw [h2]; unfold φ; field_simp; linear_combination -9*h1

/-- A rational cube root of `y - 3` supplies a preimage under tripling,
up to the sign of a point. -/
theorem third (h : y^2 = x^3 + 9) (hx : x ≠ 0) (hd : ∃ u : ℚ, y - 3 = u^3) :
    ∃ a b : ℚ, ∃ hq : b^2 = a^3 + 9, a ≠ 0 ∧ ψ (φ a) = x ∧
      (pt x y h = (3:ℕ) • pt a b hq ∨ pt x y h = -((3:ℕ) • pt a b hq)) := by
  obtain ⟨u, hu⟩ := hd
  have hu' : u ≠ 0 := by
    intro h0
    have hy : y = 3 := by rw [h0] at hu; linarith
    apply pow_ne_zero 3 hx
    rw [hy] at h; linarith
  let v := x/u
  have hv : v^3 = y+3 := by
    unfold v; field_simp
    linear_combination (y+3)*hu - h
  have hx' : u*v = x := by unfold v; field_simp
  let t := 3*(v^2+u*v+u^2)
  let z := (3:ℚ)*t*(v+u)/2
  have h1 : t*(v-u) = 18 := by unfold t; linarith
  have ht : t ≠ 0 := by intro hz; rw [hz] at h1; norm_num at h1
  have h2 : t^2*(v-u)^2 = 324 := by rw [← mul_pow, h1]; norm_num
  have h3 : t = 3*(v-u)^2 + 9*u*v := by unfold t; ring
  have hz : z^2 = t^3 - 243 := by
    unfold z; unfold t at h2 ⊢; linarith
  have h4 : ψ t = x := by
    rw [← hx']; unfold ψ; field_simp; linear_combination t^2 * h3 + 3*h2
  obtain ⟨a,b,hab,ha,hb,hf⟩ := cover hz
  obtain ⟨Y,hY,he⟩ := triple hab ha hb
  exact ⟨a,b,hab,ha,hf ▸ h4, by rw [he, ← pt_x, hf, h4]⟩

end Erdos672.Cubic.Nine
