import Submission.FourAPSquare

/-!
# Endpoint square-profile obstructions

These lemmas exclude the two coherent endpoint patterns by an exact rescaling
to four square terms in arithmetic progression. They do not assert that every
hypothetical perfect-power progression has one of these patterns.
-/

set_option autoImplicit false

namespace Erdos672EndpointSquare

/-- The left endpoint coefficients at indices `3,4,6,12` already contradict
positivity. No coprimality or perfect-power-product hypothesis is needed. -/
theorem no_left_pattern {n d a b c e : ℕ} (hn : 0 < n)
    (h3 : n + 3*d = 3*a^2) (h4 : n + 4*d = b^2)
    (h6 : n + 6*d = 6*c^2) (h12 : n + 12*d = 3*e^2) : False := by
  let N := 3*n+36*d
  let D := 3*n
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have e0 : N = (3*e)^2 := by dsimp [N]; nlinarith [h12]
  have e1 : N+D = (6*c)^2 := by dsimp [N,D]; nlinarith [h6]
  have e2 : N+2*D = (3*b)^2 := by dsimp [N,D]; nlinarith [h4]
  have e3 : N+3*D = (6*a)^2 := by dsimp [N,D]; nlinarith [h3]
  apply FourAPSquare.four_ap_product_ne_square N D ((3*e)*(6*c)*(3*b)*(6*a)) hN hD
  rw [e3,e2,e1,e0]
  ring

/-- The right endpoint pattern, shifted so its distance-12 term has index zero. -/
theorem no_right_shifted_pattern {n d a b c e : ℕ} (hn : 0 < n)
    (h0 : n = 3*e^2) (h6 : n + 6*d = 6*c^2)
    (h8 : n + 8*d = b^2) (h9 : n + 9*d = 3*a^2) : False := by
  let N := 3*n
  let D := 3*n+36*d
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have e0 : N = (3*e)^2 := by dsimp [N]; nlinarith [h0]
  have e1 : N+D = (6*c)^2 := by dsimp [N,D]; nlinarith [h6]
  have e2 : N+2*D = (3*b)^2 := by dsimp [N,D]; nlinarith [h8]
  have e3 : N+3*D = (6*a)^2 := by dsimp [N,D]; nlinarith [h9]
  apply FourAPSquare.four_ap_product_ne_square N D ((3*e)*(6*c)*(3*b)*(6*a)) hN hD
  rw [e3,e2,e1,e0]
  ring

/-- Uniform right-endpoint exclusion for every final index `m ≥ 12`. -/
theorem no_right_pattern {n d m a b c e : ℕ} (hn : 0 < n) (hm : 12 ≤ m)
    (h3 : n + (m-3)*d = 3*a^2) (h4 : n + (m-4)*d = b^2)
    (h6 : n + (m-6)*d = 6*c^2) (h12 : n + (m-12)*d = 3*e^2) : False := by
  have m3 : m-3 = (m-12)+9 := by omega
  have m4 : m-4 = (m-12)+8 := by omega
  have m6 : m-6 = (m-12)+6 := by omega
  apply no_right_shifted_pattern (n := n+(m-12)*d) (d := d)
    (a := a) (b := b) (c := c) (e := e) (by positivity) h12
  · rw [m6, add_mul] at h6
    nlinarith [h6]
  · rw [m4, add_mul] at h4
    nlinarith [h4]
  · rw [m3, add_mul] at h3
    nlinarith [h3]

/-- The all-square coefficient profile is also impossible once four terms occur. -/
theorem no_constant_pattern {n d a b c e : ℕ} (hn : 0 < n) (hd : 0 < d)
    (h0 : n = a^2) (h1 : n+d = b^2)
    (h2 : n+2*d = c^2) (h3 : n+3*d = e^2) : False := by
  apply FourAPSquare.four_ap_product_ne_square n d (a*b*c*e) hn hd
  rw [h3,h2,h1,h0]
  ring

end Erdos672EndpointSquare
