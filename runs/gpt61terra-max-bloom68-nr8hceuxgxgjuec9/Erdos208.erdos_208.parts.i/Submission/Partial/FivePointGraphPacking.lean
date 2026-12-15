import Submission.Partial.FivePointGraphCount

/-! Finite packing lemma for the four-point gap inequality. -/
namespace Independent208FivePointGraphPacking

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

/-- Four equally spaced indices in a finite ordered set give four elements
whose three consecutive gaps are at least `r`. -/
theorem four_separated (S : Finset ℕ) (r : ℕ) (hcard : 3*r+1 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a+r ≤ b ∧ b+r ≤ c ∧ c+r ≤ d := by
  let f := S.orderEmbOfCardLe hcard
  have h₀ : 0 < 3*r+1 := by omega
  have h₁ : r < 3*r+1 := by omega
  have h₂ : r+r < 3*r+1 := by omega
  have h₃ : (r+r)+r < 3*r+1 := by omega
  let a := f ⟨0, h₀⟩
  let b := f ⟨r, h₁⟩
  let c := f ⟨r+r, h₂⟩
  let d := f ⟨(r+r)+r, h₃⟩
  have ha : a ∈ S := S.orderEmbOfCardLe_mem hcard _
  have hb : b ∈ S := S.orderEmbOfCardLe_mem hcard _
  have hc : c ∈ S := S.orderEmbOfCardLe_mem hcard _
  have hd : d ∈ S := S.orderEmbOfCardLe_mem hcard _
  have hab := orderEmb_gap f 0 r (by omega)
  have hbc := orderEmb_gap f r r (by omega)
  have hcd := orderEmb_gap f (r+r) r (by omega)
  exact ⟨a, ha, b, hb, c, hc, d, hd, by simpa [a,b] using hab,
    by simpa [b,c] using hbc, by simpa [c,d] using hcd⟩

/-- If no four elements can have three gaps at least `r`, there are at most
`3r` elements. This is a weak cubic-scale count; further clustering and
three-point collinearity are needed for the desired square-root count. -/
theorem card_le_of_no_four_separated (S : Finset ℕ) (r : ℕ)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a+r ≤ b → b+r ≤ c → c+r ≤ d → False) :
    S.card ≤ 3*r := by
  by_contra hn
  have hc : 3*r+1 ≤ S.card := by omega
  obtain ⟨a,ha,b,hb,c,hc',d,hd,hab,hbc,hcd⟩ := four_separated S r hc
  exact h a ha b hb c hc' d hd hab hbc hcd

/-- A uniform cubic-scale count for points of a quadratic graph in the
reciprocal-square band. The bound is independent of the graph coefficients. -/
theorem quadratic_graph_card_le (S : Finset ℕ) (r : ℕ) (D X H A B C : ℝ)
    (hr : 0 < r) (hD : 0 < D) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hlarge : 32 * H * D^3 < X * (r : ℝ)^3)
    (hroot : ∀ t ∈ S, D ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2*D)
    (hband : ∀ t ∈ S,
      X ≤ (t : ℝ)^2*(A+B*(t : ℝ)+C*(t : ℝ)^2) ∧
      (t : ℝ)^2*(A+B*(t : ℝ)+C*(t : ℝ)^2) ≤ X+H) :
    S.card ≤ 3*r := by
  apply card_le_of_no_four_separated S r
  intro a ha b hb c hc d hd hab hbc hcd
  have hab' : (a : ℝ) + r ≤ b := by exact_mod_cast hab
  have hbc' : (b : ℝ) + r ≤ c := by exact_mod_cast hbc
  have hcd' : (c : ℝ) + r ≤ d := by exact_mod_cast hcd
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  let u : ℝ := b - a
  let v : ℝ := c - b
  let w : ℝ := d - c
  have hu : (r : ℝ) ≤ u := by dsimp [u]; linarith
  have hv : (r : ℝ) ≤ v := by dsimp [v]; linarith
  have hw : (r : ℝ) ≤ w := by dsimp [w]; linarith
  let r₀ : ℝ := (a : ℝ)^2*(A+B*(a : ℝ)+C*(a : ℝ)^2)-X
  let r₁ : ℝ := (b : ℝ)^2*(A+B*(b : ℝ)+C*(b : ℝ)^2)-X
  let r₂ : ℝ := (c : ℝ)^2*(A+B*(c : ℝ)+C*(c : ℝ)^2)-X
  let r₃ : ℝ := (d : ℝ)^2*(A+B*(d : ℝ)+C*(d : ℝ)^2)-X
  have hr₀ : 0 ≤ r₀ := by dsimp [r₀]; linarith [(hband a ha).1]
  have hr₁ : 0 ≤ r₁ ∧ r₁ ≤ H := by
    dsimp [r₁]; constructor <;> linarith [(hband b hb).1, (hband b hb).2]
  have hr₂ : 0 ≤ r₂ := by dsimp [r₂]; linarith [(hband c hc).1]
  have hr₃ : 0 ≤ r₃ ∧ r₃ ≤ H := by
    dsimp [r₃]; constructor <;> linarith [(hband d hd).1, (hband d hd).2]
  have hlast : (a : ℝ)+u+v+w ≤ 2*D := by
    dsimp [u,v,w]; linarith [(hroot d hd).2]
  have he₀ : (a : ℝ)^2*(A+B*(a : ℝ)+C*(a : ℝ)^2)=X+r₀ := by dsimp [r₀]; ring
  have he₁ : ((a : ℝ)+u)^2*(A+B*((a : ℝ)+u)+C*((a : ℝ)+u)^2)=X+r₁ := by
    dsimp [u,r₁]; ring
  have he₂ : ((a : ℝ)+u+v)^2*(A+B*((a : ℝ)+u+v)+C*((a : ℝ)+u+v)^2)=X+r₂ := by
    dsimp [u,v,r₂]; ring
  have he₃ : ((a : ℝ)+u+v+w)^2*(A+B*((a : ℝ)+u+v+w)+C*((a : ℝ)+u+v+w)^2)=X+r₃ := by
    dsimp [u,v,w,r₃]; ring
  have hbnd := Independent208FivePointGraphCount.quadratic_graph_four_gap_bound
    D X H (a : ℝ) u v w A B C r₀ r₁ r₂ r₃ hD hX hH (hroot a ha).1
    (lt_of_lt_of_le hr' hu) (lt_of_lt_of_le hr' hv) (lt_of_lt_of_le hr' hw)
    hlast hr₀ hr₁ hr₂ hr₃ he₀ he₁ he₂ he₃
  have hu0 : 0 ≤ u := le_trans hr'.le hu
  have hv0 : 0 ≤ v := le_trans hr'.le hv
  have hprod : (r : ℝ)^3 ≤ u*v*w := by
    have htwo : (r : ℝ)*(r : ℝ) ≤ u*v := mul_le_mul hu hv hr'.le hu0
    calc
      (r : ℝ)^3 = (r : ℝ)*(r : ℝ)*(r : ℝ) := by ring
      _ ≤ u*v*w := mul_le_mul htwo hw hr'.le (mul_nonneg hu0 hv0)
  have hscaled := mul_le_mul_of_nonneg_left hprod hX
  linarith

end Independent208FivePointGraphPacking
