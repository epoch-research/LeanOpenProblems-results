import Submission.Partial.FivePointGraphPacking
import Submission.Partial.Determinant

/-! A clustered quadratic-graph count for the five-point method. -/

namespace Independent208FivePointCluster

open Independent208FivePointGraphPacking Independent208Determinant

/-- If four `r`-separated elements are forbidden, at most six quotient
classes modulo `r` meet the finite set. -/
theorem quotient_classes_le_six (S : Finset ℕ) (r : ℕ) (hr : 0 < r)
    (hno : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a+r ≤ b → b+r ≤ c → c+r ≤ d → False) :
    (S.image (fun x => x/r)).card ≤ 6 := by
  classical
  let Q := S.image (fun x => x/r)
  change Q.card ≤ 6
  by_contra hn
  have hcard : 3*2+1 ≤ Q.card := by omega
  obtain ⟨q₁,hq₁,q₂,hq₂,q₃,hq₃,q₄,hq₄,h₁₂,h₂₃,h₃₄⟩ := four_separated Q 2 hcard
  obtain ⟨a,ha,haq⟩ := Finset.mem_image.mp hq₁
  obtain ⟨b,hb,hbq⟩ := Finset.mem_image.mp hq₂
  obtain ⟨c,hc,hcq⟩ := Finset.mem_image.mp hq₃
  obtain ⟨d,hd,hdq⟩ := Finset.mem_image.mp hq₄
  have hsep (x y : ℕ) (hq : x/r+2 ≤ y/r) : x+r ≤ y := by
    have hx : x < (x/r+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self (x/r))
    have hy : (y/r)*r ≤ y := Nat.div_mul_le_self y r
    have hm : (x/r+2)*r ≤ (y/r)*r := Nat.mul_le_mul_right r hq
    nlinarith
  apply hno a ha b hb c hc d hd
  · exact hsep a b (by omega)
  · exact hsep b c (by omega)
  · exact hsep c d (by omega)

/-- A three-point determinant bound on each short cluster plus a four-point
spacing bound gives a global constant-multiple count. -/
theorem witness_count_of_no_four (S : Finset ℕ) {r D X H T : ℕ}
    (hr : 0 < r) (hD : 0 < D) (hX : 0 < X) (hT : 0 < T)
    (hscale : H*D^2 ≤ T^2*X)
    (hsmall : 192*X*r^3 + 4096*H*r*D^2 < D^4)
    (hroot : ∀ d ∈ S, D ≤ d ∧ d ≤ 8*D ∧
      ∃ k : ℕ, X ≤ d^2*k ∧ d^2*k ≤ X+H)
    (hno : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a+r ≤ b → b+r ≤ c → c+r ≤ d → False) :
    S.card ≤ 768*T := by
  classical
  let Q := S.image (fun x => x/r)
  let cell (q : ℕ) := S.filter (fun x => x/r=q)
  have hQ : Q.card ≤ 6 := quotient_classes_le_six S r hr hno
  have hcover : S ⊆ Q.biUnion cell := by
    intro x hx
    apply Finset.mem_biUnion.mpr
    refine ⟨x/r, Finset.mem_image.mpr ⟨x,hx,rfl⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hx,rfl⟩
  have hcell (q : ℕ) : (cell q).card ≤ 128*T := by
    apply card_witness_cell_le (cell q) hD hX hT hscale hsmall
    · intro d hd
      exact hroot d (Finset.mem_filter.mp hd).1
    · intro a ha c hc hac
      have hqa : a/r=q := (Finset.mem_filter.mp ha).2
      have hqc : c/r=q := (Finset.mem_filter.mp hc).2
      have hmoda : a%r < r := Nat.mod_lt a hr
      have hmodc : c%r < r := Nat.mod_lt c hr
      have heqa : a%r+r*(a/r)=a := Nat.mod_add_div a r
      have heqc : c%r+r*(c/r)=c := Nat.mod_add_div c r
      rw [hqa] at heqa
      rw [hqc] at heqc
      omega
  calc
    S.card ≤ ∑ q ∈ Q, (cell q).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, 128*T := Finset.sum_le_sum (fun q _ => hcell q)
    _ = Q.card*(128*T) := by simp
    _ ≤ 6*(128*T) := Nat.mul_le_mul_right _ hQ
    _ = 768*T := by ring

theorem quadratic_graph_no_four (S : Finset ℕ) (r : ℕ) (D X H A B C : ℝ)
    (hr : 0 < r) (hD : 0 < D) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hlarge : 32 * H * D^3 < X * (r : ℝ)^3)
    (hroot : ∀ t ∈ S, D ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2*D)
    (hband : ∀ t ∈ S,
      X ≤ (t : ℝ)^2*(A+B*(t : ℝ)+C*(t : ℝ)^2) ∧
      (t : ℝ)^2*(A+B*(t : ℝ)+C*(t : ℝ)^2) ≤ X+H) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a+r ≤ b → b+r ≤ c → c+r ≤ d → False := by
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


/-- A quadratic graph inside the square-divisor band has square-root-scale
cardinality under explicit integer spacing and determinant hypotheses. -/
theorem quadratic_graph_witness_count (S : Finset ℕ) (r D X H T : ℕ)
    (A B C : ℝ) (k : ℕ → ℕ)
    (hr : 0 < r) (hD : 0 < D) (hX : 0 < X) (hT : 0 < T)
    (hscale : H*D^2 ≤ T^2*X)
    (hsmall : 192*X*r^3 + 4096*H*r*D^2 < D^4)
    (hlarge : 32*H*D^3 < X*r^3)
    (hroot : ∀ d ∈ S, D ≤ d ∧ d ≤ 2*D)
    (hband : ∀ d ∈ S, X ≤ d^2*k d ∧ d^2*k d ≤ X+H)
    (hgraph : ∀ d ∈ S, (k d : ℝ)=A+B*(d : ℝ)+C*(d : ℝ)^2) :
    S.card ≤ 768*T := by
  apply witness_count_of_no_four S hr hD hX hT hscale hsmall
  · intro d hd
    obtain ⟨hlo,hhi⟩ := hroot d hd
    exact ⟨hlo, by omega, k d, hband d hd⟩
  · have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
    have hX' : 0 ≤ (X : ℝ) := by positivity
    have hH' : 0 ≤ (H : ℝ) := by positivity
    have hlarge' : 32*(H : ℝ)*(D : ℝ)^3 < (X : ℝ)*(r : ℝ)^3 := by
      exact_mod_cast hlarge
    apply quadratic_graph_no_four S r (D : ℝ) (X : ℝ) (H : ℝ) A B C
      hr hD' hX' hH' hlarge'
    · intro d hd
      exact ⟨by exact_mod_cast (hroot d hd).1, by exact_mod_cast (hroot d hd).2⟩
    · intro d hd
      have hb : (X : ℝ) ≤ (d : ℝ)^2*(k d : ℝ) ∧
          (d : ℝ)^2*(k d : ℝ) ≤ (X : ℝ)+(H : ℝ) := by
        exact_mod_cast hband d hd
      rw [hgraph d hd] at hb
      exact hb

end Independent208FivePointCluster
