import Submission.Upper
import Submission.Lower

/-!
# The exponents

Write the desired exponent as `1 + e`. We keep track of the identity
`(1-e)b = a` between the free vertex and edge counts of a tile. The two
bounds then meet on a single sufficiently large power.
-/

namespace Erdos571
open SimpleGraph Finset Filter Asymptotics
noncomputable section

/-- A degree exponent certified by a tile. -/
structure Cert (P : Tile) (d : ℝ) : Prop where
  ha : 0 < P.a
  hb : 0 < P.b
  ratio : (1 - d) * P.b = P.a
  upper : P.Upper d

theorem Cert.stretch {P : Tile} {d e : ℝ} (h : Cert P d) (hd : 0 ≤ d)
    (l : ℕ) (he : 0 < e) (he' : e < 1) (hstep : ((l:ℝ)+2-d) * e = 1) :
    Cert (P.stretch l) e := by
  refine ⟨?_,?_,?_,h.upper.stretch hd l he he' hstep⟩
  · rw [Tile.a_stretch]
    exact Nat.add_pos_left h.ha _
  · rw [Tile.b_stretch]
    exact Nat.add_pos_right _ h.ha
  · rw [Tile.a_stretch,Tile.b_stretch]
    push_cast
    rw [← h.ratio]
    linear_combination -(P.b:ℝ) * hstep

/-- For `0 < s < t`, the inverse rule for `e=s/t` produces the nonnegative
fraction `r/s`, with strictly smaller numerator. -/
private lemma predecessor (s t : ℕ) (hs : 0 < s) (ht : s < t) :
    ∃ l r : ℕ, r < s ∧ r+t = s*(l+2) := by
  let k := (t-1)/s
  have hk : 0 < k := Nat.div_pos (by omega) hs
  have lo : s*k ≤ t-1 := Nat.mul_div_le _ _
  have hi : t-1 < s*(k+1) := Nat.lt_mul_div_succ _ hs
  refine ⟨k-1,s*(k+1)-t,?_,?_⟩
  · rw [Nat.mul_add,Nat.mul_one]
    omega
  · rw [show k-1+2 = k+1 by omega]
    omega

theorem all_fractions (s t : ℕ) (ht : s < t) : ∃ P, Cert P ((s:ℝ)/t) := by
  induction s using Nat.strongRecOn generalizing t with
  | ind s ih =>
    by_cases h : s = 0
    · subst s
      refine ⟨Tile.seed,?_,?_,?_,?_⟩
      · rw [Tile.seed_a]; decide
      · rw [Tile.seed_b]; decide
      · simp [Tile.seed_a,Tile.seed_b]
      · simpa using Tile.seed_upper
    have hs : 0 < s := Nat.pos_of_ne_zero h
    have ht' : 0 < t := hs.trans ht
    obtain ⟨l,r,hr,hst⟩ := predecessor s t hs ht
    obtain ⟨P,hP⟩ := ih r hr s hr
    refine ⟨P.stretch l,hP.stretch (by positivity) l (by positivity) ?_ ?_⟩
    · exact (div_lt_one (by positivity : (0:ℝ) < t)).mpr (by exact_mod_cast ht)
    · have hcast : (r:ℝ)+t = s*((l:ℝ)+2) := by exact_mod_cast hst
      field_simp
      linarith

theorem all_rationals (d : ℚ) (hd : 0 ≤ d) (hd' : d < 1) :
    ∃ P, Cert P (d:ℝ) := by
  have hnum := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hd)
  have he : (d:ℝ) = (d.num.toNat:ℝ) / d.den := by
    rw [Rat.cast_def,← Int.cast_natCast d.num.toNat,hnum]
  rw [he]
  refine all_fractions _ _ ?_
  have hh : (d:ℝ) < 1 := by exact_mod_cast hd'
  rw [he,div_lt_one (by exact_mod_cast d.den_pos : (0:ℝ) < d.den)] at hh
  exact_mod_cast hh

theorem Cert.theta {d : ℝ} {P : Tile} (h : Cert P d) :
    ∃ p : ℕ, IsTheta atTop (fun n : ℕ => (extremalNumber n (P.graph p) : ℝ))
      (fun n : ℕ => (n:ℝ) ^ (1 + d)) := by
  obtain ⟨p,hp,hlo⟩ := P.lower h.ha h.hb
  obtain ⟨C,hC,hhi⟩ := h.upper p hp
  have he : 2 - (P.a:ℝ) / P.b = 1 + d := by
    have h0 : (P.b:ℝ) ≠ 0 := by exact_mod_cast h.hb.ne'
    rw [← h.ratio, mul_div_cancel_right₀ _ h0]
    ring
  refine ⟨p,isBigO_iff.mpr ⟨C,Eventually.of_forall ?_⟩,
    isBigO_iff.mpr ⟨4 * (2:ℝ)^P.a,?_⟩⟩
  · intro n
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    rw [← Fintype.card_fin n]
    apply (extremalNumber_le_iff_of_nonneg (P.graph p) (by positivity)).mpr
    intro G _ hG
    have hb := hhi G (fun ho => hG (P.occurs_iff.mp ho))
    refine le_trans ?_ hb
    rw [ec_eq]
    exact_mod_cast (show #G.edgeFinset ≤ 2 * #G.edgeFinset by omega)
  · filter_upwards [hlo] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    rwa [he] at hn

/-- Relabel the power on a finite ordinal. -/
theorem Cert.graph {d : ℝ} {P : Tile} (h : Cert P d) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n:ℝ) ^ (1+d)) := by
  obtain ⟨p,hp⟩ := h.theta
  let f := (Fintype.equivFin (P.Vert p)).symm
  let e := SimpleGraph.Iso.comap f (P.graph p)
  refine ⟨_,SimpleGraph.comap f (P.graph p),Colorable.of_hom e.toHom (P.bip p),?_⟩
  simp_rw [extremalNumber_congr_right e]
  exact hp

end
end Erdos571
