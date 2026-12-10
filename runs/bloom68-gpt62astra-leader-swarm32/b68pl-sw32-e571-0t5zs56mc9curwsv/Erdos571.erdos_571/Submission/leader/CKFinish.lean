import Submission.CKExact
import Submission.CKArithmetic

/-! The rational Turán exponent statement follows from the closed inductive class of exact templates. -/
open SimpleGraph Filter Asymptotics Fintype
namespace Erdos571.CK

/-- Transfer a real exponent written `2−a/b` to a single bipartite graph on `Fin q`. -/
theorem witness_of_exact (a b : ℕ) (h : Exact a b)
    (lower : ∀ {R I : Type} [Fintype R] [Fintype I] (T : SimpleGraph (R ⊕ I))
      [Fintype T.edgeSet], (∀ r r', ¬ T.Adj (.inl r) (.inl r')) → card I = a →
      card T.edgeSet = b → ∀ᶠ t : ℕ in atTop, (fun n : ℕ => (n : ℝ) ^ (2 - (a:ℝ)/b))
        =O[atTop] (fun n : ℕ => (extremalNumber n (Rooted.power T (Fin t)) : ℝ))) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      (fun n : ℕ => (extremalNumber n G : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ (2-(a:ℝ)/b)) := by
  classical
  obtain ⟨R,I,hfR,hfI,T,c,_,_,hc,hR,hi,he,hu⟩ := h
  obtain ⟨t,ht,htL⟩ := ((eventually_gt_atTop 0).and (lower T hR hi he)).exists
  have hbT : T.IsBipartite := ⟨⟨fun v => finTwoEquiv.symm (c v), fun hxy =>
    finTwoEquiv.symm.injective.ne (hc hxy)⟩⟩
  let H := Rooted.power T (Fin t)
  let e := Fintype.equivFin (R ⊕ Fin t × I)
  let eG := SimpleGraph.Iso.map e H
  refine ⟨_,_,Colorable.of_hom eG.symm.toHom (Rooted.isBipartite_power hbT (Fin t)),?_⟩
  simpa only [← extremalNumber_congr_right eG] using (show _ =Θ[atTop] _ from ⟨hu t ht,htL⟩)

/-- Every exponent in the formal statement of Erdős 571 has the form needed for the integer
Euclidean recursion. -/
lemma beta_eq {α : ℚ} (ha : 1 ≤ α) (hb : α < 2) :
    ∃ p q : ℕ, p < q ∧ (α : ℝ) = 1 + (p : ℝ)/q := by
  let z := α - 1
  let p := z.num.toNat
  let q := z.den
  have hz : 0 ≤ z := sub_nonneg.mpr ha
  have hz' : z < 1 := by dsimp [z]; linarith
  have hn : 0 ≤ z.num := Rat.num_nonneg.mpr hz
  have hden : 0 < (q : ℚ) := Nat.cast_pos.mpr z.pos
  have hpq : (p:ℚ)/q = z := by
    change (↑z.num.toNat : ℚ) / ↑z.den = z
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Rat.num_div_den]
  have hlt : (p : ℚ) < q := by rw [← hpq, div_lt_one hden] at hz'; exact hz'
  refine ⟨p, q, by exact_mod_cast hlt, ?_⟩
  have hpat : α = 1+(p:ℚ)/q := by rw [hpq]; dsimp [z]; ring
  rw [hpat]; push_cast; rfl

/-- Final assembly. The hypothesis `lower` is discharged by `Erdos571.Lower.power_lower`. -/
theorem closure_implies_all
    (base : ∃ b > 0, Exact b b)
    (step : ∀ a b, Exact a b → 0 < a → a ≤ b → ∀ l : ℕ,
      Exact (a+l*b) (a+(l+1)*b))
    (lower : ∀ {R I : Type} [Fintype R] [Fintype I] {a b : ℕ} (T : SimpleGraph (R ⊕ I))
      [Fintype T.edgeSet], (∀ r r', ¬ T.Adj (.inl r) (.inl r')) → card I = a → card T.edgeSet = b →
      0 < a → a ≤ b → ∀ᶠ t : ℕ in atTop, (fun n : ℕ => (n : ℝ) ^ (2 - (a:ℝ)/b))
        =O[atTop] (fun n : ℕ => (extremalNumber n (Rooted.power T (Fin t)) : ℝ))) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α hα hα'
  obtain ⟨p,q,hp,hβ⟩ := beta_eq hα hα'
  have s : ∀ a b, Exact a b → 0 < a → a ≤ b → ∀ k > 0, Exact (a+(k-1)*b) (a+k*b) := by
    intro a b he ha hab k hk
    cases k with
    | zero => cases hk
    | succ l => exact step a b he ha hab l
  obtain ⟨a,b,he,ha,hab,heq⟩ := euclid base s p q hp
  have hb : 0 < b := ha.trans_le hab
  have hq : 0 < q := Nat.zero_lt_of_lt hp
  have hR : ((q:ℝ)-p) * b = q*a := by
    have hh := congrArg (fun v : ℕ => (v : ℝ)) heq
    simpa only [Nat.cast_mul, Nat.cast_sub hp.le] using hh
  have hαexp : (α:ℝ) = 2 - (a:ℝ)/b := by
    rw [hβ]
    field_simp
    nlinarith
  rw [hαexp]
  exact witness_of_exact a b he (fun T _ hR hI hE => lower T hR hI hE ha hab)

end Erdos571.CK
