import Submission.NestedChord
noncomputable section
namespace HN.Chord
open Complex Finset
open scoped BigOperators

private def ang (t : ℚ) : ℂ := Complex.exp ((Real.arccos (t:ℝ) : ℂ) * Complex.I)
private lemma kang (t : ℚ) (lo : -1≤t) (hi:t≤1) : (ang t).re = (t:ℝ) := by
  simpa [ang,Complex.exp_mul_I, ← Complex.ofReal_cos] using Real.cos_arccos (by exact_mod_cast lo : -1 ≤ (t:ℝ)) (by exact_mod_cast hi : (t:ℝ) ≤ 1)
private lemma nang (t : ℚ) : ‖ang t‖=1 := by simp [ang]

private lemma chord_identity (t : ℚ) (j k : ℕ) : ang t ^ (2*j) - ang t ^ (2*k) =
    ang t ^ (j+k) * (Complex.I * (w t ((j:ℤ) - (k:ℤ)) : ℂ)) := by
  let θ : ℂ := Real.arccos (t:ℝ)
  have h (s : ℂ) : Complex.I * (2 * Complex.sin s) = Complex.exp (s * Complex.I) - Complex.exp (-s * Complex.I) := by
    rw [Complex.sin]
    have hI := Complex.I_mul_I
    linear_combination (norm := ring_nf) (Complex.exp (-s * Complex.I) - Complex.exp (s*Complex.I)) * hI
  simp only [ang,w, ← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_sin, Complex.ofReal_intCast, Int.cast_sub, Int.cast_natCast, Complex.ofReal_ofNat]
  change Complex.exp (_*(θ*Complex.I)) - Complex.exp (_*(θ*Complex.I)) = Complex.exp (_*(θ*Complex.I)) * (Complex.I * (2*Complex.sin (_*θ)))
  rw [h,mul_sub,←Complex.exp_add,←Complex.exp_add]
  push_cast
  congr 2 <;> ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
lemma radial_cauchy (T : ℂ → H ≃ₗᵢ[ℝ] H) (Tadd : ∀ x y v, T (x+y) v = T x (T y v))
    (Tzero : ∀ v, T 0 v = v) (b : H)
    (hrot : ∀ (u:ℂ), ‖u‖=1 → (∃ q : ℚ,u.re=(q:ℝ)) → ∀ z : ℂ,
      inner ℝ b (T (u*z) b) = inner ℝ b (T z b))
    (N : ℕ) (hN : 0<N) (t:ℚ) (lo : -1≤t) (hi:t≤1) (s : ℝ) :
    (inner ℝ b (T (s:ℂ) b))^2 ≤ inner ℝ b (T 0 b) * av
         (fun p : Fin N × Fin N => inner ℝ b (T ((s * w t (diff p) : ℝ) : ℂ) b)) := by
  let f := fun z : ℂ => inner ℝ b (T z b)
  have hI (z:ℂ) : f (Complex.I*z)=f z := hrot Complex.I (by simp) ⟨0,by simp⟩ z
  have hw (n:ℕ) (z:ℂ) : f (ang t^n * z)=f z := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc,show f (ang t*(ang t^n*z))=f (ang t^n*z) from hrot _ (nang t) ⟨t,kang t lo hi⟩ _ , ih]
  let z : Fin N → ℂ := fun j => ang t ^ (2*j.val) * (s:ℂ)
  let X : Fin N → H := fun j => T (z j) b
  have hx (j k : Fin N) : inner ℝ (X j) (X k) = f ((s * w t (diff (j,k)) : ℝ):ℂ) := by
    have hsub : T (z k) (T (z j-z k) b) = X j := by rw [←Tadd]; congr 2 <;> abel
    calc inner ℝ (X j) (X k) = inner ℝ (T (z k) (T (z j - z k) b)) (T (z k) b) := by rw [hsub]
         _ = inner ℝ (T (z j-z k) b) b := (T _).inner_map_map _ _
         _ = f (z j-z k) := real_inner_comm _ _
         _ = _ := by
           change f (ang t^(2*j.val)*(s:ℂ) - ang t^(2*k.val)*(s:ℂ)) = _
           rw [←sub_mul,chord_identity]; push_cast; rw [mul_assoc, hw, mul_assoc, hI]; simp [diff,mul_comm]
  have hb (j : Fin N) : inner ℝ b (X j)=f s := hw _ _
  have hc := real_inner_mul_inner_self_le b (∑ j, X j)
  rw [inner_sum,sum_inner] at hc
  simp_rw [inner_sum, hx, hb] at hc
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  change (f s)^2 ≤ inner ℝ b (T 0 b) * av (fun p : Fin N × Fin N => f _)
  rw [Tzero,av,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul, ←mul_div_assoc,le_div_iff₀ (by positivity)]
  convert hc using 1 <;> first | rfl | ring

/-- A rotation-symmetric real Hilbert coefficient vanishes at a radius if its rational
line is polynomially cancelling in a bounded rational interval. -/
theorem hilbert_vanish (T : ℂ → H ≃ₗᵢ[ℝ] H) (Tadd : ∀ x y v, T (x+y) v = T x (T y v))
    (Tzero : ∀ v, T 0 v = v) (b : H)
    (hrot : ∀ (u:ℂ), ‖u‖=1 → (∃q:ℚ,u.re=(q:ℝ)) → ∀z:ℂ,
      inner ℝ b (T (u*z) b) = inner ℝ b (T z b))
    (r : ℝ) (M : ℕ → (ℚ → ℝ) →ₗ[ℝ] ℝ)
    (hM : ∀ n (f g : ℚ → ℝ), (∀ t, -1 ≤ t → t ≤ 1 → f t ≤ g t) → M n f ≤ M n g)
    (hconst : ∀ n (c : ℝ), M n (fun _ => c) = c)
    (hweyl : ∀ P : Polynomial ℚ, 0 < P.natDegree →
      Filter.Tendsto (fun n => M n (fun t => inner ℝ b (T ((r * ((P.eval t : ℚ):ℝ) : ℝ):ℂ) b))) Filter.atTop (nhds 0)) :
    inner ℝ b (T (r:ℂ) b) = 0 := by
  apply nested_vanish _ r M hM hconst hweyl
  · simpa only [Complex.ofReal_zero, Tzero] using (real_inner_self_nonneg (x:=b))
  · intro N hN t lo hi s _
    simpa using radial_cauchy T Tadd Tzero b hrot N hN t lo hi s

end HN.Chord