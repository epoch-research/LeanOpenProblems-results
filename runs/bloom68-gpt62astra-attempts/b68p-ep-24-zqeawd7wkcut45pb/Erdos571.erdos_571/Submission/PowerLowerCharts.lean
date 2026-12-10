import Submission.PolynomialCore

/-! Uniform interpolation certificates for clean rooted powers. The finite family of
charts below allows *all* coordinate projections from the scalar slots. In particular
it allows the host-side orientation to vary from edge to edge and copy to copy. -/

namespace E571.PowerLower
noncomputable section
open MvPolynomial CleanPowerLowerCore
open scoped Classical

/-- A coefficient is indexed by slope, output coordinate, and exponent. -/
abbrev Coeff (I : Type) (n m : ℕ) := Fin n × I × Fin m

/-- The scalar projection of a key at one of the integer slopes. -/
def moment {K : Type} [CommSemiring K] {d : ℕ} (v : Fin d → K) (l : ℕ) : K :=
  ∑ j, v j * (l : K) ^ (j : ℕ)

/-- The sampling function on keys. The order of the factors agrees with `mulVec`. -/
def sample {K I : Type} [CommSemiring K] {n m d : ℕ} (c : Coeff I n m → K)
    (v : Fin d → K) (i : I) : K :=
  ∑ l : Fin n, ∑ k : Fin m, moment v l.val ^ k.val * c (l,i,k)

private abbrev Off (I : Type) {n : ℕ} (l : Fin n) (m : ℕ) :=
  {q : Fin n // q ≠ l} × I × Fin m

/-- Injection from the chart's output slots into the common coefficient/marker slots. -/
private def slotMap {I : Type} {n m t : ℕ} (l : Fin n) :
    (I × Fin m) ⊕ (Off I l m ⊕ Fin t) → Coeff I n m ⊕ Fin t
  | .inl ik => .inl (l,ik)
  | .inr (.inl o) => .inl (o.1.val,o.2)
  | .inr (.inr s) => .inr s

private theorem slotMap_injective {I : Type} {n m t : ℕ} (l : Fin n) :
    Function.Injective (slotMap (I := I) (m := m) (t := t) l) := by
  rintro (ik | ⟨⟨⟨q,hq⟩,jk⟩ | s⟩) (ik' | ⟨⟨⟨q',hq'⟩,jk'⟩ | s'⟩) h <;>
    simp_all [slotMap, eq_comm] <;> tauto

/-- One chart: select a slope `l`, and specify (via `key`, `out`, `mark`) which
scalar slot each key coordinate, prescribed output and marker comes from. -/
private theorem oneChart {I S : Type} [Fintype I] [Fintype S] {n m d t : ℕ}
    (hsize : Fintype.card S + 1 < Fintype.card I * m + t)
    (l : Fin n) (key : Fin m → Fin d → S) (out : Fin m → I → S) (mark : Fin t → S) :
    ∃ P : MvPolynomial (Coeff I n m ⊕ Fin t) ℤ, P ≠ 0 ∧
      ∀ (K : Type) [Field K] (c : Coeff I n m → K) (x : S → K),
        Function.Injective (fun e => moment (x ∘ key e) l.val) →
        (∀ e i, sample c (x ∘ key e) i = x (out e i)) →
        aeval (Sum.elim c (x ∘ mark)) P = 0 := by
  classical
  let A := S ⊕ Off I l m
  let O := Off I l m ⊕ Fin t
  let f (e : Fin m) (q : Fin n) : MvPolynomial A ℤ :=
    moment (fun j => X (Sum.inl (key e j))) q.val
  let y (i : I) (e : Fin m) : MvPolynomial A ℤ :=
    X (.inl (out e i)) - ∑ q : {q : Fin n // q ≠ l}, ∑ k : Fin m,
      (f e q.val) ^ k.val * X (.inr (q,i,k))
  let marks : O → MvPolynomial A ℤ := Sum.elim (fun o => X (.inr o)) (fun s => X (.inl (mark s)))
  have hc : Fintype.card A + 1 < Fintype.card I * m + Fintype.card O := by
    simp only [A, O, Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨T, hT, hzero⟩ := interpolateChart (fun e => f e l) y marks hc
  refine ⟨rename (slotMap l) T, ?_, ?_⟩
  · intro he
    apply hT
    apply rename_injective _ (slotMap_injective l)
    rwa [map_zero]
  · intro K _ c x hsep hedge
    let u : A → K := Sum.elim x (fun o => c (o.1.val,o.2))
    have hf (e : Fin m) (q : Fin n) : aeval u (f e q) = moment (x ∘ key e) q.val := by
      simp [f, moment, u]
    have heq (i : I) : (Matrix.vandermonde (fun e => aeval u (f e l))).mulVec
        (fun k => c (l,i,k)) = fun e => aeval u (y i e) := by
      funext e
      simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, y, map_sub, aeval_X,
        map_sum, map_mul, map_pow, hf]
      change (∑ k : Fin m, moment (x ∘ key e) l.val ^ k.val * c (l,i,k)) =
        x (out e i) - ∑ q : {q : Fin n // q ≠ l}, ∑ k : Fin m,
          moment (x ∘ key e) q.val.val ^ k.val * c (q.val,i,k)
      rw [eq_sub_iff_add_eq, ← hedge e i]
      exact (Fintype.sum_eq_add_sum_subtype_ne (fun q : Fin n =>
        ∑ k : Fin m, moment (x ∘ key e) q.val ^ k.val * c (q,i,k)) l).symm
    have hz := hzero K u (fun i k => c (l,i,k)) (by simpa only [hf] using hsep) heq
    rw [aeval_rename]
    convert hz using 3
    funext z
    rcases z with ik | o | s <;> simp [slotMap, marks, u, Function.comp_def]

/-- A uniform certificate over all large prime fields. `S` indexes all scalar
vertex parameters. No pattern or orientation needs to be chosen before the
coefficients or the degree bound. -/
theorem goodCoefficients (I S : Type) [Fintype I] [Fintype S] (n m d t : ℕ)
    (hlen : m * (m*d) < n) (hsize : Fintype.card S + 1 < Fintype.card I * m + t) :
    ∃ (c : Coeff I n m → ℤ) (N D : ℕ), ∀ p > N, ∀ [Fact p.Prime],
      ∃ Q : MvPolynomial (Fin t) (ZMod p), Q ≠ 0 ∧ (Q * diag t).totalDegree ≤ D ∧
        ∀ (key : Fin m → Fin d → S) (out : Fin m → I → S) (mark : Fin t → S) (x : S → ZMod p),
          Function.Injective (fun e => x ∘ key e) →
          (∀ e i, sample (fun k => (c k : ZMod p)) (x ∘ key e) i = x (out e i)) →
          eval (x ∘ mark) Q = 0 := by
  classical
  let W := Fin n × (Fin m → Fin d → S) × (Fin m → I → S) × (Fin t → S)
  choose T hn hz using fun w : W => oneChart hsize w.1 w.2.1 w.2.2.1 w.2.2.2
  let P := ∏ w : W, T w
  obtain ⟨c,N,D,h⟩ := uniformSpecialization P (Finset.prod_ne_zero_iff.mpr (fun w _ => hn w))
  refine ⟨c, max N n, D, ?_⟩
  intro p hp hp'
  obtain ⟨Q,hQ,hdeg,heval⟩ := h p ((le_max_left _ _).trans_lt hp)
  refine ⟨Q,hQ,hdeg,?_⟩
  intro key out mark x hinj hedge
  let s (l : Fin n) : ZMod p := (l.val : ZMod p)
  have hs : Function.Injective s := by
    intro i j he
    have hnp : n < p := (le_max_right _ _).trans_lt hp
    exact Fin.ext (by simpa only [s, ZMod.val_natCast_of_lt (i.isLt.trans hnp),
      ZMod.val_natCast_of_lt (j.isLt.trans hnp)] using congrArg ZMod.val he)
  obtain ⟨l,hl⟩ := separatingSlope s hs (by simpa using hlen) (fun e => x ∘ key e) hinj
  rw [heval, show P = ∏ w : W, T w from rfl, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ ((l,key,out,mark) : W))
    (hz (l,key,out,mark) (ZMod p) (fun k => (c k : ZMod p)) x hl hedge)

/-- A packing bound for marked vertices whose coordinates are injective on each
of the two tags. The relation may be used on *all* ordered clean subfamilies. -/
theorem boundedTaggedLabels {A J K : Type} [Fintype A] [Fintype J] [Field K] {t : ℕ}
    (Q : MvPolynomial (Fin t) K) (hQ : Q ≠ 0) (tag : A → Bool) (x : A → J → K)
    (hx : ∀ a b, tag a = tag b → x a = x b → a = b)
    (hz : ∀ j (idx : Fin t ↪ A), eval (fun s => x (idx s) j) Q = 0) :
    Fintype.card A ≤ 2 * (Q * diag t).totalDegree ^ Fintype.card J := by
  classical
  let e := (Fintype.equivFin J).symm
  have hb (b : Bool) : Fintype.card {a // tag a = b} ≤ (Q * diag t).totalDegree ^ Fintype.card J := by
    let f (a : {a // tag a = b}) := x a.val ∘ e
    apply boundedLabels Q hQ f
    · intro a a' h
      apply Subtype.ext
      apply hx _ _ (a.prop.trans a'.prop.symm)
      funext j
      simpa [f, e] using congrFun h (Fintype.equivFin J j)
    · intro j idx
      exact hz (e j) (idx.trans (Function.Embedding.subtype _))
  calc
    Fintype.card A = ∑ b : Bool, Fintype.card {a // tag a = b} := by
      rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv tag).symm
    _ ≤ ∑ _ : Bool, (Q * diag t).totalDegree ^ Fintype.card J := Finset.sum_le_sum fun b _ => hb b
    _ = _ := by simp [two_mul]

end
end E571.PowerLower
