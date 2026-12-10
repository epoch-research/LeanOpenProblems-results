import Submission.Proof.MixedMinorNorm

/-! # Four sheets and the degree-96 test

Singleton and pair coefficients are packed in the square-free basis of four
successive quadratic algebras. This keeps the potentially enormous norm
polynomial out of the elaborator (and out of the hypotheses).
-/
namespace MixedMinor
noncomputable section

structure Stage (K I R : Type*) [Field K] [CommRing R] (n : ℕ) (d : ℤ) where
  f : Filtration R
  v : I → R →+* K
  q : Fin n → R
  g : I → Fin n → K
  branches : ∀ i j, g i j ^ 2 = v i (q j)
  bound : ∀ j, f.B 4 (q j)
  indep : Independent q
  sep : Separates f v d

variable {K I R : Type*} [Field K] [CommRing R] [IsDomain R] [CharZero R]

def Stage.up {n : ℕ} {d : ℤ} (s : Stage K I R (n+1) (d+d)) :
    Stage K I (Quad (s.q 0)) n d where
  f := s.f.lift (s.bound 0)
  v i := rootEval (s.v i) (s.g i 0) (s.branches i 0)
  q j := algebraMap R _ (s.q j.succ)
  g i j := s.g i j.succ
  branches i j := by change _ = s.v i (s.q j.succ) + _ * s.v i 0; simpa using s.branches i j.succ
  bound j := ⟨s.bound j.succ, s.f.zero _⟩
  indep := s.indep.next
  sep := s.sep.up s.indep.head (s.bound 0) _ (fun i ↦ s.branches i 0)

/-- The degree-six mixed minor has only one- and two-root terms. No
assumption of sign independence is made about the evaluated turns. -/
theorem separate_four (s : Stage K I R 4 96) (l : Fin 4 → R) (b : Fin 4 → Fin 4 → R)
    (hl : ∀ j, s.f.B 4 (l j)) (hb : ∀ j k, s.f.B 2 (b j k))
    (he : ∀ i, let v := s.v i; let g := s.g i
      g 0 * v (l 0) + g 1 * v (l 1) + g 2 * v (l 2) + g 3 * v (l 3) +
      g 0 * g 1 * v (b 0 1) + g 0 * g 2 * v (b 0 2) + g 0 * g 3 * v (b 0 3) +
      g 1 * g 2 * v (b 1 2) + g 1 * g 3 * v (b 1 3) + g 2 * g 3 * v (b 2 3) = 0) :
    (l 0 = 0 ∧ l 1 = 0 ∧ l 2 = 0 ∧ l 3 = 0) ∧ b 0 1 = 0 ∧ b 0 2 = 0 ∧ b 0 3 = 0 := by
  let s₁ := s.up (d := 48)
  let _ := quad_domain s.indep.head
  let s₂ := s₁.up (d := 24)
  let _ := quad_domain s₁.indep.head
  let s₃ := s₂.up (d := 12)
  let _ := quad_domain s₂.indep.head
  let s₄ := s₃.up (d := 6)
  let p : Quad (s₃.q 0) :=
    ⟨⟨⟨⟨0,l 0⟩,⟨l 1,b 0 1⟩⟩,⟨⟨l 2,b 0 2⟩,⟨b 1 2,0⟩⟩⟩,
      ⟨⟨⟨l 3,b 0 3⟩,⟨b 1 3,0⟩⟩,⟨⟨b 2 3,0⟩,⟨0,0⟩⟩⟩⟩
  have hp : s₄.f.B 6 p := by
    repeat' first | exact hl _ | exact hb _ _ | exact s.f.zero _ | constructor
  have hz := s₄.sep p hp (fun i ↦ by
    change (s.v i 0 + s.g i 0 * s.v i (l 0) + s.g i 1 * (s.v i (l 1) + s.g i 0 * s.v i (b 0 1)) +
      s.g i 2 * (s.v i (l 2) + s.g i 0 * s.v i (b 0 2) + s.g i 1 * (s.v i (b 1 2) + s.g i 0 * s.v i 0)) +
      s.g i 3 * (s.v i (l 3) + s.g i 0 * s.v i (b 0 3) + s.g i 1 * (s.v i (b 1 3) + s.g i 0 * s.v i 0) +
      s.g i 2 * (s.v i (b 2 3) + s.g i 0 * s.v i 0 + s.g i 1 * (s.v i 0 + s.g i 0 * s.v i 0)))) = 0
    simp only [map_zero, mul_zero, add_zero, zero_add]
    linear_combination he i)
  have proj (f : Quad (s₃.q 0) → R) := congrArg f hz
  exact ⟨⟨proj (·.re.re.re.im),proj (·.re.re.im.re),proj (·.re.im.re.re),proj (·.im.re.re.re)⟩,
    proj (·.re.re.im.im),proj (·.re.im.re.im),proj (·.im.re.re.im)⟩

end
end MixedMinor
