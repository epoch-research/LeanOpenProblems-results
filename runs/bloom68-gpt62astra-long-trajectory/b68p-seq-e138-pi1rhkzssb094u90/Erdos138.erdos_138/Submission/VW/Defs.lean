import FormalConjecturesUtil

/-! Coordinates and names of finite arithmetic packets. -/
namespace VW

abbrev Vec (h : ℕ) := Fin h → ℕ
abbrev Key (h : ℕ) := Vec h × Vec h × (Fin h → Finset ℝ)

noncomputable def bin (q : ℕ) (x : ℝ) : ℕ := ⌊(q : ℝ) * Int.fract x⌋₊

noncomputable def cut (B : Finset ℝ) (x : ℝ) : Finset ℝ :=
  B.filter (fun b ↦ b ≤ Int.fract x)

noncomputable def phase (p M n i : ℕ) : ℝ := ((M*n : ℕ) : ℝ) / (p:ℝ)^i

noncomputable def chart (h p M q n : ℕ) : Vec h := fun i ↦ bin q (phase p M n (i.val+1))

noncomputable def key (h p L R Q : ℕ) (B : Finset ℝ) (n : ℕ) : Key h :=
  (chart h p 1 Q n, chart h p L R n, fun i ↦ cut B (phase p L n (i.val+1)))

noncomputable def digit (h p L n : ℕ) : Fin h → ZMod p := fun i ↦ ((L*n / p^i.val : ℕ) : ZMod p)

def packet {α : Type*} (f : ℕ → α) (k a d : ℕ) : Fin k → α := fun t ↦ f (a+t.val*d)

def params (k N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range N) ×ˢ (Finset.range N)).filter (fun w ↦ 0 < w.2 ∧ w.1+(k-1)*w.2<N)

noncomputable def names {α : Type*} (f : ℕ → α) (k N : ℕ) : Finset (Fin k → α) := by
  classical exact (params k N).image (fun w ↦ packet f k w.1 w.2)

noncomputable def occ {α : Type*} {k : ℕ} (w : Fin k → α) (x : α) : ℕ := by
  classical exact (Finset.univ.filter (fun t ↦ w t = x)).card

end VW
