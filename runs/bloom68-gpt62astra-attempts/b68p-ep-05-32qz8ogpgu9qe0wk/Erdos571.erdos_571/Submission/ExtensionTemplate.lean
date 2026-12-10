import Submission.Common

/-! The length `n+1` subdivision with one new root for each old side. -/
namespace Ex571.Extension
noncomputable section

abbrev Root (T : Tpl) := T.R ⊕ Bool
abbrev Free (T : Tpl) (n : ℕ) := T.I ⊕ (T.E × Fin n)
abbrev Vertex (T : Tpl) (n : ℕ) := Root T ⊕ Free T n
abbrev Edge (T : Tpl) (n : ℕ) := (T.E × Fin (n+1)) ⊕ T.I

variable {T : Tpl} {n : ℕ}

def old : T.R ⊕ T.I → Vertex T n
  | .inl r => .inl (.inl r)
  | .inr x => .inr (.inl x)
def cap (b : Bool) : Vertex T n := .inl (.inr b)
def inside (e : T.E) (l : Fin n) : Vertex T n := .inr (.inr (e,l))

theorem old_inj : Function.Injective (old (T := T) (n := n)) := by
  rintro (r|x) (s|y) h <;> simp_all [old]
@[simp] theorem old_right (v : T.R ⊕ T.I) : (old (n := n) v).isRight = v.isRight := by
  cases v <;> rfl

def parity : ℕ → Bool
  | 0 => false
  | j+1 => !(parity j)

def side (n : ℕ) (b : Bool) : Bool := if b then parity (n+1) else false

def color : Vertex T n → Bool
  | .inl (.inl r) => side n (T.col (.inl r))
  | .inl (.inr b) => !(side n b)
  | .inr (.inl x) => side n (T.col (.inr x))
  | .inr (.inr p) => parity (p.2.val+1)

@[simp] theorem color_old (v : T.R ⊕ T.I) : color (old (n := n) v) = side n (T.col v) := by
  cases v <;> rfl

/-- Position `j` on the private path of `e`, starting at its old low endpoint. -/
def pt (n : ℕ) (e : T.E) (j : ℕ) : Vertex T n :=
  if hz : j = 0 then old (T.lo e)
  else if hj : j ≤ n then inside e ⟨j-1, by omega⟩ else old (T.hi e)

@[simp] theorem pt_zero (e : T.E) : pt n e 0 = old (T.lo e) := by simp [pt]
@[simp] theorem pt_last (e : T.E) : pt n e (n+1) = old (T.hi e) := by simp [pt]
@[simp] theorem pt_mid (e : T.E) (j : Fin n) : pt n e (j.val+1) = inside e j := by
  simp [pt, j.isLt]

theorem color_pt (e : T.E) (j : ℕ) (hj : j ≤ n+1) : color (pt n e j) = parity j := by
  by_cases hz : j = 0
  · subst j; simp [T.clo, side, parity]
  by_cases h : j ≤ n
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
    rw [show pt n e (d+1) = inside e ⟨d, by omega⟩ from pt_mid e ⟨d, by omega⟩]; rfl
  · obtain rfl : j = n+1 := by omega
    simp [T.chi, side]

def src : Edge T n → Vertex T n
  | .inl (e,j) => pt n e j.val
  | .inr x => cap (T.col (.inr x))
def dst : Edge T n → Vertex T n
  | .inl (e,j) => pt n e (j.val+1)
  | .inr x => old (.inr x)

theorem flip_color (z : Edge T n) : color (dst z) = !(color (src z)) := by
  rcases z with ⟨e,j⟩|x
  · change color (pt n e (j.val+1)) = !(color (pt n e j.val))
    rw [color_pt e _ (by omega), color_pt e _ (by omega)]; rfl
  · change side n (T.col (.inr x)) = !(!(side n (T.col (.inr x))))
    simp

def low (z : Edge T n) := if color (src z) then dst z else src z
def high (z : Edge T n) := if color (src z) then src z else dst z

private theorem raw_touch (z : Edge T n) : (src z).isRight = true ∨ (dst z).isRight = true := by
  rcases z with ⟨e,j⟩|x
  · change (pt n e j.val).isRight = true ∨ (pt n e (j.val+1)).isRight = true
    by_cases hz : j.val = 0
    · rw [hz, pt_zero]; cases n with
      | zero => simpa using T.touched e
      | succ d => right; rw [show pt (d+1) e 1 = inside e ⟨0, by omega⟩ from pt_mid e ⟨0, by omega⟩]; rfl
    · left; simp [pt, hz, show j.val ≤ n by omega, inside]
  · right; rfl

/-- A coordinate which distinguishes forward steps from backward steps, even
when different paths share old vertices. -/
private def pos : Vertex T n → ℕ
  | .inl (.inl r) => if T.col (.inl r) then n+1 else 0
  | .inl (.inr _) => 0
  | .inr (.inl x) => if T.col (.inr x) then n+1 else 0
  | .inr (.inr (_,j)) => j.val+1

private theorem pos_old (v : T.R ⊕ T.I) : pos (old (n := n) v) = if T.col v then n+1 else 0 := by
  cases v <;> rfl
private theorem pos_pt (e : T.E) (j : ℕ) (hj : j ≤ n+1) : pos (pt n e j) = j := by
  by_cases hz : j = 0
  · subst j; simp [pos_old, T.clo]
  by_cases h : j ≤ n
  · simpa [pt, hz, h, inside, pos] using (show j-1+1 = j by omega)
  · obtain rfl : j = n+1 := by omega
    simp [pos_old, T.chi]

private theorem pt_ne_cap (e : T.E) (j : ℕ) (b : Bool) : pt n e j ≠ cap b := by
  have h (v : T.R ⊕ T.I) : old (n := n) v ≠ cap b := by cases v <;> simp [old, cap]
  unfold pt; split <;> try apply h
  split <;> first | apply h | simp [cap, inside]

private theorem step_eq {e f : T.E} (j : Fin (n+1))
    (h₀ : pt n e j.val = pt n f j.val) (h₁ : pt n e (j.val+1) = pt n f (j.val+1)) : e = f := by
  by_cases hz : j.val = 0
  · rw [hz, pt_zero, pt_zero] at h₀
    rw [hz] at h₁
    cases n with
    | zero => exact T.uniq (Prod.ext (old_inj (by simpa using h₀)) (old_inj (by simpa using h₁)))
    | succ d => simpa [pt, inside] using h₁
  · simpa [pt, hz, show j.val ≤ n by omega, inside] using h₀

private theorem raw_unique (x y : Edge T n)
    (h : (src x = src y ∧ dst x = dst y) ∨ (src x = dst y ∧ dst x = src y)) : x = y := by
  rcases x with ⟨e,j⟩|x <;> rcases y with ⟨f,l⟩|y
  · simp only [src, dst] at h
    rcases h with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · have hj := congrArg pos h₀
      rw [pos_pt _ _ (by omega), pos_pt _ _ (by omega)] at hj
      obtain rfl : j = l := Fin.ext hj
      rw [step_eq j h₀ h₁]
    · have hj := congrArg pos h₀; have hl := congrArg pos h₁
      rw [pos_pt _ _ (by omega), pos_pt _ _ (by omega)] at hj hl
      omega
  · rcases h with ⟨h,_⟩ | ⟨_,h⟩ <;> exact (pt_ne_cap _ _ _ h).elim
  · rcases h with ⟨h,_⟩ | ⟨h,_⟩ <;> exact (pt_ne_cap _ _ _ h.symm).elim
  · rcases h with ⟨_,h⟩ | ⟨h,_⟩
    · simpa [dst, old] using h
    · simp [src, dst, cap, old] at h

/-- Subdivide every edge into `n+1` steps, and attach the two new roots to the
old *free* vertices of their respective sides. No assumption on isolated vertices. -/
def template (T : Tpl) (n : ℕ) : Tpl where
  R := Root T
  I := Free T n
  E := Edge T n
  lo := low
  hi := high
  col := color
  clo z := by cases hc : color (src z) <;> simp [low, hc, flip_color]
  chi z := by cases hc : color (src z) <;> simp [high, hc, flip_color]
  uniq := by
    intro x y h
    have h₀ := congrArg Prod.fst h; have h₁ := congrArg Prod.snd h
    apply raw_unique
    cases hx : color (src x) <;> cases hy : color (src y) <;>
      simp only [low, high, hx, hy, Bool.false_eq_true, if_false, if_true] at h₀ h₁ <;>
      tauto
  touched z := by
    cases hc : color (src z) <;> simp [low, high, hc, raw_touch, or_comm (a := (dst z).isRight = true)]

@[simp] theorem template_a (T : Tpl) (n : ℕ) : (template T n).a = T.a + n*T.b := by
  change Fintype.card (T.I ⊕ (T.E × Fin n)) = _
  simp [Nat.mul_comm]
@[simp] theorem template_b (T : Tpl) (n : ℕ) : (template T n).b = (n+1)*T.b + T.a := by
  change Fintype.card ((T.E × Fin (n+1)) ⊕ T.I) = _
  simp [Nat.mul_comm]

end
end Ex571.Extension
