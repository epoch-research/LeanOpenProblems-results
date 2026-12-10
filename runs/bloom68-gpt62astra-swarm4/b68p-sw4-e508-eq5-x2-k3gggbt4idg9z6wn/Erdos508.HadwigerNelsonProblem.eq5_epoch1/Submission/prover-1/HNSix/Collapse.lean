import Submission.HNSix.Lens
import Submission.HNSix.RawMesh

/-! Compress a clustered perimeter chain at each actual center onto its five named hues.
The pushforward is exact on all nonzero coefficients, not just on their supports. -/
namespace HNSix.Degree
noncomputable section
open Set
open scoped Classical

variable {I : Type*} [Fintype I] {K : I → Set ℂ} {hue : I → H} {p : I → ℂ} {W : ℂ → H → H → Prop}

/-- The one incident cluster of a hue, if present. -/
def locate (K : I → Set ℂ) (hue : I → H) (x : ℂ) (a : H) : Option I :=
  if h : ∃ i, x ∈ K i ∧ hue i = a then some h.choose else none

def AtMostOne (K : I → Set ℂ) (hue : I → H) := ∀ x, ∀ i j, x ∈ K i → x ∈ K j → hue i = hue j → i = j

lemma locate_spec {x : ℂ} {a : H} {i : I} (h : locate K hue x a = some i) : x ∈ K i ∧ hue i = a := by
  unfold locate at h; split at h
  next hp => cases h; exact hp.choose_spec
  next => contradiction

lemma locate_inc (uniq : AtMostOne K hue) {x : ℂ} {i : I} (hi : x ∈ K i) : locate K hue x (hue i) = some i := by
  have h : ∃ j, x ∈ K j ∧ hue j = hue i := ⟨i,hi,rfl⟩
  simpa [locate,h] using congrArg some (uniq x _ i h.choose_spec.1 hi h.choose_spec.2)

def lift (K : I → Set ℂ) (hue : I → H) (x : ℂ) (f : I → Bit) (a : H) : Bit :=
  match locate K hue x a with
  | some i => f i | none => 0

lemma sum_lift (uniq : AtMostOne K hue) {x : ℂ} (f : I → Bit) (hs : ∀ i, f i ≠ 0 → x ∈ K i) :
    ∑ a, lift K hue x f a = ∑ i, f i := by
  symm
  apply Finset.sum_bij_ne_zero (fun i _ _ => hue i) (by simp)
  · intro i _ hi j _ hj hij; exact uniq x i j (hs i hi) (hs j hj) hij
  · intro a _ h
    cases hl : locate K hue x a with
    | none => simp [lift,hl] at h
    | some i => exact ⟨i,Finset.mem_univ _,by simpa [lift,hl] using h,(locate_spec hl).2⟩
  · intro i _ hi; simp [lift,locate_inc uniq (hs i hi)]

def lift2 (K : I → Set ℂ) (hue : I → H) (x : ℂ) (f : I → I → Bit) (a b : H) : Bit :=
  lift K hue x (fun i => lift K hue x (f i) b) a

lemma lift2_row (uniq : AtMostOne K hue) {x : ℂ} (f : I → I → Bit)
    (hs : ∀ i j, f i j ≠ 0 → x ∈ K i ∧ x ∈ K j) (a : H) :
    ∑ b, lift2 K hue x f a b = lift K hue x (fun i => ∑ j, f i j) a := by
  cases hl : locate K hue x a with
  | none => simp [lift2,lift,hl]
  | some i => simpa only [lift2,lift,hl] using sum_lift uniq (f i) fun j h => (hs i j h).2

lemma sum_lift2 (uniq : AtMostOne K hue) {x : ℂ} (f : I → I → Bit)
    (hs : ∀ i j, f i j ≠ 0 → x ∈ K i ∧ x ∈ K j) :
    ∑ a, ∑ b, lift2 K hue x f a b = ∑ i, ∑ j, f i j := by
  simp_rw [lift2_row uniq f hs]
  apply sum_lift uniq
  intro i h; obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h; exact (hs i j hj).1

def position (K : I → Set ℂ) (hue : I → H) (p : I → ℂ) (x : ℂ) (a : H) :=
  match locate K hue x a with
  | some i => p i | none => x

variable (m : RawMesh I K hue p W)
def RawMesh.edge (x : ℂ) := lift2 K hue x (m.raw x)

lemma RawMesh.edge_spec {x a b} (h : m.edge x a b ≠ 0) :
    ∃ i j, x ∈ K i ∧ x ∈ K j ∧ hue i = a ∧ hue j = b ∧ m.raw x i j ≠ 0 ∧
      position K hue p x a = p i ∧ position K hue p x b = p j := by
  cases ha : locate K hue x a with
  | none => simp [RawMesh.edge,lift2,lift,ha] at h
  | some i => cases hb : locate K hue x b with
    | none => simp [RawMesh.edge,lift2,lift,ha,hb] at h
    | some j =>
      refine ⟨i,j,(locate_spec ha).1,(locate_spec hb).1,(locate_spec ha).2,(locate_spec hb).2,?_,?_,?_⟩
      · simpa [RawMesh.edge,lift2,lift,ha,hb] using h
      · simp [position,ha]
      · simp [position,hb]

lemma RawMesh.edge_inc (uniq : AtMostOne K hue) {x i j} (hi : x ∈ K i) (hj : x ∈ K j) :
    m.edge x (hue i) (hue j) = m.raw x i j := by
  simp [RawMesh.edge,lift2,lift,locate_inc uniq hi,locate_inc uniq hj]

lemma RawMesh.edge_symm (x a b) : m.edge x a b = m.edge x b a := by
  cases ha : locate K hue x a <;> cases hb : locate K hue x b <;> simp [RawMesh.edge,lift2,lift,ha,hb,m.symm]
lemma RawMesh.edge_diag (x a) : m.edge x a a = 0 := by
  cases ha : locate K hue x a <;> simp [RawMesh.edge,lift2,lift,ha,m.diag]
lemma RawMesh.edge_even (uniq : AtMostOne K hue) {x} (hx : x ∈ m.marks) (a : H) : ∑ b, m.edge x a b = 0 := by
  unfold RawMesh.edge; rw [lift2_row uniq _ (m.incident x hx)]
  cases ha : locate K hue x a <;> simp [lift,ha,m.euler]

lemma RawMesh.edge_ray (uniq : AtMostOne K hue) {x} (hx : x ∈ m.marks) (q : ℂ) :
    ∑ a, ∑ b, m.edge x a b * ray q (position K hue p x a) (position K hue p x b) =
      ∑ i, ∑ j, m.raw x i j * ray q (p i) (p j) := by
  let f (i j : I) := m.raw x i j * ray q (p i) (p j)
  rw [← sum_lift2 uniq f (fun i j h => m.incident x hx i j (left_ne_zero_of_mul h))]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  cases ha : locate K hue x a <;> cases hb : locate K hue x b <;> simp [RawMesh.edge,lift2,lift,position,ha,hb,f]

/-- The weighted directed-ray sum is exactly the Lens convention. -/
lemma mem_oddRegion_ray (C : Lens.Chain) (r : H → ℂ) (q : ℂ) :
    q ∈ Lens.oddRegion C r ↔ ∑ i, ∑ j, Lens.coeff C i j * ray q (r i) (r j) = 1 := by
  change (∑ e ∈ (((Finset.univ : Finset (H × H)).filter (fun e => (r e.1).im ≤ q.im ∧ q.im < (r e.2).im)).filter
        (fun e => q.re < (AffineMap.lineMap (r e.1) (r e.2) ((q.im-(r e.1).im)/((r e.2).im-(r e.1).im))).re)),
        Lens.coeff C e.1 e.2) = 1 ↔ _
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  apply iff_of_eq; congr 1; apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  unfold ray; split_ifs <;> simp_all

end
end HNSix.Degree
