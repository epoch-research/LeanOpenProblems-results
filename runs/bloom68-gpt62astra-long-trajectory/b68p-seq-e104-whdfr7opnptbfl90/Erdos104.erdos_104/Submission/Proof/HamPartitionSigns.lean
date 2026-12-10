import Submission.Proof.HamTuckerCut

/-! # Strict sign leaves and the product wall

These geometric facts apply to any list of factors. Off the product wall
there is exactly one sign word. A preconnected subset of the complement
lies in one leaf, but a whole leaf need not be connected.
-/
namespace HamPartition
noncomputable section
open MvPolynomial
variable {d n : ℕ}
local notation "Pol" => MvPolynomial (Fin d) ℝ
abbrev Bin (n : ℕ) := Fin n → Bool

def OpenSign : Bool → ℝ → Prop
  | false, y => y < 0
  | true, y => 0 < y

instance (b : Bool) (y : ℝ) : Decidable (OpenSign b y) := by cases b <;> unfold OpenSign <;> infer_instance

/-- The strict leaf for a word of factor signs. -/
def leaf (f : Fin n → Pol) (b : Bin n) : Set (V d) := {x | ∀ j, OpenSign (b j) (eval x (f j))}

def wall (f : Fin n → Pol) : Pol := ∏ j, f j

def code (f : Fin n → Pol) (x : V d) : Bin n := fun j => decide (0 < eval x (f j))

theorem eval_wall_ne_zero (f : Fin n → Pol) (x : V d) :
    eval x (wall f) ≠ 0 ↔ ∀ j, eval x (f j) ≠ 0 := by simp [wall, Finset.prod_ne_zero_iff]

private theorem sign_iff (b : Bool) (y : ℝ) : OpenSign b y ↔ y ≠ 0 ∧ decide (0 < y) = b := by
  cases b <;> simp [OpenSign] <;> grind

theorem mem_leaf_iff (f : Fin n → Pol) (b : Bin n) (x : V d) :
    x ∈ leaf f b ↔ eval x (wall f) ≠ 0 ∧ code f x = b := by
  simp only [leaf, Set.mem_ofPred_eq, sign_iff, forall_and, eval_wall_ne_zero, code, funext_iff]

theorem off_wall_iff_existsUnique (f : Fin n → Pol) (x : V d) :
    eval x (wall f) ≠ 0 ↔ ∃! b, x ∈ leaf f b := by
  constructor
  · intro h
    exact ⟨code f x,(mem_leaf_iff ..).mpr ⟨h,rfl⟩,fun b hb => ((mem_leaf_iff ..).mp hb).2.symm⟩
  · rintro ⟨b,h,-⟩; exact ((mem_leaf_iff ..).mp h).1

theorem leaf_disjoint (f : Fin n → Pol) {a b : Bin n} (hne : a ≠ b) : Disjoint (leaf f a) (leaf f b) := by
  refine Set.disjoint_left.mpr (fun x ha hb => hne ?_)
  exact ((mem_leaf_iff ..).mp ha).2.symm.trans ((mem_leaf_iff ..).mp hb).2

theorem leaf_cons (f : Fin n → Pol) (p : Pol) (b : Bin (n+1)) (x : V d) :
    x ∈ leaf (Fin.cons p f) b ↔ OpenSign (b 0) (eval x p) ∧ x ∈ leaf f (Fin.tail b) := by
  change (∀ j, _) ↔ _
  rw [Fin.forall_fin_succ]; rfl

theorem isOpen_leaf (f : Fin n → Pol) (b : Bin n) : IsOpen (leaf f b) := by
  rw [leaf, Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro j
  cases b j
  · exact isOpen_lt (f j).continuous_eval continuous_const
  · exact isOpen_lt continuous_const (f j).continuous_eval

/-- In particular, every connected component off the wall obeys any point cap
proved for the (possibly larger) leaf. This does not count components. -/
theorem preconnected_subset_leaf (f : Fin n → Pol) {s : Set (V d)} (hs : IsPreconnected s)
    (hn : ∀ x ∈ s, eval x (wall f) ≠ 0) : ∃ b, s ⊆ leaf f b := by
  rcases s.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · exact ⟨fun _ => false, he ▸ Set.empty_subset _⟩
  refine ⟨code f a, fun x hx => (mem_leaf_iff ..).mpr ⟨hn x hx, ?_⟩⟩
  funext j
  have no_cross (u v : V d) (hu : u ∈ s) (hv : v ∈ s) (h1 : eval u (f j) ≤ 0) (h2 : 0 ≤ eval v (f j)) : False := by
    obtain ⟨z,hz,e⟩ := hs.intermediate_value₂ hu hv (f j).continuous_eval.continuousOn
      (continuousOn_const (c := (0:ℝ))) h1 h2
    exact (eval_wall_ne_zero f z |>.mp (hn z hz) j) e
  by_cases h : 0 < eval x (f j)
  · have h' : 0 < eval a (f j) := lt_of_not_ge (fun ha' => no_cross a x ha hx ha' h.le)
    simp [code,h,h']
  · have h' : ¬0 < eval a (f j) := fun ha' => no_cross x a hx ha (le_of_not_gt h) ha'.le
    simp [code,h,h']

end
end HamPartition
