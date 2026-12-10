import Submission.CatModel
import Submission.CatJoin
import Submission.CatPathMask

/-! # Exposing a properly marked caterpillar interval

If no short marked-end path can be exposed, the mask on every open chain is determined by
its ends. The maximal run of unmarked mains then determines the extended kernel.
-/

namespace Erdos571.Cat
open SimpleGraph Finset Erdos571.Port Mask

variable {R : Type*} [Fintype R]

/-- An axis link has `k` edges between the mains at `i` and `i+1`. -/
private lemma axis_chain (p : R → ℕ) {k l u i : ℕ} (hli : l ≤ i) (hiu : i < u) :
    Chain (tree p k) (reg p k l u) k (fun t ↦ Node.axis (i*k+t)) := by
  constructor
  · intro s t _ _ h
    exact Nat.add_left_cancel (Node.axis.inj h)
  · intro t _
    exact adj_of_arc (by simp [arc, Nat.add_assoc])
  · intro t ht
    apply (axis_mem_verts ..).mpr
    have := Nat.mul_le_mul_right k hli
    have top := Nat.mul_le_mul_right k hiu
    rw [Nat.succ_mul] at top
    omega

/-- For a twig, site number zero on the link is its *main*. The twig constructor counts from
zero at the next site. -/
private def twigWay (p : R → ℕ) (k : ℕ) (r : R) : ℕ → Node R
  | 0 => .axis (p r*k)
  | t+1 => .twig r t

omit [Fintype R] in
private lemma twigWay_last (p : R → ℕ) {k : ℕ} (hk : 0 < k) (r : R) :
    twigWay p k r k = .twig r (k-1) := by
  cases k with
  | zero => omega
  | succ k => rfl

private lemma twig_chain (p : R → ℕ) {k l u : ℕ} {r : R} (hr : l ≤ p r ∧ p r ≤ u) :
    Chain (tree p k) (reg p k l u) k (twigWay p k r) := by
  constructor
  · intro s t _ _ h
    cases s <;> cases t <;> simp_all [twigWay]
  · intro t _
    cases t <;> exact adj_of_arc ⟨rfl, rfl⟩
  · intro t ht
    cases t with
    | zero => exact (axis_mem_verts ..).mpr ⟨Nat.mul_le_mul_right _ hr.1, Nat.mul_le_mul_right _ hr.2⟩
    | succ t => exact (twig_mem_verts ..).mpr ⟨hr, ht⟩

/-- With no masked path available, an interior axis site is marked iff both incident mains
are marked; an interior twig site is marked iff its main is. All true leaves are marked. -/
private structure MainMask (p : R → ℕ) (k l u : ℕ) (M : Finset (Node R)) : Prop where
  tooth : ∀ i, l ≤ i → i ≤ u → Node.tooth i ∈ M
  terminal : ∀ r, l ≤ p r → p r ≤ u → Node.twig r (k-1) ∈ M
  axis : ∀ {i t}, l ≤ i → i < u → 0 < t → t < k →
    (Node.axis (i*k+t) ∈ M ↔ Node.axis (i*k) ∈ M ∧ Node.axis ((i+1)*k) ∈ M)
  twig : ∀ {r j}, l ≤ p r → p r ≤ u → j+1 < k → (Node.twig r j ∈ M ↔ Node.axis (p r*k) ∈ M)

private lemma mainMask_of_noPath (p : R → ℕ) {k l u : ℕ} (hk : 0 < k) {M : Finset (Node R)}
    (roots : (reg p k l u).roots ⊆ M) (none : ¬PathIn (tree p k) (reg p k l u) M k) :
    MainMask p k l u M := by
  have tooth (i : ℕ) (h₁ : l ≤ i) (h₂ : i ≤ u) : Node.tooth i ∈ M :=
    roots ((tooth_mem_roots ..).mpr ⟨h₁, h₂⟩)
  have leaf (r : R) (h₁ : l ≤ p r) (h₂ : p r ≤ u) : Node.twig r (k-1) ∈ M :=
    roots ((twig_mem_roots ..).mpr ⟨⟨h₁, h₂⟩, rfl⟩)
  have tv (i : ℕ) (h₁ : l ≤ i) (h₂ : i ≤ u) : Node.tooth i ∈ (reg p k l u).verts :=
    (tooth_mem_verts ..).mpr ⟨h₁, h₂⟩
  have te (i : ℕ) : (tree p k).Adj (.tooth i) (.axis (i*k)) :=
    (adj_of_arc (p := p) (k := k) (x := Node.axis (i*k)) (y := Node.tooth i) rfl).symm
  refine ⟨tooth, leaf, ?_, ?_⟩
  · intro i t hli hiu ht htk
    have C := axis_chain p (k := k) hli hiu
    constructor
    · intro mark
      constructor
      · simpa only [Nat.add_zero] using C.force_start none le_rfl (tv i hli hiu.le)
          (tooth i hli hiu.le) (by simpa using te i) (by simp) htk mark
      · simpa only [Nat.succ_mul] using C.force_end none le_rfl (tv (i+1) (by omega) hiu)
          (tooth (i+1) (by omega) hiu) (by simpa [Nat.succ_mul] using te (i+1)) (by simp)
          ht htk.le mark
    · rintro ⟨left, right⟩
      by_contra free
      exact none (C.path_of_hole le_rfl (by simpa using left) (by simpa [Nat.succ_mul] using right)
        htk.le free)
  · intro r j hl hu hj
    have C := twig_chain p (k := k) (r := r) ⟨hl, hu⟩
    constructor
    · intro mark
      exact C.force_start none le_rfl (tv (p r) hl hu) (tooth (p r) hl hu) (te (p r))
        (fun t _ ↦ by cases t <;> simp [twigWay]) (t := j+1) hj mark
    · intro main
      by_contra free
      exact none (C.path_of_hole le_rfl main (by rw [twigWay_last p hk]; exact leaf r hl hu)
        (i := j+1) hj.le free)

/-- Quotient and remainder place each axis site on a main or strictly inside one axis link. -/
private lemma axis_split {k L U x : ℕ} (hk : 0 < k) (hx : L*k ≤ x ∧ x ≤ U*k) :
    (∃ i, L ≤ i ∧ i ≤ U ∧ x = i*k) ∨
      ∃ i t, L ≤ i ∧ i < U ∧ 0 < t ∧ t < k ∧ x = i*k+t := by
  let i := x/k
  let t := x%k
  have hit : i*k+t = x := by simpa only [i, t, Nat.mul_comm k] using Nat.div_add_mod x k
  have hLi : L ≤ i := (Nat.le_div_iff_mul_le hk).mpr hx.1
  have ht : t < k := Nat.mod_lt x hk
  by_cases z : t = 0
  · exact .inl ⟨i, hLi, (Nat.mul_le_mul_right_iff hk).mp (by omega), by omega⟩
  · exact .inr ⟨i, t, hLi, (Nat.mul_lt_mul_right hk).mp (by omega), by omega, ht, hit.symm⟩

/-- If every main is marked, the local classification fills the entire piece. -/
private lemma all_from_mains {p : R → ℕ} {k l u : ℕ} {M : Finset (Node R)} (hk : 0 < k)
    (D : MainMask p k l u M) (mains : ∀ i, l ≤ i → i ≤ u → Node.axis (i*k) ∈ M) :
    (reg p k l u).verts ⊆ M := by
  intro x hx
  cases x with
  | axis x =>
    rcases axis_split hk ((axis_mem_verts ..).mp hx) with ⟨i, hi, hu, rfl⟩ | ⟨i, t, hi, hu, h₀, h₁, rfl⟩
    · exact mains i hi hu
    · exact (D.axis hi hu h₀ h₁).mpr ⟨mains i hi hu.le, mains (i+1) (by omega) hu⟩
  | tooth i =>
    obtain ⟨hl, hu⟩ := (tooth_mem_verts ..).mp hx
    exact D.tooth i hl hu
  | twig r j =>
    obtain ⟨⟨hl, hu⟩, hj⟩ := (twig_mem_verts ..).mp hx
    by_cases last : j = k-1
    · simpa only [last] using D.terminal r hl hu
    · exact (D.twig hl hu (by omega)).mpr (mains (p r) hl hu)

private lemma pin_iff {k l u a b x : ℕ} :
    x ∈ pinSites k l u a b ↔ (l < a ∧ x = (a-1)*k) ∨ (b < u ∧ x = (b+1)*k) := by
  by_cases hl : l < a <;> by_cases hr : b < u <;> simp [pinSites, hl, hr]

/-- Inside the extended axis window the only possible marks are the two adjacent mains. Every
strict link interior in the window has at least one end in the free run. -/
private lemma kernel_axis_exact {p : R → ℕ} {k l u a b : ℕ} {M : Finset (Node R)} (hk : 0 < k)
    (D : MainMask p k l u M) (run : FreeRun (fun i ↦ Node.axis (i*k) ∈ M) l u a b)
    {x : ℕ} (hx : Node.axis x ∈ (kernel p k l u a b).verts) :
    Node.axis x ∈ M ↔ Node.axis x ∈ (kernel p k l u a b).roots := by
  let L := if l < a then a-1 else a
  let U := if b < u then b+1 else b
  have hla := run.lo
  have hab := run.ordered
  have hbu := run.hi
  have hl : l ≤ L ∧ a ≤ L+1 := by dsimp [L]; split <;> omega
  have hu : U ≤ u ∧ U ≤ b+1 := by dsimp [U]; split <;> omega
  have hx' : L*k ≤ x ∧ x ≤ U*k := by
    simpa only [L, U, ite_mul] using (axis_mem_verts ..).mp hx
  rw [kernel, axis_mem_roots, pin_iff]
  constructor
  · intro mark
    rcases axis_split hk hx' with ⟨i, li, iu, rfl⟩ | ⟨i, t, li, iu, ht, htk, rfl⟩
    · by_cases left : i < a
      · exact .inl ⟨by omega, by rw [show i = a-1 by omega]⟩
      by_cases right : b < i
      · exact .inr ⟨by omega, by rw [show i = b+1 by omega]⟩
      exact False.elim (run.free i (by omega) (by omega) mark)
    · obtain ⟨ml, mr⟩ := (D.axis (hl.1.trans li) (lt_of_lt_of_le iu hu.1) ht htk).mp mark
      by_cases le : a ≤ i
      · exact False.elim (run.free i le (by omega) ml)
      · exact False.elim (run.free (i+1) (by omega) (by omega) mr)
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact run.before h
    · exact run.after h

/-- The kernel around a maximal free run has precisely its declared roots marked. -/
private lemma kernel_mask {p : R → ℕ} {k l u a b : ℕ} {M : Finset (Node R)} (hk : 0 < k)
    (D : MainMask p k l u M) (run : FreeRun (fun i ↦ Node.axis (i*k) ∈ M) l u a b) :
    ∀ x ∈ (kernel p k l u a b).verts, x ∈ M ↔ x ∈ (kernel p k l u a b).roots := by
  intro x hx
  cases x with
  | axis x => exact kernel_axis_exact hk D run hx
  | tooth i =>
    obtain ⟨hl, hu⟩ := (tooth_mem_verts ..).mp hx
    exact iff_of_true (D.tooth i (run.lo.trans hl) (hu.trans run.hi)) ((tooth_mem_roots ..).mpr ⟨hl, hu⟩)
  | twig r j =>
    obtain ⟨hr, hj⟩ := (twig_mem_verts ..).mp hx
    rw [kernel, twig_mem_roots]
    have hl := run.lo.trans hr.1
    have hu := hr.2.trans run.hi
    constructor
    · intro mark
      refine ⟨hr, ?_⟩
      by_contra h
      exact run.free (p r) hr.1 hr.2 ((D.twig hl hu (by omega)).mp mark)
    · rintro ⟨_, rfl⟩
      exact D.terminal r hl hu

/-- **Finite mask dichotomy.** Either a marked-end consecutive path of length `2..k` has free
interior, or a proper extended kernel has exactly its own roots marked. -/
theorem reg_expose_dichotomy [DecidableEq (Node R)] (p : R → ℕ) {k l u : ℕ} (hk : 2 ≤ k)
    (_hl : l ≤ u) (M : Finset (Node R))
    (hroot : (reg p k l u).verts ∩ (reg p k l u).roots ⊂ M) (hproper : M ⊂ (reg p k l u).verts) :
    Mask.PathIn (tree p k) (reg p k l u) M k ∨
      ∃ a b, l ≤ a ∧ a ≤ b ∧ b ≤ u ∧ (l < a ∨ b < u) ∧
        ∀ x ∈ (kernel p k l u a b).verts, x ∈ M ↔ x ∈ (kernel p k l u a b).roots := by
  by_cases path : Mask.PathIn (tree p k) (reg p k l u) M k
  · exact .inl path
  right
  have pos : 0 < k := by omega
  have root_sub := hroot.le
  rw [inter_eq_right.mpr (reg_roots_subset_verts p pos)] at root_sub
  have D := mainMask_of_noPath p pos root_sub path
  have hole : ∃ i, l ≤ i ∧ i ≤ u ∧ Node.axis (i*k) ∉ M := by
    by_contra! allMain
    exact hproper.not_ge (all_from_mains pos D allMain)
  obtain ⟨i, li, iu, free⟩ := hole
  obtain ⟨a, b, _, _, run⟩ := exists_freeRun (fun v ↦ Node.axis (v*k) ∈ M) li iu free
  have mask := kernel_mask pos D run
  refine ⟨a, b, run.lo, run.ordered, run.hi, ?_, mask⟩
  -- A run occupying the full interval would leave no extra mark beyond the original roots.
  by_contra! closed
  have ha : a = l := le_antisymm closed.1 run.lo
  have hb : b = u := le_antisymm run.hi closed.2
  subst a b
  have same : kernel p k l u l u = reg p k l u := by simp [kernel, reg, pinSites]
  rw [same] at mask
  apply hroot.not_ge
  intro x hx
  exact mem_inter.mpr ⟨hproper.le hx, (mask x (hproper.le hx)).mp hx⟩

/-- Assemble the two alternatives in the exact form of `Port.System.expose`, using `CatJoin` for
the non-path alternative. -/
theorem reg_expose [DecidableEq (Node R)] (p : R → ℕ) {k l u n : ℕ} (hk : 2 ≤ k) (hl : l ≤ u)
    (hun : u ≤ n) (M : Finset (Node R)) (hroot : (reg p k l u).verts ∩ (reg p k l u).roots ⊂ M)
    (hproper : M ⊂ (reg p k l u).verts) :
    ∃ Q : Port.Part (Node R), Q.verts ⊆ (reg p k l u).verts ∧ Q.verts.Nonempty ∧
      (∀ x ∈ Q.verts, x ∈ M ↔ x ∈ Q.roots) ∧
      ((∃ j, 2 ≤ j ∧ j ≤ k ∧ Nonempty (PathCert (tree p k) Q j)) ∨
        Nonempty (CutCert (tree p k) (col p k) (InRegions p k n) (reg p k l u) Q)) := by
  rcases reg_expose_dichotomy p hk hl M hroot hproper with path | ⟨a, b, hla, hab, hbu, side, mask⟩
  · obtain ⟨Q, sub, ne, mask, cert⟩ := path
    exact ⟨Q, sub, ne, mask, .inl cert⟩
  · exact ⟨kernel p k l u a b, kernel_verts_subset p hla hab hbu, kernel_verts_nonempty p hab,
      mask, .inr (kernel_cutCert p hk hla hab hbu hun side)⟩

/-- All ordinary intervals up to `n` form a certified system, with no restrictions on where
terminal twigs attach (in particular, different twigs may share a main). -/
theorem catSystem (p : R → ℕ) {k : ℕ} (n : ℕ) (hk : 2 ≤ k) :
    Port.System (tree p k) (col p k) k (InRegions p k n) where
  proper := col_proper p k
  tree := by rintro _ ⟨l, u, hl, _, rfl⟩; exact reg_isTree p (by omega) hl
  noiso := by rintro _ ⟨l, u, hl, _, rfl⟩; exact reg_noiso p (by omega) hl
  expose := by
    let : DecidableEq (Node R) := fun a b ↦ Classical.propDecidable (a = b)
    rintro _ ⟨l, u, hl, hun, rfl⟩ M hroot hproper
    exact reg_expose p hk hl hun M hroot hproper

end Erdos571.Cat
