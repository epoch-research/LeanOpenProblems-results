import Submission.Rotor.Core

/-!
# Cycle popping

A nonacyclic configuration has a unique cycle: every closed set contains the
root, and all selected edges into nonroot vertices are strictly forward.
Popping a cycle subtracts a fixed amount from both charge and value.
-/

namespace ErdosRotor

section Cycle

variable {k : ℕ} {G : Graph k} {x y z : Config k} {U V : Finset (Fin k)}

private def SuccessorClosed (G : Graph k) (x : Config k) (U : Finset (Fin k)) : Prop :=
  ∀ i ∈ U, ∃ j ∈ U, G.follows x i j

private structure Cycle (G : Graph k) (x : Config k) (U : Finset (Fin k)) : Prop where
  nonempty : U.Nonempty
  successors : SuccessorClosed G x U
  predecessors : ∀ j ∈ U, ∃ i ∈ U, G.follows x i j

-- The default is immaterial on a successor-closed set.
private def successor (G : Graph k) (x : Config k) (i : Fin k) : Fin k :=
  (G.closed (G.edge i (x i))).getD G.root

private theorem successor_eq {i j : Fin k} (hij : G.follows x i j) :
    successor G x i = j := by
  change G.closed (G.edge i (x i)) = some j at hij
  simp [successor, hij]

private theorem successor_spec (hU : SuccessorClosed G x U) {i : Fin k} (hi : i ∈ U) :
    successor G x i ∈ U ∧ G.follows x i (successor G x i) := by
  obtain ⟨j, hj, hij⟩ := hU i hi
  rw [successor_eq hij]
  exact ⟨hj, hij⟩

private theorem exists_cycle_of_closed (hU : U.Nonempty) (hclosed : SuccessorClosed G x U) :
    ∃ V, Cycle G x V := by
  classical
  let candidates := U.powerset.filter fun W => W.Nonempty ∧ SuccessorClosed G x W
  have hUmem : U ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl U), hU, hclosed⟩
  obtain ⟨W, hW, hmin⟩ := Finset.exists_min_image candidates Finset.card ⟨U, hUmem⟩
  obtain ⟨hWU, hWne, hWcl⟩ := Finset.mem_filter.mp hW
  let I := W.image (successor G x)
  have hIW : I ⊆ W := Finset.image_subset_iff.mpr fun _ hi => (successor_spec hWcl hi).1
  have hIcl : SuccessorClosed G x I := by
    intro i hi
    exact ⟨successor G x i, Finset.mem_image_of_mem _ (hIW hi),
      (successor_spec hWcl (hIW hi)).2⟩
  have hImem : I ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hIW.trans (Finset.mem_powerset.mp hWU)), hWne.image _, hIcl⟩
  have hIeq : I = W := Finset.eq_of_subset_of_card_le hIW (hmin I hImem)
  refine ⟨W, hWne, hWcl, ?_⟩
  intro j hj
  have hjI : j ∈ I := hIeq.symm ▸ hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hjI
  exact ⟨i, hi, (successor_spec hWcl hi).2⟩

private theorem exists_cycle_iff_not_acyclic : (∃ U, Cycle G x U) ↔ ¬ G.acyclic x := by
  classical
  constructor
  · rintro ⟨U, hU⟩ hac
    exact hac U hU.nonempty hU.successors
  · intro hn
    by_contra hnone
    apply hn
    intro U hU hclosed
    exact hnone (exists_cycle_of_closed hU hclosed)

private theorem follows_cases {i j : Fin k} (hij : G.follows x i j) :
    G.edge i (x i) = .inner j ∨ (G.edge i (x i) = .win ∧ j = G.root) := by
  cases he : G.edge i (x i) with
  | inner l =>
      have hl : l = j := by simpa [Graph.follows, he, Graph.closed] using hij
      exact Or.inl (congrArg Head.inner hl)
  | win =>
      have hr : G.root = j := by simpa [Graph.follows, he, Graph.closed] using hij
      exact Or.inr ⟨rfl, hr.symm⟩
  | lose => simp [Graph.follows, he, Graph.closed] at hij

private theorem root_mem_closed (hU : U.Nonempty) (hclosed : SuccessorClosed G x U) :
    G.root ∈ U := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image U Fin.val hU
  obtain ⟨j, hj, hij⟩ := hclosed i hi
  rcases follows_cases hij with he | ⟨_, rfl⟩
  · exact (not_lt_of_ge (hmax j hj) (G.forward i (x i) j he)).elim
  · exact hj

private theorem cycle_subset (hU : Cycle G x U) (hV : Cycle G x V) : U ⊆ V := by
  classical
  by_contra hn
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (U \ V) Fin.val (Finset.sdiff_nonempty.mpr hn)
  obtain ⟨hjU, hjV⟩ := Finset.mem_sdiff.mp hj
  obtain ⟨i, hiU, hij⟩ := hU.predecessors j hjU
  have hlt : i.val < j.val := by
    rcases follows_cases hij with he | ⟨_, rfl⟩
    · exact G.forward i (x i) j he
    · exact (hjV (root_mem_closed hV.nonempty hV.successors)).elim
  have hiV : i ∈ V := by
    by_contra hi
    exact not_lt_of_ge (hmin i (Finset.mem_sdiff.mpr ⟨hiU, hi⟩)) hlt
  exact hjV (successor_eq hij ▸ (successor_spec hV.successors hiV).1)

private theorem cycle_unique (hU : Cycle G x U) (hV : Cycle G x V) : U = V :=
  Finset.Subset.antisymm (cycle_subset hU hV) (cycle_subset hV hU)

private theorem cycle_image (hU : Cycle G x U) : U.image (successor G x) = U := by
  apply Finset.Subset.antisymm
  · exact Finset.image_subset_iff.mpr fun _ hi => (successor_spec hU.successors hi).1
  · intro j hj
    obtain ⟨i, hi, hij⟩ := hU.predecessors j hj
    exact Finset.mem_image.mpr ⟨i, hi, successor_eq hij⟩

-- The successor permutation cancels the vertex potentials. Its unique edge
-- into the root is a win, which contributes the only correction term.
private theorem cycle_potential_sum (hU : Cycle G x U) (v : Fin k → ℤ) (w : ℤ) :
    (∑ i ∈ U, (headValue w v (G.edge i (x i)) - v i)) = w - v G.root := by
  obtain ⟨r, hr, hrr⟩ := hU.predecessors _ (root_mem_closed hU.nonempty hU.successors)
  have hrwin : G.edge r (x r) = .win := by
    rcases follows_cases hrr with he | ⟨hw, _⟩
    · have hlt := G.forward r (x r) G.root he
      rw [G.root_zero] at hlt
      exact (Nat.not_lt_zero _ hlt).elim
    · exact hw
  have himage := cycle_image hU
  have hinj := Finset.card_image_iff.mp (congrArg Finset.card himage)
  have hsum : (∑ i ∈ U, v (successor G x i)) = ∑ i ∈ U, v i := by
    rw [← Finset.sum_image (f := v) hinj, himage]
  have hhead (i : Fin k) (hi : i ∈ U) :
      headValue w v (G.edge i (x i)) =
        v (successor G x i) + (if i = r then w - v G.root else 0) := by
    have hsucc := (successor_spec hU.successors hi).2
    rcases follows_cases hsucc with he | ⟨he, hroot⟩
    · have hir : i ≠ r := by
        intro hir
        subst i
        rw [hrwin] at he
        cases he
      simp [he, headValue, hir]
    · have hir : i = r := hinj hi hr (hroot.trans (successor_eq hrr).symm)
      subst i
      simp [hrwin, headValue, successor_eq hrr]
  calc
    _ = ∑ i ∈ U, (v (successor G x i) + (if i = r then w - v G.root else 0) - v i) :=
      Finset.sum_congr rfl fun i hi => by rw [hhead i hi]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum, Finset.sum_ite_eq', if_pos hr]
      exact add_sub_cancel_left _ _

private def flipOn (U : Finset (Fin k)) (x : Config k) : Config k :=
  fun i => if i ∈ U then !x i else x i

private theorem flipOn_flipOn (U : Finset (Fin k)) (x : Config k) :
    flipOn U (flipOn U x) = x := by
  funext i
  by_cases hi : i ∈ U <;> simp [flipOn, hi]

private theorem cycle_complement_flip (hU : Cycle G x U) :
    Cycle G (fun i => !(flipOn U x i)) U := by
  have hf (i j : Fin k) (hi : i ∈ U) :
      G.follows (fun l => !(flipOn U x l)) i j ↔ G.follows x i j := by
    simp [Graph.follows, flipOn, hi]
  refine ⟨hU.nonempty, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, hij⟩ := hU.successors i hi
    exact ⟨j, hj, (hf i j hi).mpr hij⟩
  · intro j hj
    obtain ⟨i, hi, hij⟩ := hU.predecessors j hj
    exact ⟨i, hi, (hf i j hi).mpr hij⟩

private def Pop (G : Graph k) (x y : Config k) : Prop :=
  ∃ U, Cycle G x U ∧ y = flipOn U x

private theorem pop_target_unique (hy : Pop G x y) (hz : Pop G x z) : y = z := by
  obtain ⟨U, hU, rfl⟩ := hy
  obtain ⟨V, hV, rfl⟩ := hz
  rw [cycle_unique hU hV]

-- The popped set is recoverable as the cycle of the complemented output.
private theorem pop_source_unique (hx : Pop G x z) (hy : Pop G y z) : x = y := by
  obtain ⟨U, hU, hz⟩ := hx
  obtain ⟨V, hV, hz'⟩ := hy
  have hcU := cycle_complement_flip hU
  have hcV := cycle_complement_flip hV
  rw [← hz] at hcU
  rw [← hz'] at hcV
  have hUV := cycle_unique hcU hcV
  subst V
  calc
    x = flipOn U z := by rw [hz, flipOn_flipOn]
    _ = y := by rw [hz', flipOn_flipOn]

private theorem bits_sub_flipOn (a : Fin k → ℤ) (x : Config k) (U : Finset (Fin k)) :
    bits a x - bits a (flipOn U x) = ∑ i ∈ U, sign (x i) * a i := by
  unfold bits
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ U, ((if x i then a i else 0) - (if flipOn U x i then a i else 0)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ U)
      intro i _ hi
      simp [flipOn, hi]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      cases hxi : x i <;> simp [flipOn, hi, hxi, sign]

private theorem pop_charge {g : ℕ} {h : Fin k → ℤ} (hgrade : G.graded g h)
    (hp : Pop G x y) : charge x - charge y = (g : ℤ) := by
  obtain ⟨U, hU, rfl⟩ := hp
  unfold charge
  rw [bits_sub_flipOn]
  calc
    _ = ∑ i ∈ U, (headValue (g : ℤ) h (G.edge i (x i)) - h i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hh := hgrade.2 i (x i)
      have hv : headValue (g : ℤ) h (G.edge i (x i)) = h i + sign (x i) := by
        rcases follows_cases (successor_spec hU.successors hi).2 with he | ⟨he, _⟩ <;>
          simpa [he, headValue] using hh
      rw [mul_one, hv, add_sub_cancel_left]
    _ = _ := by rw [cycle_potential_sum hU, hgrade.1, sub_zero]

private theorem pop_value {D : Fin k → ℤ} (hD : G.harmonic D) (hp : Pop G x y) :
    bits (G.coefficient D) x - bits (G.coefficient D) y = G.modulus D := by
  obtain ⟨U, hU, rfl⟩ := hp
  rw [bits_sub_flipOn]
  calc
    _ = ∑ i ∈ U, (headValue ((2 : ℤ)^k) D (G.edge i (x i)) - D i) := by
      apply Finset.sum_congr rfl
      intro i _
      have hh := hD i
      cases x i with
      | false =>
          simp [sign, Graph.coefficient]
          omega
      | true => simp [sign, Graph.coefficient]
    _ = _ := cycle_potential_sum hU D _

-- Appending at the end makes it possible to recover a run backwards.
private inductive Steps (G : Graph k) : ℕ → Config k → Config k → Prop where
  | nil (a : Config k) : Steps G 0 a a
  | snoc {n : ℕ} {a b c : Config k} (run : Steps G n a b) (last : Pop G b c) :
      Steps G (n + 1) a c

private theorem steps_prepend {n : ℕ} (hp : Pop G x y) (hs : Steps G n y z) :
    Steps G (n + 1) x z := by
  induction hs with
  | nil => exact .snoc (.nil x) hp
  | snoc _ last ih => exact .snoc (ih hp) last

private theorem steps_source_unique {n : ℕ} (hx : Steps G n x z) (hy : Steps G n y z) :
    x = y := by
  induction hx generalizing y with
  | nil => cases hy; rfl
  | snoc _ last ih =>
      cases hy with
      | snoc run last' =>
          cases pop_source_unique last last'
          exact ih run

private theorem steps_delta (F : Config k → ℤ) (δ : ℤ)
    (hpop : ∀ {a b : Config k}, Pop G a b → F a - F b = δ) {n : ℕ} (hs : Steps G n x y) :
    F x - F y = (n : ℤ) * δ := by
  induction hs with
  | nil => simp
  | @snoc n a b c _ hp ih =>
      calc
        F a - F c = (F a - F b) + (F b - F c) := by abel
        _ = _ := by rw [ih, hpop hp, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private theorem charge_nonneg (x : Config k) : 0 ≤ charge x := by
  unfold charge bits
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

private theorem normalize {g : ℕ} {h : Fin k → ℤ} (hgrade : G.graded g h) (hg : 0 < g)
    (x : Config k) : ∃ n a, Steps G n x a ∧ G.acyclic a := by
  classical
  induction x using (measure (fun x : Config k => (charge x).toNat)).wf.induction with
  | h x ih =>
      by_cases hx : G.acyclic x
      · exact ⟨0, x, .nil x, hx⟩
      · obtain ⟨U, hU⟩ := exists_cycle_iff_not_acyclic.mpr hx
        let y := flipOn U x
        have hp : Pop G x y := ⟨U, hU, rfl⟩
        have hdrop := pop_charge hgrade hp
        have hy : (charge y).toNat < (charge x).toNat := by
          have hnonneg := charge_nonneg y
          omega
        obtain ⟨n, a, hs, ha⟩ := ih y hy
        exact ⟨n + 1, a, steps_prepend hp hs, ha⟩

end Cycle

/-- Injectivity on acyclic configurations determines every congruence fiber:
its value and charge differences are measured by the difference in pop counts. -/
theorem fiber_of_acyclic_injective {k g : ℕ} (G : Graph k) (D : Fin k → ℤ)
    (hD : G.harmonic D) (h : Fin k → ℤ) (hgrade : G.graded g h) (hg : 0 < g)
    (hinj : ∀ {x y : Config k}, G.acyclic x → G.acyclic y →
      G.modulus D ∣ bits (G.coefficient D) x - bits (G.coefficient D) y → x = y)
    (x y : Config k) (hm : G.modulus D ∣ bits (G.coefficient D) x - bits (G.coefficient D) y) :
    ∃ t : ℤ, bits (G.coefficient D) x - bits (G.coefficient D) y = t * G.modulus D ∧
      charge x - charge y = t * g ∧ (t = 0 → x = y) := by
  obtain ⟨nx, a, hxa, ha⟩ := normalize hgrade hg x
  obtain ⟨ny, b, hyb, hb⟩ := normalize hgrade hg y
  let value := bits (G.coefficient D)
  let q := G.modulus D
  have hxv := steps_delta value q (pop_value hD) hxa
  have hyv := steps_delta value q (pop_value hD) hyb
  obtain ⟨m, hm'⟩ : q ∣ value x - value y := hm
  have hab : a = b := by
    apply hinj ha hb
    change q ∣ value a - value b
    refine ⟨m - (nx : ℤ) + (ny : ℤ), ?_⟩
    calc
      value a - value b = (value x - value y) - (value x - value a) + (value y - value b) := by
        abel
      _ = _ := by rw [hm', hxv, hyv]; ring
  subst b
  have hxc := steps_delta charge (g : ℤ) (pop_charge hgrade) hxa
  have hyc := steps_delta charge (g : ℤ) (pop_charge hgrade) hyb
  refine ⟨(nx : ℤ) - (ny : ℤ), ?_, ?_, ?_⟩
  · change value x - value y = ((nx : ℤ) - (ny : ℤ)) * q
    rw [sub_mul, ← hxv, ← hyv]
    abel
  · rw [sub_mul, ← hxc, ← hyc]
    abel
  · intro ht
    have hn : nx = ny := by omega
    subst ny
    exact steps_source_unique hxa hyb

end ErdosRotor
