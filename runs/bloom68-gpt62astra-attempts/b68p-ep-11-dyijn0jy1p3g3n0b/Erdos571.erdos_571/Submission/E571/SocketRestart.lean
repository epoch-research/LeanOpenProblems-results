import Submission.E571.SocketCount
import Submission.E571.SocketGlue

/-! The marked socket restart and backward propagation through a prescribed
suffix. No isomorphism between a scaffold and an actual prefix is assumed.
All thresholds are fixed before looking at the density on a scaffold. -/
noncomputable section
open SimpleGraph Function Filter Finset
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper
namespace SocketScaffold
open SocketWedge
variable {K : Kernel} {X : Type*} [Finite X] {S : SimpleGraph X} {p : K.A → X} (T : SocketScaffold K S p)

/-- Forget the extra columns but keep every ordinary row position. -/
abbrev rowsInc (s m : ℕ) := includeRows T.rowGraph T.pin s m

/-- A collision-free passing rectangle certifies ampleness on the row tree.
For each ban one of the `m > B` columns is fresh. -/
theorem fullAmple_of_box {V : Type*} {G : SimpleGraph V} {k s m B : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hm : B < m)
    (f : T.grid s m →g G) (inj : Injective f)
    (passes : T.allPairs (fun q => K.FullAmple k G (K.restartBudget k s B) (q ∘ p)) s m f) :
    (K.join s hs).FullAmple k G B ((f ∘ T.rowsInc s m) ∘ T.newPos s) := by
  let a : K.JoinVertex s ↪ V := ⟨(f ∘ T.rowsInc s m) ∘ T.newPos s,
    (inj.comp (T.rowsInc s m).injective).comp (T.newPos_injective s)⟩
  intro ban hb
  have ci : Injective (fun j => f (T.column s m j)) := inj.comp (fun x y he => by simpa [column,col] using he)
  obtain ⟨j,hj⟩ : ∃ j, f (T.column s m j) ∉ ban := by
    by_contra! h
    have hc : (univ.image (fun j => f (T.column s m j))).card ≤ ban.card := card_le_card (by
      intro z hz; obtain ⟨j,_,rfl⟩ := mem_image.mp hz; exact h j)
    rw [card_image_of_injective _ ci,card_univ,Fintype.card_fin] at hc
    omega
  let z := f (T.column s m j)
  have fresh : z ∉ Set.range a := by
    rintro ⟨(⟨⟩ | ⟨i,x⟩),he⟩
    · have hn := inj (show f (none : T.Grid s m) = f (T.column s m j) from he)
      cases hn
    · apply node_ne_col T.pin s m i (T.keep x) j
      have he' := inj (show f (T.rowsInc s m (T.rowNode s 0 i (T.keep x))) = f (T.column s m j) from he)
      rwa [includeRows_node] at he'
  apply K.splice_column hs hk a z ban hb hj fresh (f.map_adj (adj_col T.rowGraph T.pin s m j).symm)
  intro i
  have eqv : K.childVals a z i = (f ∘ T.pickPos s m i j) ∘ p := by
    funext x
    by_cases hx : x = K.tip0
    · subst x; simp [Kernel.childVals,z]
    · let y : {x : K.A // x ≠ K.tip0} := ⟨x,hx⟩
      rw [Kernel.childVals,if_neg hx,show K.copyV i x = .inr (i,y) from K.copyV_other i y]
      change f (T.rowsInc s m (T.rowNode s 0 i (T.keep y))) = f (T.pickPos s m i j (T.keep y).val)
      rw [includeRows_node,T.pick_kept]
  rw [eqv]; exact passes i j

variable {β : ℝ} (H : HostSeq β)

/-- Finite transfer, with the loss for all coincidences displayed. Forgetting
`m` columns costs at most `H.K ^ m` in normalized count. -/
theorem restart_mass {k s m B : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hm : B < m) (i : ℕ) :
    H.mass S (fun j f => K.FullAmple k (H.G j) (K.restartBudget k s B) (f ∘ p)) i ^ (m*s) ≤
      (H.K : ℝ)^((Nat.card T.RowV-1)*(m-1)*s + m*(s-1)) *
      ((Nat.card (T.Grid s m) : ℝ)^2 * (H.K : ℝ)^(Nat.card (T.Grid s m)-2) / H.d i +
       (H.K : ℝ)^m * H.mass (T.grid s 0) (fun j f => (K.join s hs).FullAmple k (H.G j) B (f ∘ T.newPos s)) i) := by
  let P := fun j (f : X → H.V j) => K.FullAmple k (H.G j) (K.restartBudget k s B) (f ∘ p)
  let Q := fun j (f : T.Grid s 0 → H.V j) => (K.join s hs).FullAmple k (H.G j) B (f ∘ T.newPos s)
  let inc := T.rowsInc s m
  let U := T.grid s m
  have tree := isTree T.rowGraph T.pin s m T.row_isTree
  have lift := (H.mass_lift_bounds (isTree T.rowGraph T.pin s 0 T.row_isTree) tree inc Q i).2
  have diff : Nat.card (T.Grid s m) - Nat.card (T.Grid s 0) = m := by rw [card_vertex,card_vertex]; omega
  rw [diff] at lift
  apply (T.box_mass H P (s := s) (m := m) (by omega) (by omega) i).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) _)
  calc
    _ ≤ H.mass U (fun j f => ¬Injective f ∨ Q j (f ∘ inc)) i := H.mass_mono U i fun f h => by
      by_cases hi : Injective f
      · exact .inr (T.fullAmple_of_box hk hs hm f hi h)
      · exact .inl hi
    _ ≤ _ := H.mass_or_le U _ _ i
    _ ≤ _ := add_le_add (H.mass_noninjective_le tree i) lift

/-- Any rare all-pairs event on the box gives a rare old test by the moment
inequality. Uses a positive ordinary integer power, not a rate of decay. -/
theorem rare_of_rare_box (Q : ∀ i, (X → H.V i) → Prop) {s m : ℕ} (hs : 0 < s) (hm : 0 < m)
    (h : H.Rare (T.grid s m) (fun i => T.allPairs (Q i) s m)) : H.Rare S Q := by
  let C := (H.K : ℝ)^((Nat.card T.RowV - 1)*(m-1)*s+m*(s-1))
  have hz : Tendsto (fun i => C * H.mass (T.grid s m) (fun j => T.allPairs (Q j) s m) i) atTop (𝓝 0) := by
    simpa only [mul_zero] using (Tendsto.const_mul C h)
  apply (H.rare_iff S Q).mpr
  intro ε hε
  filter_upwards [hz.eventually_lt_const (pow_pos hε (m*s))] with i hi
  by_contra! hn
  exact (not_lt_of_ge (pow_le_pow_left₀ hε.le hn (m*s))) ((T.box_mass H Q hs hm i).trans_lt hi)

/-- One restart, in its useful backward direction. The threshold on the old
scaffold depends only on the actual prefix, width and successor threshold. -/
theorem restart {k s B : ℕ} (hk : 0 < k) (hs : 2 ≤ s)
    (nextRare : H.Rare (T.grid s 0) (fun i f => (K.join s hs).FullAmple k (H.G i) B (f ∘ T.newPos s))) :
    H.Rare S (fun i f => K.FullAmple k (H.G i) (K.restartBudget k s B) (f ∘ p)) := by
  let m := B+1
  apply T.rare_of_rare_box H _ (s := s) (m := m) (by omega) (by omega)
  have tree := isTree T.rowGraph T.pin s m T.row_isTree
  have hr := H.rare_lift (isTree T.rowGraph T.pin s 0 T.row_isTree) tree (T.rowsInc s m) nextRare
  apply H.rare_mono _ _ (H.rare_or _ (H.rare_noninjective tree) hr)
  intro i f h
  by_cases hi : Injective f
  · exact .inr (T.fullAmple_of_box hk hs (by omega : B < m) f hi h)
  · exact .inl hi

end SocketScaffold
namespace Kernel

/-- Closed-form recursion for the sufficient avoidance budget, backwards
along a prescribed continuation. No scaffold, host, or error parameter. -/
def suffixBudget (K : Kernel) (k : ℕ) (ds : List Engel.Digit) (N : ℕ) : ℕ :=
  match ds with
  | [] => N
  | s :: rest => K.restartBudget k s.val ((K.join s.val s.prop).suffixBudget k rest N)

@[simp] theorem suffixBudget_nil (K : Kernel) (k N : ℕ) : K.suffixBudget k [] N = N := rfl
@[simp] theorem suffixBudget_cons (K : Kernel) (k N : ℕ) (s : Engel.Digit) (ds : List Engel.Digit) :
    K.suffixBudget k (s::ds) N = K.restartBudget k s.val ((K.join s.val s.prop).suffixBudget k ds N) := rfl

variable {β : ℝ} (H : HostSeq β)

/-- Vanishing for *any* starting scaffold for `K`. It suffices to exclude the
final threshold eventually, as opposed to everywhere on the host sequence. -/
theorem rare_of_forbidden_grow (K : Kernel) {k : ℕ} (hk : 0 < k) (ds : List Engel.Digit) (N : ℕ)
    (avoid : ∀ᶠ i in atTop, ∀ v, ¬(K.grow ds).FullAmple k (H.G i) N v) :
    ∀ {X : Type*} [Finite X] {S : SimpleGraph X} {p : K.A → X}, SocketScaffold K S p →
      H.Rare S (fun i f => K.FullAmple k (H.G i) (K.suffixBudget k ds N) (f ∘ p)) := by
  induction ds generalizing K with
  | nil =>
    intro X _ S p T
    apply (H.rare_iff ..).mpr
    intro ε hε
    filter_upwards [avoid] with i hi
    rw [H.mass_eq_zero_of_forall_not _ _ (fun f => hi (f ∘ p))]; exact hε
  | cons s ds ih =>
    intro X _ S p T
    exact T.restart H hk s.prop (ih (K.join s.val s.prop) avoid (T.next s.val s.prop))

/-- Every prefix of an eventually forbidden family has a **fixed** negligible
ampleness threshold, uniformly in the initial scaffold. -/
theorem prefix_socket_uniform {k : ℕ} (hk : 0 < k) {ds pre : List Engel.Digit} (hp : pre <+: ds) (N : ℕ)
    (avoid : ∀ᶠ i in atTop, ∀ v, ¬(family ds).FullAmple k (H.G i) N v) :
    ∃ A : ℕ, ∀ {X : Type*} [Finite X] {S : SimpleGraph X} {p : (family pre).A → X}, SocketScaffold (family pre) S p →
      H.Rare S (fun i f => (family pre).FullAmple k (H.G i) A (f ∘ p)) := by
  obtain ⟨rest,rfl⟩ := hp
  rw [show family (pre ++ rest) = (family pre).grow rest from base.grow_append pre rest] at avoid
  exact ⟨_,rare_of_forbidden_grow H (family pre) hk rest N avoid⟩

/-- User-facing version with the pointwise forbidden-final-tuple hypothesis. -/
theorem prefix_socket {k : ℕ} (hk : 0 < k) {ds pre : List Engel.Digit} (hp : pre <+: ds) {N : ℕ}
    (avoid : ∀ i v, ¬(family ds).FullAmple k (H.G i) N v) {X : Type*} [Finite X] {S : SimpleGraph X}
    {p : (family pre).A → X} (T : SocketScaffold (family pre) S p) :
    ∃ A : ℕ, H.Rare S (fun i f => (family pre).FullAmple k (H.G i) A (f ∘ p)) := by
  obtain ⟨A,hA⟩ := prefix_socket_uniform H hk hp N (Eventually.of_forall avoid)
  exact ⟨A,hA T⟩

end Kernel
end Erdos571.Upper
